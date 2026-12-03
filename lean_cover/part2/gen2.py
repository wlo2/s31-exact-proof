import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Certificates for S31Init.coverOK: per bin and tile, base half-planes, the exact polygon P'', one tree per edge."""
import time
from fractions import Fraction as F
from exact import *

def pairOK(ci, cj, g):
    d = ci[0]*cj[1] - ci[1]*cj[0]; p = g[0]*cj[1] - g[1]*cj[0]; q = ci[0]*g[1] - ci[1]*g[0]
    return ((d > 0 and p >= 0 and q >= 0 and p*ci[2] + q*cj[2] <= d*g[2]) or
            (d < 0 and p <= 0 and q <= 0 and d*g[2] <= p*ci[2] + q*cj[2]))
def emptyOK(ci, cj, cl):
    li = cj[0]*cl[1] - cj[1]*cl[0]; lj = cl[0]*ci[1] - cl[1]*ci[0]; ll = ci[0]*cj[1] - ci[1]*cj[0]
    s = li*ci[2] + lj*cj[2] + ll*cl[2]
    return (li >= 0 and lj >= 0 and ll >= 0 and s < 0) or (li <= 0 and lj <= 0 and ll <= 0 and s > 0)

def build(cons, g, bans, st, depth=0):
    r = lp(cons, g)
    val, (X, Y, det), lam = r
    if val <= g[2]:
        i, j = lam[0][0], lam[1][0]; assert pairOK(cons[i], cons[j], g); st['leaf'] += 1
        return ('P', i, j)
    cands = [(key, hs) for key, hs in bans if all(a*X + b*Y < kk*det for a, b, kk in hs)]
    if not cands: raise Fail("no ban holds the maximizer")
    best = None
    for key, hs in cands:
        kinds = []
        for h in hs:
            nh = (-h[0], -h[1], -h[2])
            rh = lp(cons, (h[0], h[1]))
            if rh[0] < h[2]: kinds.append(('E', rh, nh))
            else:
                rc = lp(cons + [nh], g)
                kinds.append(('V', rc, nh) if rc[0] > g[2] else ('O', rc, nh))
        score = (sum(x[0] == 'V' for x in kinds), sum(x[0] == 'O' for x in kinds))
        if best is None or score < best[0]: best = (score, key, kinds)
        if score[0] == 0: break
    _, key, kinds = best
    kids = []
    for kind, r, nh in kinds:
        c2 = cons + [nh]
        if kind == 'E':
            i, j = r[2][0][0], r[2][1][0]; assert emptyOK(c2[i], c2[j], c2[len(cons)]); st['empty'] += 1
            kids.append(('E', i, j, len(cons)))
        elif kind == 'O':
            i, j = r[2][0][0], r[2][1][0]; assert pairOK(c2[i], c2[j], g); st['leaf'] += 1
            kids.append(('P', i, j))
        else:
            kids.append(build(c2, g, bans, st, depth+1))
    st['split'] += 1
    return ('S', key[0], key[1], kids)

def emit(t, out):
    if t[0] == 'P': out.append("0 %d %d" % t[1:])
    elif t[0] == 'E': out.append("1 %d %d %d" % t[1:])
    else:
        out.append("2 %d %d" % (t[1], t[2]))
        for c in t[3]: emit(c, out)

def main(path, outp):
    U, D, B, Z, seed, rows, init = parse(path)
    assert U == 6*D and all(len(p) == 1 for p in seed)
    marks = [p[0] for p in seed]
    st = dict(leaf=0, empty=0, split=0); out = ["%d %d" % (B, Z)]; t0 = time.time()
    for k in range(B):
        for i in range(Z):
            M = marks[i]; Pt = init[k][i]
            assert fanOK(Pt), (k, i)
            bs = base(U, D, B, k, M)
            assert all(wallOK(D, U, B, k, h) or ownOK(D, B, k, M, h) for h in bs), (k, i)
            mira = [ban(B, k, M, marks[z], a) for z in range(Z) if z != i and
                    (marks[z][0]-M[0])**2 + (marks[z][1]-M[1])**2 < 2*D*D for a in range(4) if banValid(B, k, M, marks[z], a)]
            P2 = exact_filter(poly_of(bs), mira)
            assert len(P2) >= 3 and all(cross(P2[0], P2[j], P2[j+1]) > 0 for j in range(1, len(P2)-1))
            n = len(Pt)
            assert all(cross(Pt[j], Pt[(j+1) % n], v) >= 0 for v in P2 for j in range(n)), (k, i, "P'' not in P'")
            bans = [((z, a), ban(B, k, M, marks[z], a)) for z in range(Z) if z != i for a in range(4)
                    if banValid(B, k, M, marks[z], a)]
            out.append("%d %s" % (len(bs), " ".join("%d %d %d" % h for h in bs)))
            out.append("%d %s" % (len(P2), " ".join("%d %d %d %d" % (x.numerator, x.denominator, y.numerator, y.denominator)
                                                    for x, y in P2)))
            m = len(P2)
            for j in range(m):
                emit(build(bs, qedge(P2[j], P2[(j+1) % m]), bans, st), out)
        if k % 8 == 7: print("bin", k, st, round(time.time() - t0, 1), flush=True)
    open(outp, "w").write("\n".join(out) + "\n")
    print("done", B, st, round(time.time() - t0, 1), os.path.getsize(outp), "bytes")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
