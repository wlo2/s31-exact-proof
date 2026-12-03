"""Prototype: certificates that each initial polygon of a table holds every centre the box hypotheses allow.

For bin k and tile i: base half-planes (walls, owner clip; exact), bans (nearest-mark exclusions at the two end
frames), and per edge of the polygon a case tree whose leaves are Farkas certificates. Mirrors the Lean checks.
"""
import sys, time
from fractions import Fraction as F
from math import lcm

def parse(path):
    xs = list(map(int, open(path).read().split())); it = iter(xs); nx = lambda: next(it)
    U, D, B, Z = nx(), nx(), nx(), nx()
    def poly():
        n = nx(); return [(nx(), nx()) for _ in range(n)]
    seed = [poly() for _ in range(Z)]
    rows, init = [], []
    for k in range(B):
        axes = [(nx(), nx(), nx()) for _ in range(4)]; core = poly()
        rows.append((axes, core)); init.append([poly() for _ in range(Z)])
    return U, D, B, Z, seed, rows, init

# ---- the Lean checks, mirrored ----
def quadOK(A, Bq, C, a0, a1):
    return (0 <= A*a0*a0 + Bq*a0 + C and 0 <= A*a1*a1 + Bq*a1 + C and
            (A <= 0 or Bq*Bq <= 4*A*C or -Bq <= 2*A*a0 or 2*A*a1 <= -Bq))
def binQuadOK(N, k, A, Bq, C): return quadOK(A, Bq*N, C*N*N, k, k+1)
def axisOK(D, N, k, n):
    a, b, kk = n
    return all(binQuadOK(N, k, 2*kk + D*s1*a + D*s2*b, -2*D*s1*b + 2*D*s2*a, 2*kk - D*s1*a - D*s2*b)
               for s1, s2 in ((1, 1), (1, -1), (-1, 1), (-1, -1)))
def wallOK(D, U, N, k, h):
    a, b, kk = h
    X = (2*U + D, -2*D, 2*U - D) if a >= 0 else (-D, 2*D, D)
    Y = (2*U + D, -2*D, 2*U - D) if b >= 0 else (-D, 2*D, D)
    return binQuadOK(N, k, 2*kk - a*X[0] - b*Y[0], -a*X[1] - b*Y[1], 2*kk - a*X[2] - b*Y[2])
def ownOK(D, N, k, M, h):
    return axisOK(D, N, k, (h[0], h[1], h[2] - (h[0]*M[0] + h[1]*M[1])))

def endFrame(N, j): return (N*N - j*j, 2*j*N)
def rot(a, f):
    return [f, (-f[1], f[0]), (-f[0], -f[1]), (f[1], -f[0])][a % 4]
def dot(u, v): return u[0]*v[0] + u[1]*v[1]
def banValid(N, k, M, Zp, a):
    return all(dot(rot(a, endFrame(N, j)), (Zp[0]-M[0], Zp[1]-M[1])) > 0 for j in (k, k+1))
def ban(N, k, M, Zp, a):
    out = []
    for j in (k, k+1):
        e = endFrame(N, j); x = rot(a, e)
        for b in range(4):
            if b != a % 4:
                X = rot(b, e); out.append((X[0]-x[0], X[1]-x[1], dot(X, Zp) - dot(x, M)))
    return out
def edges(P):
    n = len(P)
    return [((P[(j+1) % n][1] - P[j][1]), (P[j][0] - P[(j+1) % n][0]),
             (P[(j+1) % n][1] - P[j][1])*P[j][0] + (P[j][0] - P[(j+1) % n][0])*P[j][1]) for j in range(n)]
def fanOK(P):
    if len(P) < 3: return False
    o = P[0]
    return all((P[j][0]-o[0])*(P[j+1][1]-o[1]) - (P[j][1]-o[1])*(P[j+1][0]-o[0]) > 0 for j in range(1, len(P)-1))

# ---- exact base constraints ----
def uv(t): return ((1 - t*t)/(1 + t*t), 2*t/(1 + t*t))
def intHP(a, b, k):
    L = lcm(F(a).denominator, F(b).denominator, F(k).denominator)
    return (int(a*L), int(b*L), int(k*L))
def base(U, D, B, k, M):
    ends = [uv(F(k, B)), uv(F(k+1, B))]
    h = min(C + T for C, T in ends) / 2
    c, s = uv(F(2*k + 1, 2*B)); axes = [(c, s), (-s, c), (-c, -s), (s, -c)]
    rm = max(c*C + s*T + abs(s*C - c*T) for C, T in ends)
    out = [intHP(-1, 0, -h*D), intHP(1, 0, U - h*D), intHP(0, -1, -h*D), intHP(0, 1, U - h*D)]
    for x, y in axes:
        out.append(intHP(x, y, D*rm/2 + x*M[0] + y*M[1]))
    return out

# ---- 2D exact LP by vertex enumeration ----
def lp(cons, g):
    best = None
    n = len(cons)
    for i in range(n):
        ai, bi, ki = cons[i]
        for j in range(i+1, n):
            aj, bj, kj = cons[j]
            det = ai*bj - aj*bi
            if det == 0: continue
            X = ki*bj - kj*bi; Y = ai*kj - aj*ki
            if det < 0: X, Y, det = -X, -Y, -det
            if all(a*X + b*Y <= kk*det for a, b, kk in cons):
                val = F(g[0]*X + g[1]*Y, det)
                if best is None or val > best[0]: best = (val, (X, Y, det))
    if best is None: return None
    val, (X, Y, det) = best
    act = [i for i, (a, b, kk) in enumerate(cons) if a*X + b*Y == kk*det]
    for p in range(len(act)):
        for q in range(p+1, len(act)):
            i, j = act[p], act[q]
            ai, bi, _ = cons[i]; aj, bj, _ = cons[j]
            d2 = ai*bj - aj*bi
            if d2 == 0: continue
            li = F(g[0]*bj - g[1]*aj, d2); lj = F(ai*g[1] - bi*g[0], d2)
            if li >= 0 and lj >= 0:
                lam = [(i, li), (j, lj)]
                assert sum(l*cons[t][2] for t, l in lam) == val
                return val, (X, Y, det), lam
    raise AssertionError("no dual pair")

def scale(lam, mu):
    L = lcm(*(l.denominator for _, l in lam), F(mu).denominator)
    return int(mu*L), [(t, int(l*L)) for t, l in lam if l != 0]

def farkasOK(cons, g, mu, lam):
    sa = sum(l*cons[t][0] for t, l in lam); sb = sum(l*cons[t][1] for t, l in lam); sk = sum(l*cons[t][2] for t, l in lam)
    return sa == mu*g[0] and sb == mu*g[1] and ((mu > 0 and sk <= mu*g[2]) or (mu == 0 and sk < 0))

class Fail(Exception): pass

def build(cons, g, bans, stats, depth=0):
    r = lp(cons, g)
    assert r is not None
    val, (X, Y, det), lam = r
    if val <= g[2]:
        mu, lam = scale(lam, 1); assert farkasOK(cons, g, mu, lam); stats['leaf'] += 1
        return ('L', mu, lam)
    cands = [(key, hs) for key, hs in bans if all(a*X + b*Y < kk*det for a, b, kk in hs)]
    if not cands:
        raise Fail("no ban holds the maximizer at depth %d" % depth)
    best = None
    for key, hs in cands:
        st = []
        for h in hs:
            nh = (-h[0], -h[1], -h[2])
            rh = lp(cons, (h[0], h[1]))
            if rh[0] < h[2]:
                st.append(('E', rh, nh))
            else:
                rc = lp(cons + [nh], g)
                st.append(('V', rc, nh) if rc[0] > g[2] else ('O', rc, nh))
        score = (sum(x[0] == 'V' for x in st), sum(x[0] == 'O' for x in st))
        if best is None or score < best[0]: best = (score, key, st)
        if score[0] == 0: break
    _, key, st = best
    kids = []
    for kind, r, nh in st:
        if kind == 'E':
            mu, lam2 = scale(r[2] + [(len(cons), F(1))], 0)
            assert farkasOK(cons + [nh], g, mu, lam2); stats['empty'] += 1
            kids.append(('L', mu, lam2))
        elif kind == 'O':
            mu, lam2 = scale(r[2], 1); assert farkasOK(cons + [nh], g, mu, lam2); stats['leaf'] += 1
            kids.append(('L', mu, lam2))
        else:
            kids.append(build(cons + [nh], g, bans, stats, depth+1))
    stats['split'] += 1; stats['depth'] = max(stats['depth'], depth+1)
    return ('S', key[0], key[1], kids)

def emit(t, out):
    if t[0] == 'L':
        out.append("0 %d %d %s" % (t[1], len(t[2]), " ".join("%d %d" % p for p in t[2])))
    else:
        out.append("1 %d %d" % (t[1], t[2]))
        for c in t[3]: emit(c, out)

def main(path, outp, kmin=0, kmax=None):
    U, D, B, Z, seed, rows, init = parse(path)
    assert U == 6*D and all(len(p) == 1 for p in seed)
    marks = [p[0] for p in seed]
    stats = dict(leaf=0, empty=0, split=0, depth=0)
    out = ["%d %d" % (B, Z)]
    t0 = time.time()
    for k in range(kmin, B if kmax is None else kmax):
        for i in range(Z):
            M = marks[i]; P = init[k][i]
            assert fanOK(P), (k, i)
            bs = base(U, D, B, k, M)
            assert all(wallOK(D, U, B, k, h) for h in bs[:4]), (k, i, "wall")
            assert all(ownOK(D, B, k, M, h) for h in bs[4:]), (k, i, "own")
            bans = [((z, a), ban(B, k, M, marks[z], a)) for z in range(Z) if z != i for a in range(4)
                    if banValid(B, k, M, marks[z], a)]
            out.append("%d %s" % (len(bs), " ".join("%d %d %d" % h for h in bs)))
            es = edges(P)
            out.append("%d" % len(es))
            for g in es:
                emit(build(bs, g, bans, stats), out)
        print("bin", k, stats, round(time.time() - t0, 1), flush=True)
    open(outp, "w").write("\n".join(out) + "\n")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], *map(int, sys.argv[3:]))
