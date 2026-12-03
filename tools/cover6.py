#!/usr/bin/env python3
"""Exact check of the closed cover premise at side 6 for the 33 marks (Route 3, box form).

Claim. Every closed unit square Q (any orientation) contained in [0, 6]^2 contains one of the 33 marks
(rows y = 7/8 + (17/20)(i - 1), i = 1..6; x = 1..5 on odd rows, x = 1/2..11/2 on even rows).

Reductions.
- Orientation theta in [0, pi/2) represents every square; the marks and the container are symmetric under
  x -> 6 - x, which maps theta to pi/2 - theta.  So theta in [0, pi/4] suffices: t = tan(theta/2) in [0, 5/12]
  (5/12 > sqrt 2 - 1).
- Q has centre c and frame u = (cos, sin), v = (-sin, cos).  Q lies in [0, 6]^2 iff c lies in
  W = [h, 6 - h]^2 with h = (cos + sin)/2.  Q contains mark p iff |u.(p - c)| <= 1/2 and |v.(p - c)| <= 1/2.

Part A, t in [0, TAU] (TAU = 1/256): an exact sweep in the frame coordinates (a, b) = (u.c, v.c).
- Every square edge u.p +- 1/2 and every vertex of W is a rational function of t whose denominator is a
  product of D = 1 + t^2, C = 1 - t^2 and S = 2t.  These are positive on (0, TAU].
- The events are sorted once.  Each adjacent pair is proved ordered on the whole interval by Bernstein
  bounds, with subdivision when needed.  So the order, and every slab's set of active squares, is fixed for
  every t in (0, TAU].  Ties at t = 0, the tight seams of the grid, are allowed.
- In each slab, W meets the slab in a convex polygon whose vertices lie on the slab's two boundary lines.
  A chain of active squares must cover, in b, from the lowest to the highest of those vertices.  Every
  comparison is proved on (0, TAU] in the same way.
- theta = 0 itself follows by compactness: a closed square missing every mark would have nearby squares in
  W(theta), for small theta > 0, that also miss every mark.
Part B, t in [TAU, 5/12]: rational strips, each with one mid-frame square.
- On [lo, hi], every tile contains the mid-frame square of half-side 1/(2 max(cos d + |sin d|)) at its
  centre, where d is the angle to an endpoint.  Centres lie in [m, 6 - m]^2, with m the smaller endpoint
  value of h (h is concave).
- A sweep in the mid frame checks that the union of the marks' mid-frame squares covers that rectangle.
  Strips are bisected until each one passes.
Exact rational arithmetic throughout (fractions.Fraction).  Exit 0 iff both parts pass.
Usage: python3 -I cover6.py [--drop i] [--shift i dx dy] [--side L] [--json out.json]
"""
import argparse
import json
import sys
from fractions import Fraction as F
from math import comb

TAU = F(1, 256)
END = F(5, 12)
assert (1 + END)**2 > 2 and END < 1

def default_marks():
    pts = []
    for i in range(1, 7):
        y = F(7, 8) + F(17, 20)*(i - 1)
        xs = [F(k) for k in range(1, 6)] if i % 2 else [F(2*k - 1, 2) for k in range(1, 7)]
        pts += [(x, y) for x in xs]
    assert len(pts) == 33
    return sorted(pts)

# ---------------- polynomials in t (lists of Fractions, low degree first) ----------------
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]

def pscale(p, k):
    return [k*a for a in p]

def pmul(p, q):
    r = [F(0)]*(len(p) + len(q) - 1) if p and q else []
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a*b
    return r

def ppow(p, n):
    r = [F(1)]
    for _ in range(n):
        r = pmul(r, p)
    return r

def peval(p, t):
    r = 0
    for a in reversed(p):
        r = r*t + a
    return r

def ptrim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def shifted(p, lo, w):
    """Coefficients of s -> p(lo + w s)."""
    r = []
    for a in reversed(p):
        r = padd(pmul(r, [lo, w]), [a])
    return r

STATS = {"bernstein": 0, "splits": 0}

def nonneg(p, lo, hi, depth=0):
    """Proves p >= 0 on [lo, hi] (exact), or returns False."""
    p = ptrim(p)
    if not p:
        return True
    STATS["bernstein"] += 1
    q = shifted(p, lo, hi - lo)
    n = len(q) - 1
    if all(sum(F(comb(k, j), comb(n, j))*q[j] for j in range(k + 1)) >= 0 for k in range(n + 1)):
        return True
    if peval(p, lo) < 0 or peval(p, hi) < 0 or depth >= 48:
        return False
    STATS["splits"] += 1
    mid = (lo + hi)/2
    return nonneg(p, lo, mid, depth + 1) and nonneg(p, mid, hi, depth + 1)

# ---------------- rational functions num / (D^d C^c S^s), positive denominators on (0, 1) ----------------
DP, CP, SP = [F(1), F(0), F(1)], [F(1), F(0), F(-1)], [F(0), F(2)]

class R:
    __slots__ = ("n", "e")
    def __init__(self, n, e=(0, 0, 0)):
        self.n, self.e = [F(a) for a in n], tuple(e)
    def lift(self, e):
        n = self.n
        for poly, have, want in zip((DP, CP, SP), self.e, e):
            assert want >= have
            n = pmul(n, ppow(poly, want - have))
        return n
    def __add__(self, o):
        o = o if isinstance(o, R) else R([o])
        e = tuple(map(max, self.e, o.e))
        return R(padd(self.lift(e), o.lift(e)), e)
    def __radd__(self, o):
        return self + o
    def __neg__(self):
        return R(pscale(self.n, -1), self.e)
    def __sub__(self, o):
        return self + (-(o if isinstance(o, R) else R([o])))
    def __rsub__(self, o):
        return R([o]) - self
    def __mul__(self, o):
        if not isinstance(o, R):
            return R(pscale(self.n, F(o)), self.e)
        return R(pmul(self.n, o.n), tuple(a + b for a, b in zip(self.e, o.e)))
    __rmul__ = __mul__
    def __call__(self, t):
        d = peval(DP, t)**self.e[0]*peval(CP, t)**self.e[1]*peval(SP, t)**self.e[2]
        return peval(self.n, t)/d

COS, SIN = R(CP, (1, 0, 0)), R(SP, (1, 0, 0))
H = R([F(1, 2), F(1), F(-1, 2)], (1, 0, 0))          # (cos + sin)/2
def div_cos(r):
    return R(pmul(r.n, DP), (r.e[0], r.e[1] + 1, r.e[2]))
def div_sin(r):
    return R(pmul(r.n, DP), (r.e[0], r.e[1], r.e[2] + 1))

def le(f, g, lo=F(0), hi=TAU):
    """f <= g on (lo, hi], proved exactly."""
    d = g - f if isinstance(g, R) else R([g]) - f
    return nonneg(d.n, lo, hi)

# ---------------- part A: exact sweep near theta = 0 ----------------
def part_a(marks, side, lo=F(0), hi=TAU):
    six_h = side - H
    events = []
    for i, (x, y) in enumerate(marks):
        up = COS*x + SIN*y
        events += [(up - F(1, 2), ("L", i)), (up + F(1, 2), ("R", i))]
    verts = {"V1": (H, H), "V2": (six_h, H), "V3": (six_h, six_h), "V4": (H, six_h)}
    for name, (x, y) in verts.items():
        events.append((COS*x + SIN*y, (name, -1)))
    ts = [lo + (hi - lo)/2, lo + (hi - lo)/7, hi]
    events.sort(key=lambda ev: tuple(float(ev[0](t)) for t in ts))
    bad = [k for k in range(len(events) - 1) if not le(events[k][0], events[k + 1][0], lo, hi)]
    if bad:
        return {"ok": False, "why": "event order changes inside (0, TAU]",
                "pairs": [(events[k][1], events[k + 1][1]) for k in bad[:3]]}
    pos = {tag: k for k, (_, tag) in enumerate(events)}
    i1, i2, i3, i4 = (pos[(n, -1)] for n in ("V1", "V2", "V3", "V4"))
    if not (i1 < i4 <= i2 < i3):
        return {"ok": False, "why": f"unexpected vertex order {i1, i4, i2, i3}"}
    vb = [(-SIN*x + COS*y - F(1, 2), -SIN*x + COS*y + F(1, 2)) for x, y in marks]
    def lower(e, k):
        return div_cos(H - e*SIN) if k < i2 else div_sin(e*COS - six_h)
    def upper(e, k):
        return div_sin(e*COS - H) if k < i4 else div_cos(six_h - e*SIN)
    slabs = []
    for k in range(i1, i3):
        e0, e1 = events[k][0], events[k + 1][0]
        active = [i for i in range(len(marks)) if pos[("L", i)] <= k and pos[("R", i)] >= k + 1]
        # both slab ends lie on the W edges of the slab itself (V2 and V4 are events)
        lows = [lower(e0, k), lower(e1, k)]
        ups = [upper(e0, k), upper(e1, k)]
        t = lo + (hi - lo)/2
        lo_t, hi_t = min(float(f(t)) for f in lows), max(float(f(t)) for f in ups)
        chain, reach = [], None
        while reach is None or reach < hi_t:
            cand = [i for i in active if i not in chain and
                    float(vb[i][0](t)) <= (lo_t if reach is None else reach)]
            if not cand:
                break
            best = max(cand, key=lambda i: float(vb[i][1](t)))
            if reach is not None and float(vb[best][1](t)) <= reach:
                break
            chain.append(best)
            reach = float(vb[best][1](t))
        ok = bool(chain) and reach is not None and reach >= hi_t
        if ok:
            ok = all(le(vb[chain[0]][0], f, lo, hi) for f in lows)
            ok = ok and all(le(vb[b][0], vb[a][1], lo, hi) for a, b in zip(chain, chain[1:]))
            ok = ok and all(le(f, vb[chain[-1]][1], lo, hi) for f in ups)
        slabs.append({"slab": k, "between": [list(events[k][1]), list(events[k + 1][1])],
                      "chain": chain, "ok": ok})
        if not ok:
            return {"ok": False, "why": "slab not covered", "slab": slabs[-1],
                    "active": active, "t": float(t)}
    return {"ok": True, "events": len(events), "slabs": len(slabs),
            "chains": [s["chain"] for s in slabs]}

# ---------------- part B: rational strips away from theta = 0 ----------------
def orient(t):
    d = 1 + t*t
    return (1 - t*t)/d, 2*t/d

def crop(poly, y, above):
    out = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        a = p[1] >= y if above else p[1] <= y
        b = q[1] >= y if above else q[1] <= y
        if a:
            out.append(p)
        if a != b:
            r = (y - p[1])/(q[1] - p[1])
            out.append((p[0] + r*(q[0] - p[0]), y))
    return out

def strip_ok(lo, hi, marks, side):
    c, s = orient((lo + hi)/2)
    ends = [orient(lo), orient(hi)]
    agree = [(c*u + s*v, abs(c*v - s*u)) for u, v in ends]    # cos d, |sin d| for the endpoint offsets d
    assert all(dot > cross for dot, cross in agree)
    half = 1/(2*max(dot + cross for dot, cross in agree))
    m = min(u + v for u, v in ends)/2
    rot = lambda x, y: (c*x + s*y, -s*x + c*y)
    rect = [rot(x, y) for x, y in ((m, m), (side - m, m), (side - m, side - m), (m, side - m))]
    sites = [rot(x, y) for x, y in marks]
    bmin, bmax = min(p[1] for p in rect), max(p[1] for p in rect)
    ev = sorted({bmin, bmax} | {b + d for _, b in sites for d in (-half, half) if bmin < b + d < bmax})
    for b0, b1 in zip(ev, ev[1:]):
        sec = crop(crop(rect, b0, True), b1, False)
        if not sec:
            continue
        reach, aright = min(p[0] for p in sec), max(p[0] for p in sec)
        for left, right in sorted((a - half, a + half) for a, b in sites if b - half <= b0 and b1 <= b + half):
            if left > reach:
                break
            reach = max(reach, right)
            if reach >= aright:
                break
        if reach < aright:
            return False
    return True

def cover(marks, side, max_depth=24):
    """Adaptive cover of t in [0, END]: each piece is proved by a strip (lo > 0) or by the exact sweep."""
    done, failed = [], []
    def visit(lo, hi, depth):
        if lo > 0 and strip_ok(lo, hi, marks, side):
            done.append((lo, hi, "strip"))
            return True
        r = part_a(marks, side, lo, hi)
        if r["ok"]:
            done.append((lo, hi, "sweep"))
            return True
        if depth >= max_depth:
            failed.append((lo, hi, r))
            return False
        mid = (lo + hi)/2
        return visit(lo, mid, depth + 1) and visit(mid, hi, depth + 1)
    ok = visit(F(0), TAU, 0) and visit(TAU, END, 0)
    if ok:
        assert done[0][0] == 0 and done[-1][1] == END
        assert all(a[1] == b[0] for a, b in zip(done, done[1:]))
    return {"ok": ok, "pieces": len(done), "sweeps": sum(m == "sweep" for *_, m in done),
            "strips": sum(m == "strip" for *_, m in done),
            "first": [str(done[0][0]), str(done[0][1]), done[0][2]] if done else None,
            "failed": [[str(a), str(b), {k: v for k, v in r.items() if k != "chains"}] for a, b, r in failed[:1]],
            "list": [[str(a), str(b), m] for a, b, m in done]}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--drop", type=int, action="append", default=[])
    ap.add_argument("--shift", nargs=3, action="append", default=[], metavar=("I", "DX", "DY"))
    ap.add_argument("--side", default="6")
    ap.add_argument("--json")
    a = ap.parse_args()
    marks = default_marks()
    for i, dx, dy in a.shift:
        x, y = marks[int(i)]
        marks[int(i)] = (x + F(dx), y + F(dy))
    marks = [p for i, p in enumerate(marks) if i not in set(a.drop)]
    side = F(a.side)
    rc = cover(marks, side)
    ok = rc["ok"]
    print("cover of t in [0, %s]:" % END, "PASS" if ok else "FAIL",
          {k: v for k, v in rc.items() if k not in ("ok", "list")}, flush=True)
    print("Bernstein tests", STATS["bernstein"], "subdivisions", STATS["splits"])
    print("CLOSED COVER AT SIDE", side, "PROVED" if ok else "NOT PROVED",
          "(marks %d, modified: drop %s shift %s)" % (len(marks), a.drop, a.shift))
    if a.json:
        with open(a.json, "w") as f:
            json.dump({"claim": "every closed unit square in [0,%s]^2 contains a mark" % side,
                       "marks": [[str(x), str(y)] for x, y in marks], "tau": str(TAU), "end": str(END),
                       "pieces": rc["list"], "ok": ok}, f, indent=1)
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
