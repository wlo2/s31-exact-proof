import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Exact (unrounded) start polygon P'': base clipped by the nearest bans, as the builder's filter does but exactly."""
from fractions import Fraction as F
from gen import *

def poly_of(cons):
    """Vertices (CCW) of the bounded polygon {a x + b y <= k for all}."""
    pts = set()
    for i in range(len(cons)):
        for j in range(i+1, len(cons)):
            (a1, b1, k1), (a2, b2, k2) = cons[i], cons[j]
            d = a1*b2 - a2*b1
            if d == 0: continue
            v = (F(k1*b2 - k2*b1, d), F(a1*k2 - a2*k1, d))
            if all(a*v[0] + b*v[1] <= k for a, b, k in cons): pts.add(v)
    return hull(list(pts))

def cross(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
def hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2: return pts
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]

def clip_ge(P, h):
    a, b, k = h; f = lambda p: a*p[0] + b*p[1] - k
    out = []; n = len(P)
    for j in range(n):
        p, q = P[j], P[(j+1) % n]; fp, fq = f(p), f(q)
        if fp >= 0: out.append(p)
        if fp*fq < 0:
            t = fp/(fp - fq); out.append((p[0] + t*(q[0]-p[0]), p[1] + t*(q[1]-p[1])))
    return out

def exact_filter(P, bans):
    for hs in bans:
        if not P: break
        if any(min(h[0]*v[0] + h[1]*v[1] for v in P) >= h[2] for h in hs): continue
        out = []
        for h in hs:
            if max(h[0]*v[0] + h[1]*v[1] for v in P) < h[2]: continue
            out += clip_ge(P, h)
        P = hull(out)
    return P

def qedge(A, B):
    return (B[1]-A[1], A[0]-B[0], (B[1]-A[1])*A[0] + (A[0]-B[0])*A[1])
