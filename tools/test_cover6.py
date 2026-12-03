#!/usr/bin/env python3
"""Tests for cover6.py: it must pass on the true marks and fail on broken racks.  Each expected failure is
confirmed by a float search for an uncovered closed unit square, so the checker is not failing for nothing.
Usage: python3 -I test_cover6.py   (from s31_marks/tools or with tools/ next to this file)
"""
import math
import random
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cover6  # noqa: E402

def run(*args):
    r = subprocess.run([sys.executable, "-I", str(HERE/"cover6.py"), *args], capture_output=True, text=True)
    return r.returncode, r.stdout

def uncovered_at0(marks, side):
    """Exact search at theta = 0: closed axis squares, centres in [1/2, side - 1/2]^2.  The uncovered set is a
    union of grid cells of the candidate coordinates, so testing every cell midpoint and node finds it."""
    lo, hi = F(1, 2), side - F(1, 2)
    def grid(vals):
        v = sorted({lo, hi} | {a for a in vals if lo <= a <= hi})
        return v + [(a + b)/2 for a, b in zip(v, v[1:])]
    xs = grid([x + d for x, _ in marks for d in (F(-1, 2), F(1, 2))])
    ys = grid([y + d for _, y in marks for d in (F(-1, 2), F(1, 2))])
    for cx in xs:
        for cy in ys:
            if all(max(abs(px - cx), abs(py - cy)) > F(1, 2) for px, py in marks):
                return 0.0, float(cx), float(cy)
    return None

def uncovered(marks, side, tries=400000, seed=1, theta_max=math.pi/2):
    """Float search for a closed unit square in [0, side]^2 that misses every mark (margin 1e-9)."""
    rnd = random.Random(seed)
    pts = [(float(x), float(y)) for x, y in marks]
    side = float(side)
    for _ in range(tries):
        th = rnd.random()*theta_max
        if rnd.random() < 0.5:
            th = rnd.random()*0.01
        c, s = math.cos(th), math.sin(th)
        h = (c + s)/2
        if side - 2*h < 0:
            continue
        cx, cy = h + rnd.random()*(side - 2*h), h + rnd.random()*(side - 2*h)
        if all(max(abs(c*(px - cx) + s*(py - cy)), abs(-s*(px - cx) + c*(py - cy))) > 0.5 + 1e-9
               for px, py in pts):
            return th, cx, cy
    return None

def main():
    fails = 0
    def expect(name, args, want_ok, marks=None, side=6, search=True):
        nonlocal fails
        rc, out = run(*args)
        last = [l for l in out.splitlines() if l.startswith("cover")]
        got = rc == 0
        witness = None
        if not want_ok and search:
            witness = uncovered_at0(marks, F(side)) or uncovered(marks, side)
        good = got == want_ok and (want_ok or not search or witness is not None)
        fails += not good
        print(("ok  " if good else "BAD ") + name, "| exit", rc, "|", " ; ".join(l[:90] for l in last),
              "| witness", None if witness is None else tuple(round(v, 5) for v in witness), flush=True)

    base = cover6.default_marks()
    expect("true marks at side 6", [], True)
    expect("true marks at side 5.999", ["--side", "5.999"], True)
    assert uncovered_at0(base, F(6)) is None and uncovered_at0(base, F("5.999")) is None
    expect("container 6.001", ["--side", "6.001"], False, base, F("6.001"))
    for i in range(33):
        m = [p for j, p in enumerate(base) if j != i]
        expect(f"drop mark {i} {tuple(map(str, base[i]))}", ["--drop", str(i)], False, m)
    idx = {p: i for i, p in enumerate(base)}
    for p, dx, dy, note in (((F(2), F(7, 8)), "1/10000", "0", "opens the seam x = 1.5 in row 1 by 1e-4"),
                            ((F(1), F(7, 8)), "1/10000", "0", "opens the wall gap at x = 0.5 in row 1"),
                            ((F(3, 2), F(69, 40)), "1/10000", "0", "opens the seam x = 1 in row 2")):
        i = idx[p]
        m = list(base); m[i] = (p[0] + F(dx), p[1] + F(dy))
        expect(f"shift {tuple(map(str, p))} by ({dx},{dy}): {note}", ["--shift", str(i), dx, dy], False, m)
    print("ALL COVER TESTS PASSED" if not fails else f"{fails} TEST(S) FAILED")
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
