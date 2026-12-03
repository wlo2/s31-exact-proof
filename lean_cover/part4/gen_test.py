#!/usr/bin/env python3
"""Part 4 test data: n31b's chord_floor on seven grids, and n31b's verify_band on generated box sets, written as
part4/GuardData.lean for GuardTest.lean to compare with S31Guard's chordFloor and bandOK.

Box sets: for six tiles, rows (bin, l, r, b, t) on grid 64 or 128 around a common line, with the line's margin
drawn from {-2, ..., 3} grid units (so both sides of the strict test are hit), plus structural mutations: five
tiles, a repeated tile, a tile without rows, a bin at the grid.  Fixed seed.
Usage (from s31_marks): python3 -I lean_cover/part4/gen_test.py
"""
import random, sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"part3"))
from export import load_n31b  # noqa: E402

GRIDS = [32, 48, 64, 96, 128, 192, 256]


def main():
    n = load_n31b()
    out = Path(__file__).resolve().parent/"GuardData.lean"
    rnd = random.Random(20261129)
    cases = []
    for k in range(400):
        G = rnd.choice([64, 128])
        axis = rnd.choice([0, 1])
        tiles = rnd.sample(range(33), 6)
        x0 = rnd.randint(500_000, 5_500_000)
        boxes = {}
        margin = rnd.choice([-2, -1, 0, 1, 2, 3])
        for t in tiles:
            rows = []
            for _ in range(rnd.randint(1, 6)):
                b = rnd.randrange(G)
                h = n.chord_floor(G, b)
                lo = x0 - h + rnd.randint(1, 40_000)          # lo + h > x0
                hi = x0 + h - rnd.randint(1, 40_000)          # hi - h < x0
                lo, hi = min(lo, hi), max(lo, hi)
                o1, o2 = rnd.randint(0, 5_000_000), rnd.randint(0, 900_000)
                rows.append([b, lo, hi, o1, o1 + o2] if axis == 0 else [b, o1, o1 + o2, lo, hi])
            boxes[t] = rows
        # tighten one row to the margin: its hi - h sits `margin` below the lowest other lo + h
        lo_i, hi_i = (1, 2) if axis == 0 else (3, 4)
        t1 = rnd.choice(tiles)
        r1 = boxes[t1][0]
        bot = min(r[lo_i] + n.chord_floor(G, r[0]) for t in tiles for r in boxes[t] if r is not r1)
        r1[hi_i] = bot - margin + n.chord_floor(G, r1[0])
        if r1[hi_i] < r1[lo_i]:
            r1[lo_i] = r1[hi_i]
        kind = rnd.choice(["plain"] * 6 + ["five", "repeat", "empty", "bin"])
        if kind == "five":
            tiles = tiles[:5]
        elif kind == "repeat":
            tiles = tiles[:5] + [tiles[0]]
        elif kind == "empty":
            boxes[tiles[3]] = []
        elif kind == "bin":
            boxes[tiles[2]][0][0] = G
        try:
            py = bool(n.verify_band(G, boxes, axis, tiles))
        except (AssertionError, KeyError):
            py = False
        cases.append((G, axis, tiles, boxes, py, kind))
    lines = ["import S31Guard", "open S31Engine", "",
             "/-! Written by part4/gen_test.py: n31b's chord_floor and verify_band results (the cases are in cases.txt). -/", ""]
    for G in GRIDS:
        lines.append(f"def pyFloor{G} : List ℤ := [{', '.join(str(n.chord_floor(G, k)) for k in range(G))}]")
    lines.append("")
    # the cases as integers (GuardTest parses them): count, then per case
    #   G axis #tiles tiles.. #boxes (tile #rows (bin l r b t)..).. answer
    ints = [len(cases)]
    for G, axis, tiles, boxes, py, kind in cases:
        ints += [G, axis, len(tiles), *tiles, len(boxes)]
        for t, rows in boxes.items():
            ints += [t, len(rows)]
            for r in rows:
                ints += r
        ints.append(1 if py else 0)
    (out.parent/"cases.txt").write_text(" ".join(map(str, ints)) + "\n")
    out.write_text("\n".join(lines) + "\n")
    from collections import Counter
    print("cases", len(cases), "python accepts", sum(c[4] for c in cases),
          Counter((c[5], c[4]) for c in cases))


if __name__ == "__main__":
    main()
