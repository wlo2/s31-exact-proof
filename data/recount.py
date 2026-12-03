#!/usr/bin/env python3
"""Recount the 273 vacancy classes of s(31) and the replay's verdicts from plain data.

Usage: python3 -B data/recount.py [--quick]      (Python 3.9+, standard library only)

Reads only data/marks.json, data/classes.csv, data/n31_receipt.json, data/cases.json.xz and data/parts.tar.xz.
Checks, in order:
1. the marks: the 33 points of rows y = 7/8 + (17/20)(i - 1), i = 1..6 (x = 1..5 on odd rows, x = 1/2..11/2 on
   even rows), sorted by x then y, equal data/marks.json;
2. the classes: the 528 pairs of vacant marks fall into 273 orbits under the mirror x -> 6 - x; their masks (bit i
   set: mark i owned), in increasing order, are the rows of classes.csv; 18 are fixed by the mirror, and their cut is
   (j, 0, 3000000) with j the owned mark on x = 3 in the middle by height;
3. the trees (cases.json.xz): the SHA-256 of the replay's input, and per class the leaves and nodes of classes.csv,
   and the root cut (the field "symmetry") of classes.csv;
4. the rows (parts.tar.xz; skipped with --quick, about 3 minutes): every part file's SHA-256 is the one in
   classes.csv, its header counts its rows, its verdict counts are those of classes.csv, and the totals, the number
   of guard rows and the verdict hash (SHA-256 of the JSON list of all rows in class order, as n31b.py computes it)
   are those of data/n31_receipt.json.
Prints OK at the end, or stops at the first difference.
"""
import csv, hashlib, io, json, lzma, sys, tarfile
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODES = ["C1", "C2", "F1", "F2", "G0", "G1", "P0", "P1"]
CASES_SHA256 = "ab1ca0daff9964f96aec6afebb5c9b5e876d2fb1a93550f0e57d07b481c43283"


def marks():
    pts = []
    for i in range(1, 7):
        y = F(7, 8) + F(17, 20) * (i - 1)
        xs = [F(k) for k in range(1, 6)] if i % 2 else [F(2 * k - 1, 2) for k in range(1, 7)]
        pts += [(x, y) for x in xs]
    return sorted(pts)


def classes(pts):
    mirror = [pts.index((6 - x, y)) for x, y in pts]
    seen, out = set(), []
    for pair in combinations(range(33), 2):
        if pair in seen:
            continue
        orbit = {pair, tuple(sorted(mirror[i] for i in pair))}
        seen |= orbit
        out.append((1 << 33) - 1 - sum(1 << i for i in pair))
    assert len(seen) == 528
    return sorted(out), mirror


def mirror_cut(mask, pts, mirror):
    own = {i for i in range(33) if mask >> i & 1}
    if {mirror[i] for i in own} != own:
        return None
    line = sorted((y, i) for i, (x, y) in enumerate(pts) if x == 3 and i in own)
    return (line[len(line) // 2][1], 0, 3000000) if line else None


def leaves_of(t, out):
    if "cut" in t:
        assert set(t) == {"cut", "children"} and len(t["children"]) == 2
        for c in t["children"]:
            leaves_of(c, out)
    else:
        assert len(t) == 1 and next(iter(t)) in ("end", "guard", "pigeon"), sorted(t)
        out.append(next(iter(t)))


def main():
    quick = "--quick" in sys.argv[1:]
    pts = marks()
    assert [[str(x), str(y)] for x, y in pts] == json.loads((HERE/"marks.json").read_text())["marks"], "marks"
    masks, mirror = classes(pts)
    rows = list(csv.DictReader(open(HERE/"classes.csv", newline="")))
    assert [int(r["mask"], 16) for r in rows] == masks and [int(r["index"]) for r in rows] == list(range(273))
    fixed = 0
    for r in rows:
        m = int(r["mask"], 16)
        vac = [i for i in range(33) if not m >> i & 1]
        assert vac == [int(r["vacant_a"]), int(r["vacant_b"])], r["mask"]
        cut = mirror_cut(m, pts, mirror)
        fixed += cut is not None
        assert r["mirror_cut"] == (" ".join(map(str, cut)) if cut else ""), r["mask"]
        assert r["root_cut"] in ("", r["mirror_cut"]), r["mask"]
    assert fixed == 18
    print("marks 33, pairs 528, classes 273, fixed by the mirror 18 (root cut on", sum(1 for r in rows if r["root_cut"]),
          "of them; the others' trees cover the whole class)")

    raw = lzma.decompress((HERE/"cases.json.xz").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == CASES_SHA256, "cases.json"
    cases = json.loads(raw)["cases"]
    assert sorted(cases) == sorted(r["mask"] for r in rows)
    kinds = Counter()
    for r in rows:
        e = cases[r["mask"]]
        ls = []
        leaves_of(e["tree"], ls)
        kinds.update(ls)
        assert len(ls) == int(r["leaves"]) and 2 * len(ls) - 1 == int(r["nodes"]), r["mask"]
        assert (" ".join(map(str, e["symmetry"])) if e.get("symmetry") else "") == r["root_cut"], r["mask"]
    print("trees: cases.json", CASES_SHA256[:16], "nodes", sum(int(r["nodes"]) for r in rows), "leaves",
          sum(int(r["leaves"]) for r in rows), dict(kinds))

    receipt = json.loads((HERE/"n31_receipt.json").read_text())
    if quick:
        print("rows: skipped (--quick)")
    else:
        by_mask = {r["mask"]: r for r in rows}
        h, n, guard, total, seen = hashlib.sha256(b"["), 0, 0, Counter(), []
        with tarfile.open(HERE/"parts.tar.xz", "r:xz") as tar:
            for member in tar:
                name = Path(member.name).name
                assert member.isfile() and name.endswith(".json"), member.name
                mask = name[:-5]
                data = tar.extractfile(member).read()
                r = by_mask[mask]
                assert hashlib.sha256(data).hexdigest() == r["part_sha256"], mask
                head, body = data.split(b"\n", 1)
                head, part = json.loads(head), json.loads(body)
                assert head["mask"] == mask and head["leaves"] == len(part) == int(r["leaves"]), mask
                c = Counter(row[2] + str(row[3]) for row in part)
                assert all(row[0] == mask for row in part) and {k: c.get(k, 0) for k in CODES} == {k: int(r[k]) for k in CODES}, mask
                for row in part:
                    h.update((b"," if n else b"") + json.dumps(row, separators=(",", ":")).encode())
                    n += 1
                guard += c["G0"] + c["G1"]
                total += c
                seen.append(mask)
        h.update(b"]")
        assert seen == sorted(seen) and sorted(seen) == sorted(by_mask), "part files: order or set"
        assert n == receipt["terminal_regions"] and guard == receipt["guard_leaves"], "totals"
        assert {k: v for k, v in total.items() if v} == receipt["verdicts"], "verdict counts"
        assert h.hexdigest() == receipt["verdict_sha256"], "verdict hash"
        print("rows:", n, "verdicts", dict(sorted(total.items())), "guard", guard, "verdict_sha256", h.hexdigest()[:16],
              "= receipt")
    print("OK")


if __name__ == "__main__":
    main()
