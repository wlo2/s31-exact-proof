"""Part 10: compare a class walk (part10/run_*/w*.log) with the tree's leaf kinds (part3/trees/MASK.leaves) and, when
given, the replay's verdict rows (runs/replay/parts/MASK.json, which may come from an earlier replay program; the rows'
paths must equal the tree's leaf paths). Usage (from s31_marks): python3 -I lean_cover/part10/compare.py MASK RUNDIR [ROWS.json]"""
import json, re, sys
from collections import Counter
from pathlib import Path

mask, rundir = sys.argv[1], Path(sys.argv[2])
leaves = (Path("lean_cover/part3/trees")/f"{mask}.leaves").read_text().splitlines()
n = len(leaves)
kind = {i: l.split()[0] for i, l in enumerate(leaves)}         # E or G
by_leaf, nodes, ms, ranges = {}, 0, 0, []
steps = []                                                      # (ms, depth, conflict) per cut step
for f in sorted(rundir.glob("w*.log")):
    for l in f.read_text().splitlines():
        p = l.split()
        if p[0] == "n":
            nodes += 1; ms += int(p[3]); steps.append((int(p[3]), int(p[2]), p[4] == "conflict"))
        elif p[0] == "l":
            by_leaf[int(p[1])] = ("closed" if p[3] == "ok" else "open", p[2])
        elif p[0] == "c":
            for i in range(int(p[1]), int(p[1]) + int(p[2])): by_leaf[i] = ("closed", "conflict")
        elif p[0] == "done": ranges.append(l)
print(f"{mask}: {n} leaves ({Counter(kind.values())}), {len(by_leaf)} with a verdict, range summary lines {len(ranges)}")
for r in ranges: print(" ", r[:170])
bad = [i for i in range(n) if by_leaf.get(i, ("missing",))[0] != "closed"]
print("not closed:", len(bad), bad[:20], [(kind[i], by_leaf.get(i)) for i in bad[:5]])
print("by kind:", Counter((kind[i], by_leaf.get(i, ("missing",))[0], by_leaf.get(i, ("", "missing"))[-1]) for i in range(n)))
ms_all = [s[0] for s in steps]
if ms_all:
    ms_all.sort()
    print(f"cut steps {len(ms_all)}: {sum(ms_all)/1000:.0f} s total, mean {sum(ms_all)/len(ms_all)/1000:.2f} s,"
          f" median {ms_all[len(ms_all)//2]/1000:.2f}, p90 {ms_all[int(.9*len(ms_all))]/1000:.2f}, max {ms_all[-1]/1000:.2f}")
    by_depth = {}
    for m, d, c in steps: by_depth.setdefault(d, []).append(m)
    for d in sorted(by_depth)[:]: print(f"  depth {d}: {len(by_depth[d])} steps, mean {sum(by_depth[d])/len(by_depth[d])/1000:.2f} s")
if len(sys.argv) > 3:
    rows = json.loads(open(sys.argv[3]).read().splitlines()[1])
    assert len(rows) == n, (len(rows), n)
    # the rows' paths against the leaf lines' cuts (each line ends with its cuts as 3 integers each)
    mismatch = [i for i, (l, r) in enumerate(zip(leaves, rows))
                if [int(x) for x in l.split()[-3*len(r[1]):]] != [x for c in r[1] for x in c] or len(r[1]) == 0]
    print("row paths equal to the tree's leaf paths:", "all" if not mismatch else f"{len(mismatch)} differ, e.g. {mismatch[:5]}")
    cnt = Counter()
    for i, r in enumerate(rows):
        lean = by_leaf.get(i)
        cnt[(r[2], lean[1] if lean else None)] += 1
    print("rows vs Lean (row verdict, Lean):", cnt.most_common())
