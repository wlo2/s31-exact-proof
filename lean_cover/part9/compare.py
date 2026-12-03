"""Part 9 R3 measure: Lean's leaf check against the engine's verdicts, from part9/Run or part9/Sample output lines
`mask R= len= engine=V lean=closed|open T ms` (Sample adds `root T ms`). Usage: python3 -I compare.py RUN_OUTPUT..."""
import sys
from collections import Counter
rows = []
for path in sys.argv[1:]:
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if len(f) not in (6, 7) or not f[3].startswith("engine="): continue
        rows.append((f[0], f[3][7:].split()[0] + f[3][7:].split()[1], f[4][5:], int(f[5].split()[0])))
c = Counter((v, l) for _, v, l, _ in rows)
print(len(rows), "leaves;", len({m for m, *_ in rows}), "classes")
for v in sorted({v for _, v, _, _ in rows}):
    n = sum(x for (vv, _), x in c.items() if vv == v)
    print(f"  engine {v}: {n} leaves, Lean closes {c[(v, 'closed')]} ({100 * c[(v, 'closed')] / n:.1f}%)")
ms = sorted(t for *_, t in rows)
if ms: print(f"  time per leaf: median {ms[len(ms) // 2]} ms, max {ms[-1]} ms, total {sum(ms) / 1000:.0f} s")
missed = [(m, v, t) for m, v, l, t in rows if l == "open" and v.startswith("C")]
if missed: print("  C leaves Lean leaves open:", missed[:20])
