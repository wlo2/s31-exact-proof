"""Part 9 harness input (S31_LEAN_PLAN.md §11): the same seeded pick of closed leaves as tools/stage_sample.py, written
as lines `mask<TAB>R<TAB>query<TAB>engine verdict`, with R = 0 for the plain (from-scratch) classes.
The verdicts come from runs/stage_sample/sampleP_seedS.json, which stage_sample wrote for this pick.
Usage (from s31_marks): python3 -I lean_cover/part9/gen.py . PER_CLASS SEED OUT.tsv"""
import json, random, sys
from pathlib import Path
M = Path(sys.argv[1]); per = int(sys.argv[2]); seed = int(sys.argv[3]); out = Path(sys.argv[4])
cases = json.load(open(M/"runs/replay/cases.json"))["cases"]
rows = json.load(open(M/f"runs/stage_sample/sample{per}_seed{seed}.json"))
verdicts = {r["mask"]: r for r in rows}
rng = random.Random(seed)
def owners(mask): return [i for i in range(33) if mask >> i & 1]
def leaves(t, path):
    if "end" in t: yield path, t["end"]; return
    if "guard" in t or "pigeon" in t: return
    tile, axis, v = t["cut"]
    for b, c in enumerate(t["children"]): yield from leaves(c, path + [(tile, axis + b, v)])
lines = []
for m, e in sorted(cases.items()):
    start = [tuple(e["symmetry"])] if e.get("symmetry") else []
    ls = list(leaves(e["tree"], start))
    pick = rng.sample(ls, min(per, len(ls)))
    R = e.get("engine", {}).get("child_rounds")
    got = verdicts[m]["results"]
    assert len(got) == len(pick) and verdicts[m]["R"] == R, m
    for (p, (b, s, mode)), (plen, verdict) in zip(pick, got):
        assert plen == len(p), m
        q = " ".join(map(str, [*s, 31, *owners(int(m, 16)), *[x for c in p for x in c]]))
        lines.append(f"{m}\t{R or 0}\t{q}\t{verdict}")
out.write_text("\n".join(lines) + "\n")
print(len(lines), "leaves,", len(verdicts), "classes")
