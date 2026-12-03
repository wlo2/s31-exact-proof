#!/usr/bin/env python3
"""Build the replay's input (S31_EXACT_ROUTE.md section 26): per class, the closed tree that is cheapest to replay
among every progress record under the runs folder with this side key.  An incremental tree (its entry has "engine")
costs about 0.059 s per node at 9-10 workers, a from-scratch tree about 0.20 s per leaf.  The replay checks every tree
it is given, so the merge needs no trust: a wrong pick can only fail the replay or cost time.

Writes OUT in n31b.py's certificate format ({"n": 31, "rack": SPEC, "cases": {...}}, compact JSON), the input of
  REPLAY_PARTS=... python3 n31b.py --cases OUT --out ...
and OUT.sources.json (per class: the chosen record's file, line, kind, nodes, leaves, cost, and the other candidates).
Classes with no closed record, and those in --hold (e.g. still being re-searched), are left out; the replay then runs
as a partial run (REPLAY_PARTS) until a later merge has every class.
Skipped: folders whose path contains a --deny word (default: the deliberately wrong trees of false_trees*, the
*wrong* negative tests, and seed_pilot's modified entries), and entries in a form the replay does not take (keys other
than tree, angle_grid, engine, symmetry).  With --parts, a class whose last pick failed its replay check
(<parts>/<mask>.failed) has that pick added to <out dir>/rejected.json, which later merges skip, and the .failed file
is renamed .failed.seen: the class then gets its next cheapest tree.

Usage (from s31_marks):  python3 -I tools/replay_merge.py --out runs/replay/cases.json [--hold m,m] [--skip runs/x,...]
"""
import argparse, json, os, runpy, sys, time
from pathlib import Path

os.environ.setdefault("CAP", "6"); os.environ.setdefault("BOX_SMAX", "3000/2989")
M = Path(__file__).resolve().parent.parent
ap = argparse.ArgumentParser()
ap.add_argument("--out", type=Path, required=True)
ap.add_argument("--runs", type=Path, default=M/"runs")
ap.add_argument("--tool", type=Path, default=M/"tools/n31b.py")
ap.add_argument("--hold", default="", help="comma-separated masks to leave out")
ap.add_argument("--skip", default="", help="comma-separated folders (under --runs or absolute) whose records are ignored")
ap.add_argument("--deny", default="false_trees,wrong,seed_pilot", help="comma-separated words: folders containing one are skipped")
ap.add_argument("--parts", type=Path, help="the replay's REPLAY_PARTS folder: reject the picks that failed there")
ap.add_argument("--inc-rate", type=float, default=0.059, help="seconds per incremental node per worker")
ap.add_argument("--leaf-rate", type=float, default=0.20, help="seconds per from-scratch leaf per worker")
ap.add_argument("--workers", type=int, default=10)
a = ap.parse_args()

ns = runpy.run_path(str(a.tool), run_name="replay_merge")
SPEC, SIDE_KEY, all_classes = ns["SPEC"], ns["SIDE_KEY"], {format(m, "x") for m in ns["classes"]()}
assert json.loads(json.dumps(SPEC)) == SPEC, "SPEC does not survive JSON"
hold = set(filter(None, a.hold.split(",")))
skip = [Path(p) if Path(p).is_absolute() else (Path.cwd()/p) for p in filter(None, a.skip.split(","))]
skip = [p.resolve() for p in skip]
out = a.out.resolve()
deny = [w for w in a.deny.split(",") if w]
rej_file = out.parent/"rejected.json"
rejected = {tuple(x) for x in json.loads(rej_file.read_text())} if rej_file.exists() else set()
src_file = out.with_name(out.name + ".sources.json")
if a.parts and a.parts.exists() and src_file.exists():
    before = json.loads(src_file.read_text())
    for f in sorted(a.parts.glob("*.failed")):
        m = f.name[:-len(".failed")]
        if m in before:
            rejected.add((before[m]["file"], before[m]["line"]))
            print("rejected after a failed replay:", m, before[m]["file"], "line", before[m]["line"])
        f.rename(f.with_name(f.name + ".seen"))
    out.parent.mkdir(parents=True, exist_ok=True)
    rej_file.write_text(json.dumps(sorted(rejected), indent=1) + "\n")
FORMS = ({"tree"}, {"tree", "angle_grid"})

def size(tree):
    n = leaves = 0
    stack = [tree]
    while stack:
        t = stack.pop(); n += 1
        if "cut" in t:
            stack += t["children"]
        else:
            leaves += 1
    return n, leaves

t0 = time.time()
cands = {}
files = sorted(p.resolve() for p in a.runs.rglob("n31_progress.jsonl"))
for f in files:
    if any(f.is_relative_to(s) for s in skip) or f.is_relative_to(out.parent) or any(w in str(f.relative_to(a.runs.resolve())) for w in deny):
        continue
    with open(f, "rb") as fh:
        offset, lineno = 0, 0
        for line in fh:
            here = offset; offset += len(line); lineno += 1
            if b'"data": null' in line or b'"data":null' in line:
                continue
            try:
                r = json.loads(line)
            except ValueError:
                continue                                    # a line cut off by a stopped run
            d = r.get("data")
            if not d or r.get("side") != SIDE_KEY or r.get("mask") not in all_classes:
                continue
            if set(d) - {"engine", "symmetry"} not in FORMS:
                continue
            rel = str(f.relative_to(M)) if f.is_relative_to(M) else str(f)
            if (rel, lineno) in rejected:
                continue
            n, leaves = size(d["tree"])
            kind = "inc" if "engine" in d else "classic"
            cost = a.inc_rate*n if kind == "inc" else a.leaf_rate*leaves
            cands.setdefault(r["mask"], []).append(dict(file=rel,
                                                        line=lineno, offset=here, kind=kind, nodes=n, leaves=leaves,
                                                        cost=round(cost, 1)))
pick = {}
for m, cs in cands.items():
    if m in hold:
        continue
    cs.sort(key=lambda c: (c["cost"], c["file"], c["line"]))
    pick[m] = cs[0]

out.parent.mkdir(parents=True, exist_ok=True)
tmp = out.with_name(out.name + ".tmp")
with open(tmp, "w") as w:
    w.write('{"n":31,"rack":' + json.dumps(SPEC, separators=(",", ":")) + ',"cases":{')
    for i, m in enumerate(sorted(pick)):
        c = pick[m]
        with open(M/c["file"] if not Path(c["file"]).is_absolute() else c["file"], "rb") as fh:
            fh.seek(c["offset"]); r = json.loads(fh.readline())
        assert r["mask"] == m and size(r["data"]["tree"])[0] == c["nodes"]
        w.write(("," if i else "") + json.dumps(m) + ":" + json.dumps(r["data"], separators=(",", ":")))
    w.write("}}\n")
os.replace(tmp, out)
srcs = {m: dict(pick[m], others=[{k: c[k] for k in ("file", "line", "kind", "nodes", "cost")} for c in cands[m][1:]])
        for m in sorted(pick)}
src_file.write_text(json.dumps(srcs, indent=1) + "\n")

missing = sorted(all_classes - set(pick))
cpu = sum(c["cost"] for c in pick.values())
kinds = {k: sum(1 for c in pick.values() if c["kind"] == k) for k in ("inc", "classic")}
print(f"{len(files)} progress files, {sum(len(v) for v in cands.values())} closed records, {time.time() - t0:.0f} s")
print(f"wrote {out}: {len(pick)} of {len(all_classes)} classes ({kinds['inc']} incremental, {kinds['classic']} from scratch),"
      f" {sum(c['nodes'] for c in pick.values())/1e6:.2f} M nodes, replay about {cpu/3600:.1f} CPU-h"
      f" = {cpu/3600/a.workers:.1f} h at {a.workers} workers; largest class {max((c['cost'] for c in pick.values()), default=0)/3600:.1f} h")
print(f"left out: {len(missing)} ({len(hold & all_classes)} held, {len(missing) - len(hold & set(cands))} with no closed record)")
