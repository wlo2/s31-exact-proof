#!/usr/bin/env python3
"""Part 6 test data: mutated copies of class 1fffffff6's replay part file, for ReplayTest.lean.

Each copy changes one thing (the header line is kept as it is):
  drop    the last row removed
  stage   the first closed row's stage C -> X
  tiles   the first guard row's last tile replaced by an owned tile not in it
  path    the first row's last cut value + 1
  engine  the first closed row at an engine leaf replaced by a guard row
  grid    the first guard row's grid -> 0
  dup     the second row replaced by a copy of the first (same count)
  trail   an extra line after the rows
  closed  the first guard row replaced by a closed row (C 1 0 0 64): still accepted, as the replay's guard leaves the
          engine closes itself
Usage (from s31_marks): python3 -I lean_cover/part6/mutate.py runs/replay/parts lean_cover/part6/mut
"""
import json, sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"part3"))
from export import load_n31b   # noqa: E402

KEY = "1fffffff6"


def main():
    parts, out = Path(sys.argv[1]), Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    head, line = (parts/f"{KEY}.json").read_text().split("\n")[:2]
    rows = json.loads(line)
    n = load_n31b()
    cases = json.load(open(parts.parent/"cases.json"))["cases"]
    engine = {json.dumps([list(c) for c in p]) for b, s, mode, p in n.tree_leaves(int(KEY, 16), cases[KEY])
              if not isinstance(mode, tuple)}
    owned = n.owners(int(KEY, 16))
    c0 = next(i for i, r in enumerate(rows) if r[2] != "G")
    g0 = next(i for i, r in enumerate(rows) if r[2] == "G")
    e0 = next(i for i, r in enumerate(rows) if r[2] != "G" and json.dumps(r[1]) in engine)

    def put(name, rs, extra=""):
        (out/f"{name}.json").write_text(head + "\n" + json.dumps(rs, separators=(",", ":")) + "\n" + extra)

    def edit(i, f):
        rs = json.loads(line); rs[i] = f(rs[i]); return rs

    put("drop", rows[:-1])
    put("stage", edit(c0, lambda r: r[:2] + ["X"] + r[3:]))
    put("tiles", edit(g0, lambda r: r[:4] + [r[4][:-1] + [next(t for t in owned if t not in r[4])]] + r[5:]))
    put("path", edit(0, lambda r: [r[0], r[1][:-1] + [r[1][-1][:2] + [r[1][-1][2] + 1]]] + r[2:]))
    put("engine", edit(e0, lambda r: r[:2] + ["G", 1, [2, 8, 14, 20, 26, 32], 64]))
    put("grid", edit(g0, lambda r: r[:5] + [0]))
    put("dup", [rows[0], rows[0]] + rows[2:])
    put("trail", rows, "x\n")
    put("closed", edit(g0, lambda r: r[:2] + ["C", 1, 0, 0, 64]))
    print("wrote", sorted(p.name for p in out.glob("*.json")), "rows", len(rows), "first closed", c0, "first guard", g0,
          "first engine-leaf row", e0)


if __name__ == "__main__":
    main()
