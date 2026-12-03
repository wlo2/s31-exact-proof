#!/usr/bin/env python3
"""Part 3 of the trusted-engine variant (S31_LEAN_PLAN.md section 10): write class trees for S31Tree.lean.

For each mask given, from a cases file (n31b's JSON entries, e.g. runs/replay/cases.json):
  <out>/<mask>.tree    the tree as S31Tree's preorder integers: `0 tile axis v lo hi` for a cut node, `1 b n s.. mode`
                       for an engine leaf, `2 b n s.. axis m t..` for a guard leaf;
  <out>/<mask>.leaves  n31b's own leaf list (tree_leaves, the walk the replay uses), one line per leaf:
                       `E b mode <input_line>` or `G b axis tiles <input_line>`, which S31Tree.leavesText must equal;
  <out>/<mask>.root    the class's index in n31b.classes() (= classList's order) and its root line (part2/roots.txt).
Pigeon leaves are not supported (none are in the merged trees); a class with one is refused.

Usage (from s31_marks): python3 -I lean_cover/part3/export.py runs/replay/cases.json lean_cover/part3/trees MASK...
"""
import importlib.util, json, os, sys
from pathlib import Path

sys.dont_write_bytecode = True          # importing tools/n31b.py must not write tools/__pycache__
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent.parent/"tools"


def load_n31b():
    os.environ.update(CAP="6", BOX_SMAX="3000/2989", BOX_OWN="closed")
    spec = importlib.util.spec_from_file_location("n31b", TOOLS/"n31b.py")
    n = importlib.util.module_from_spec(spec); spec.loader.exec_module(n)
    return n


def tree_ints(t, out):
    if set(t) == {"cut", "children"}:
        tile, axis, v = t["cut"]
        out += [0, tile, axis, v]
        lo, hi = t["children"]
        tree_ints(lo, out); tree_ints(hi, out)
    elif set(t) == {"end"}:
        b, s, mode = t["end"]
        out += [1, b, len(s), *s, mode]
    elif set(t) == {"guard"}:
        b, s, axis, tiles = t["guard"]
        out += [2, b, len(s), *s, axis, len(tiles), *tiles]
    else:
        raise SystemExit(f"unsupported node {sorted(t)}")


def main():
    cases_path, out = Path(sys.argv[1]), Path(sys.argv[2])
    masks = sys.argv[3:]
    n = load_n31b()
    cases = json.load(open(cases_path))["cases"]
    order = [format(m, "x") for m in n.classes()]
    out.mkdir(parents=True, exist_ok=True)
    for key in masks:
        entry, mask = cases[key], int(key, 16)
        cut = n.mirror_cut(mask)
        root = n.input_line(mask, [6, 1, 1, 0], [cut] if cut else [])
        ints = []
        tree_ints(entry["tree"], ints)
        (out/f"{key}.tree").write_text(" ".join(map(str, ints)) + "\n")
        lines = []
        for b, settings, mode, path in n.tree_leaves(mask, entry):
            line = n.input_line(mask, settings, path).rstrip("\n")
            if isinstance(mode, tuple):
                kind, axis, tiles = mode
                assert kind == "guard", kind
                lines.append(f"G {b} {axis} {' '.join(map(str, tiles))} {line}")
            else:
                lines.append(f"E {b} {mode} {line}")
        (out/f"{key}.leaves").write_text("".join(l + "\n" for l in lines))
        (out/f"{key}.root").write_text(f"{order.index(key)}\n{root}")
        print(key, "index", order.index(key), "nodes", (len(lines)*2 - 1), "leaves", len(lines),
              "guard", sum(l[0] == "G" for l in lines), "cut" if cut else "no cut")


if __name__ == "__main__":
    main()
