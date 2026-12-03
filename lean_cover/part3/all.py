#!/usr/bin/env python3
"""Part 3, every class: export each class tree of a cases file and write Lean files that check them.

Writes <out>/<mask>.tree and <out>/<mask>.root for every class in the cases file (as export.py does, without the
.leaves files), and <out>/Chunk<k>.lean, each checking a batch of about NODES nodes:

    chunk_ok : every (class index, root line, tree) of the batch passes classOK on the 64-bin table
               (root line, tree shape, guard tiles owned)

which with Part 2's cover64 and rows64 and S31Guard.freeFromClaims_of_text gives FreeFromClaims for each class.
Also <out>/index.json: mask -> index, nodes, leaves, guard leaves, chunk, SHA-256 of the tree text.

Usage (from s31_marks): python3 -I lean_cover/part3/all.py runs/replay/cases.json lean_cover/part3/all [NODES]
"""
import hashlib, json, sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from export import load_n31b, tree_ints   # noqa: E402

HEAD = """import S31Guard
open S31Engine S31Classes

/-! Part 3, batch {k} of {n} (written by part3/all.py from {cases}): {count} classes, {nodes} nodes. -/

def t64 : String := include_str "../../part2/initial-64"
"""


def main():
    cases_path, out = Path(sys.argv[1]), Path(sys.argv[2])
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 200_000
    n = load_n31b()
    cases = json.load(open(cases_path))["cases"]
    order = [format(m, "x") for m in n.classes()]
    out.mkdir(parents=True, exist_ok=True)
    rows, index = [], {}
    for key in order:
        if key not in cases:
            continue
        mask = int(key, 16)
        cut = n.mirror_cut(mask)
        root = n.input_line(mask, [6, 1, 1, 0], [cut] if cut else []).rstrip("\n")
        ints = []
        tree_ints(cases[key]["tree"], ints)
        text = " ".join(map(str, ints)) + "\n"
        (out/f"{key}.tree").write_text(text)
        kinds = [isinstance(mode, tuple) for _, _, mode, _ in n.tree_leaves(mask, cases[key])]
        leaves, guard = len(kinds), sum(kinds)
        rows.append((key, order.index(key), root, 2*leaves - 1))
        index[key] = dict(index=order.index(key), nodes=2*leaves - 1, leaves=leaves, guard=guard,
                          tree_sha256=hashlib.sha256(text.encode()).hexdigest())
    chunks, cur, size = [], [], 0
    for r in rows:
        if cur and size + r[3] > budget:
            chunks.append(cur); cur, size = [], 0
        cur.append(r); size += r[3]
    if cur:
        chunks.append(cur)
    for k, ch in enumerate(chunks):
        body = [HEAD.format(k=k, n=len(chunks), cases=cases_path, count=len(ch), nodes=sum(r[3] for r in ch))]
        for key, i, root, _ in ch:
            body.append(f'def tree_{key} : String := include_str "{key}.tree"\n')
            index[key]["chunk"] = k
        body.append("\n/-- (class index in `classList`, root line, tree text) for each class of the batch. -/\n")
        body.append("def batch : List (ℕ × String × String) := [\n")
        body.append(",\n".join(f'  ({i}, "{root}", tree_{key})' for key, i, root, _ in ch))
        body.append("]\n\n")
        body.append("theorem chunk_ok : batch.all (fun (i, r, t) => classOK t64 (classList.getD i (0, 0, none)) r t)"
                    " = true := by\n  native_decide\n\n#print axioms chunk_ok\n")
        (out/f"Chunk{k}.lean").write_text("".join(body))
    (out/"index.json").write_text(json.dumps(index, indent=1, sort_keys=True) + "\n")
    print("classes", len(rows), "nodes", sum(r[3] for r in rows), "chunks", len(chunks))


if __name__ == "__main__":
    main()
