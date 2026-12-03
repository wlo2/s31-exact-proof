#!/usr/bin/env python3
"""Part 6, assembly: Lean files that check every class having a replay part file, and the final theorem.

For every class of the cases file that has <parts>/<mask>.json (the resumable replay's output), in n31b.classes()
order, writes <out>/<mask>.tree (as part3/export.py) and batches <out>/P6Chunk<k>.lean of about NODES tree nodes:

    namespace P6Chunk<k>: data (index, mask, root line, tree text, the part file itself via include_str)
                          ok   : data.all replayOK = true      (classOK and rowsMatch, by native_decide)

and <out>/P6Final.lean, which joins the batches and proves IsMinimumSide 31 6 from the rows' claims
(ReplayTrueText) for those classes, plus ClassFree for the classes without a part file; when every class of
classList has one, also the theorem with the rows' claims as its only hypothesis.  Lean reads the part files
unchanged: this script copies nothing out of them.  index.json records, per class, the part file's SHA-256, its
header (key, leaves) and the tree's SHA-256.  Only part files of the final replay count (n31b keys them to its
program, tables and the class entry); this script does not check keys.

A class whose tree has a node that part3/export.py cannot write (the pigeonhole guard leaf, for which Lean has no lemma
yet) is skipped and recorded in index.json as "skipped"; P6Final then proves s(31) = 6 from the rows' claims and
ClassFree for the skipped classes (s31_eq_six_except).

The table and its checks come from the main build (S31Replay64, zsh lean_cover/build.sh).
Usage (from s31_marks): python3 -I lean_cover/part6/all.py runs/replay/cases.json runs/replay/parts lean_cover/part6/all [NODES]
"""
import hashlib, json, os, sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"part3"))
from export import load_n31b, tree_ints   # noqa: E402

HEAD = """import S31Replay64
open S31Engine S31Classes

/-! Part 6, batch {k} of {n} (written by part6/all.py from {cases} and {parts}): {count} classes, {nodes} nodes,
{leaves} leaves.  `data` holds each class's index in `classList`, mask, root line, tree text and replay part file. -/

namespace P6Chunk{k}
"""


def main():
    cases_path, parts, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 200_000
    n = load_n31b()
    cases = json.load(open(cases_path))["cases"]
    order = [format(m, "x") for m in n.classes()]
    out.mkdir(parents=True, exist_ok=True)
    for old in [*out.glob("P6Chunk*.lean"), *out.glob("olean/P6Chunk*"), *out.glob("*.tree")]:
        old.unlink()                     # batches of an earlier run (this script's own output)
    rel = lambda p: os.path.relpath(Path(p).resolve(), out.resolve())
    rows, index, skipped = [], {}, []
    for key in order:
        f = parts/f"{key}.json"
        if key not in cases or not f.exists():
            continue
        mask = int(key, 16)
        sym = cases[key].get("symmetry")   # the root cut the replay used (n31b.tree_leaves): the mirror cut or none;
        assert sym is None or tuple(sym) == tuple(n.mirror_cut(mask)), key   # none is the stronger claim (rootOK allows it)
        root = n.input_line(mask, [6, 1, 1, 0], [tuple(sym)] if sym else []).rstrip("\n")
        ints = []
        try:
            tree_ints(cases[key]["tree"], ints)
        except SystemExit as e:          # a node Lean cannot check yet (pigeon)
            skipped.append(order.index(key))
            index[key] = dict(index=order.index(key), skipped=str(e), part_sha256=hashlib.sha256(f.read_bytes()).hexdigest())
            continue
        text = " ".join(map(str, ints)) + "\n"
        (out/f"{key}.tree").write_text(text)
        leaves = sum(1 for _ in n.tree_leaves(mask, cases[key]))
        raw = f.read_bytes()
        head = json.loads(raw.split(b"\n", 1)[0])
        rows.append((key, order.index(key), root, 2*leaves - 1, leaves, f))
        index[key] = dict(index=order.index(key), root_cut=sym, nodes=2*leaves - 1, leaves=leaves, part_leaves=head.get("leaves"),
                          part_key=head.get("key"), part_sha256=hashlib.sha256(raw).hexdigest(),
                          tree_sha256=hashlib.sha256(text.encode()).hexdigest())
    chunks, cur, size = [], [], 0
    for r in rows:
        if cur and size + r[3] > budget:
            chunks.append(cur); cur, size = [], 0
        cur.append(r); size += r[3]
    if cur:
        chunks.append(cur)
    for k, ch in enumerate(chunks):
        body = [HEAD.format(k=k, n=len(chunks), cases=cases_path, parts=parts, count=len(ch),
                            nodes=sum(r[3] for r in ch), leaves=sum(r[4] for r in ch))]
        for key, i, root, _, _, f in ch:
            body.append(f'def tree_{key} : String := include_str "{key}.tree"\n')
            body.append(f'def rows_{key} : String := include_str "{rel(f)}"\n')
            index[key]["chunk"] = k
        body.append("\ndef data : List ClassData := [\n")
        body.append(",\n".join(f'  ⟨{i}, "{key}", "{root}", tree_{key}, rows_{key}⟩' for key, i, root, _, _, _ in ch))
        body.append("]\n\n")
        body.append("theorem ok : data.all (fun c => replayOK S31Replay64.t64 c.entry c.mask c.root c.tree c.rows) = true := by\n"
                    "  native_decide\n\n")
        body.append(f"end P6Chunk{k}\n\n#print axioms P6Chunk{k}.ok\n")
        (out/f"P6Chunk{k}.lean").write_text("".join(body))
    ks = range(len(chunks))
    covered = sorted(r[1] for r in rows)
    full = covered == list(range(273))
    fin = ["\n".join(f"import P6Chunk{k}" for k in ks) + "\nopen S31Engine S31Classes SquarePackingArchive\n\n",
           f"/-! Part 6, the assembly (written by part6/all.py): {len(rows)} of 273 classes, from {parts}. -/\n\n",
           "namespace P6\n\n",
           "def data : List ClassData := " + " ++ ".join(f"P6Chunk{k}.data" for k in ks) + "\n\n",
           "set_option linter.unusedSimpArgs false in\n"
           "theorem all_ok : data.all (fun c => replayOK S31Replay64.t64 c.entry c.mask c.root c.tree c.rows) = true := by\n"
           "  simp only [data, List.all_append, " + ", ".join(f"P6Chunk{k}.ok" for k in ks) + ", Bool.and_self]\n\n",
           "/-- **s(31) = 6** from the replay's rows for these classes, and `ClassFree` for the others. -/\n"
           "theorem s31_eq_six_of_rows (claims : ∀ c ∈ data, ReplayTrueText S31Replay64.t64 c.root c.rows)\n"
           "    (rest : ∀ i < 273, i ∉ data.map (·.index) → ClassFree (3000 / 2989) (classList.getD i (0, 0, none))) :\n"
           "    IsMinimumSide 31 6 :=\n"
           "  S31Replay64.s31_eq_six_of_rows data all_ok claims rest\n\n"]
    if skipped and sorted(covered + skipped) == list(range(273)):
        fin += [f"def skipped : List Nat := {sorted(skipped)}\n\n",
                "theorem missing : (List.range 273).all (fun i => decide (i ∈ data.map (·.index) ∨ i ∈ skipped)) = true := by\n"
                "  native_decide\n\n",
                "/-- **s(31) = 6** from the replay's rows and `ClassFree` for the skipped classes (pigeonhole guard leaves). -/\n"
                "theorem s31_eq_six_except (claims : ∀ c ∈ data, ReplayTrueText S31Replay64.t64 c.root c.rows)\n"
                "    (rest : ∀ i ∈ skipped, ClassFree (3000 / 2989) (classList.getD i (0, 0, none))) :\n"
                "    IsMinimumSide 31 6 :=\n"
                "  s31_eq_six_of_rows claims (fun i hi hn => by\n"
                "    have h := List.all_eq_true.mp missing i (List.mem_range.mpr hi)\n"
                "    simp only [decide_eq_true_eq] at h\n"
                "    exact rest i (h.resolve_left hn))\n\n"]
    if full:
        fin += ["theorem covers : (List.range 273).all (fun i => decide (i ∈ data.map (·.index))) = true := by\n"
                "  native_decide\n\n",
                "/-- **s(31) = 6** from the replay's rows: their claims are the only hypothesis. -/\n"
                "theorem s31_eq_six (claims : ∀ c ∈ data, ReplayTrueText S31Replay64.t64 c.root c.rows) :\n"
                "    IsMinimumSide 31 6 :=\n"
                "  S31Replay64.s31_eq_six_of_all_rows data all_ok covers claims\n\n"]
    fin += ["end P6\n\n#print axioms P6.s31_eq_six_of_rows\n" + ("#print axioms P6.s31_eq_six\n" if full else "")
            + ("#print axioms P6.s31_eq_six_except\n" if skipped else "")]
    (out/"P6Final.lean").write_text("".join(fin))
    (out/"index.json").write_text(json.dumps(index, indent=1, sort_keys=True) + "\n")
    print("classes", len(rows), "of 273, leaves", sum(r[4] for r in rows), "chunks", len(chunks),
          "full" if full else f"{273 - len(rows)} without a part file or skipped", "skipped", sorted(skipped),
          "part leaves differ:", [k for k, v in index.items() if "skipped" not in v and v["part_leaves"] != v["leaves"]])


if __name__ == "__main__":
    main()
