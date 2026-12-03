#!/usr/bin/env python3
"""Build the Lean proofs and write lean_cover/receipt.json.

Two theorems are built: S31Cover.strict_cover_premise (the cover premise) and S31Classes.s31_eq_six_of_classes
(s(31) = 6 from the 273 per-class statements ClassFree, which the engine certifies).  With them, the trusted-engine
chain (S31_LEAN_PLAN.md section 10): S31Replay64.s31_eq_six_of_rows and s31_eq_six_of_all_rows, s(31) = 6 from the
replay's verdict rows on the 64-bin table (the per-class data waits for the replay; lean_cover/part6).

Checks, in order:
- the port: every file in ported/ equals chelokot's file in third_party/chelokot_spa, except Area.lean, whose
  diff against it must be exactly ported.patch;
- the build: build.sh exits 0, prints no error and no sorry, and prints exactly these axioms lines: the standard
  three [propext, Classical.choice, Quot.sound] for the three class-split theorems and S31Engine's band_sound,
  classFree_of_replayText and s31_eq_six_of_full_replay; for the two S31Replay64 theorems, those three and the two
  native_decide facts S31Replay64.cover64 and S31Replay64.rows64 (the 64-bin table's cover and rows checks);
- the table: n31b's own builder (box_certified_init, run as every run runs it, on the pinned Mira sources) writes
  exactly part2/initial-64, the table S31Replay64 reads;
- the marks: markList in S31Cover.lean equals cover6.default_marks() (the marks of tools/n31b.py);
- the classes: classList in S31Classes.lean is n31b.classes() in its order, with n31b.mirror_cut() as the cut,
  translated from n31b's mark order to markList's by coordinates; each cut is (j, 0, 3000000), which the pinned
  engine source (Mira Cult's split_variant.py, blob checked against n31b.BLOBS) applies as centre x <= 3;
  the mirror table in S31Classes.lean is x -> 6 - x on markList.
The receipt records the SHA-256 of every source in lean_cover; n31b.py checks those before naming the proof.

Usage (from s31_marks): python3 -I lean_cover/check.py
"""
import hashlib, json, os, re, subprocess, sys
from fractions import Fraction as F
import os
from pathlib import Path
import importlib.util

sys.dont_write_bytecode = True   # importing tools/*.py must not write tools/__pycache__

HERE = Path(__file__).resolve().parent
ORIG = HERE.parent/"third_party"/"chelokot_spa"/"formal"/"SquarePackingArchive"
PORT = HERE/"ported"/"SquarePackingArchive"
MODS = ["Geometry", "Area", "Unavoidable", "BoundaryUnavoidable", "Triangle", "Friedman", "FriedmanStrip",
        "StaggeredLattice", "Records/SquareNumbers"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MANIFEST = Path(os.environ["LEAN_PKGS"]).parent.parent/"lake-manifest.json"
CHELOKOT = "e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e"
TOOLS = HERE.parent/"tools"
BOX_SMAX = "3000/2989"           # the closed-mode runs (classes() and mirror_cut() do not depend on it)
THEOREMS = ["S31Cover.strict_cover_premise", "S31Classes.s31_eq_six_of_classes", "S31Classes.s31_eq_six_of_engine"]
ENGINE_THEOREMS = ["S31Engine.band_sound", "S31Engine.classFree_of_replayText", "S31Engine.s31_eq_six_of_full_replay"]
NATIVE = ["S31Replay64.cover64._native.native_decide.ax_1_1", "S31Replay64.rows64._native.native_decide.ax_1_1"]
REPLAY_THEOREMS = ["S31Replay64.s31_eq_six_of_rows", "S31Replay64.s31_eq_six_of_all_rows"]
ENGINE_SOURCES = ["S31Engine.lean", "S31Table.lean", "S31Init.lean", "S31Tree.lean", "S31Guard.lean",
                  "S31Assembly.lean", "S31Replay64.lean", "part2/initial-64", "part2/cert-64"]


def lean_marks(text):
    """The (x, y) pairs of markList in S31Cover.lean, as Fractions (shared with tools/n31b.py)."""
    body = text.split("def markList : List (ℚ × ℚ) :=", 1)[1].split("theorem markList_length", 1)[0]
    return [(F(x), F(y)) for x, y in re.findall(r"\(\s*([0-9/]+)\s*,\s*([0-9/]+)\s*\)", body)]


def lean_classes(text):
    """classList and the mirror table of S31Classes.lean."""
    body = text.split("def classList : List ClassEntry :=", 1)[1].split("theorem classList_length", 1)[0]
    entries = [(int(a), int(b), None if c == "none" else int(c[5:]))
               for a, b, c in re.findall(r"\((\d+), (\d+), (none|some \d+)\)", body)]
    mtab = text.split("def mirror : Fin 33 → Fin 33 :=", 1)[1].split("]", 1)[0].split("![", 1)[1]
    return entries, [int(v) for v in mtab.split(",")]


def axioms_of(out):
    """theorem -> axioms, from every "'<theorem>' depends on axioms: [...]" in the output (Lean wraps long lists)."""
    flat = re.sub(r"\s+", " ", out)
    return {m.group(1): [a.strip() for a in m.group(2).split(",")]
            for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat)}


def load_n31b():
    os.environ.update(CAP="6", BOX_SMAX=BOX_SMAX, BOX_OWN="closed")
    spec = importlib.util.spec_from_file_location("n31b", TOOLS/"n31b.py")
    n = importlib.util.module_from_spec(spec); spec.loader.exec_module(n)
    return n


def engine_table(n, bins):
    """The bytes of n31b's table for `bins` bins, built as a run builds it: box_certified_init on the pinned Mira
    sources (copied and hash-checked by n31b.checked_sources from third_party/mira), with n31b's marks."""
    import tempfile
    cwd = os.getcwd()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp); src = tmp/"source"; src.mkdir()
        n.checked_sources(src, (HERE.parent/"third_party"/"mira").resolve())
        sys.path.insert(0, str(src)); os.chdir(src)
        try:
            import check_stabs, nearest_rack, rack_lattice_input
            for module in (check_stabs, nearest_rack, rack_lattice_input):
                module.marks = n.marks
            n.box_certified_init(n.SPEC, bins, tmp/f"initial-{bins}", n.BOX_SMAX)
            return (tmp/f"initial-{bins}").read_bytes()
        finally:
            os.chdir(cwd); sys.path.remove(str(src))


def engine_classes(n, lm):
    """(a, b, cut) for each class of n31b.classes(), in its order and in markList indices."""
    em = n.marks(n.SPEC)
    assert len(em) == 33 and sorted(em) == sorted(lm), "n31b marks differ from markList"
    idx = [lm.index(p) for p in em]
    out = []
    for mask in n.classes():
        a, b = sorted(idx[i] for i in range(33) if not mask >> i & 1)
        cut = n.mirror_cut(mask)
        assert cut is None or (cut[1] == 0 and cut[2] == 3_000_000), ("unexpected cut", hex(mask), cut)
        out.append((a, b, None if cut is None else idx[cut[0]]))
    sv = (HERE.parent/"third_party"/"mira"/"split_variant.py").read_bytes()
    assert hashlib.sha1(b"blob %d\0" % len(sv) + sv).hexdigest() == n.BLOBS["split_variant.py"], "split_variant.py"
    assert sv.count(b"HP h=t==0?HP{1,0,v}:") == 1, "cut axis 0 is not centre x <= v"
    return out


def main():
    for m in MODS:
        a, b = (ORIG/f"{m}.lean").read_bytes(), (PORT/f"{m}.lean").read_bytes()
        if m == "Area":
            d = subprocess.run(["diff", "-u", str(ORIG/"Area.lean"), str(PORT/"Area.lean")], capture_output=True)
            keep = lambda s: [l for l in s.splitlines() if not l.startswith((b"---", b"+++"))]
            assert keep(d.stdout) == keep((HERE/"ported.patch").read_bytes()), "Area.lean differs from ported.patch"
        else:
            assert a == b, f"{m}.lean differs from chelokot's"
    r = subprocess.run(["zsh", str(HERE/"build.sh")], capture_output=True, text=True)
    out = r.stdout + r.stderr
    assert r.returncode == 0, out[-3000:]
    assert not re.search(r": error", out), out[-3000:]
    lines = [f"'{t}' depends on axioms: [{', '.join(AXIOMS)}]" for t in THEOREMS]
    ax = axioms_of(out)
    expect = {**{t: AXIOMS for t in THEOREMS + ENGINE_THEOREMS}, **{t: AXIOMS + NATIVE for t in REPLAY_THEOREMS}}
    assert out.count("depends on axioms") == len(expect) and all(l in out for l in lines), out[-3000:]
    assert {t: sorted(a) for t, a in ax.items()} == {t: sorted(a) for t, a in expect.items()}, (ax, out[-3000:])
    assert "declaration uses 'sorry'" not in out, out[-3000:]

    spec = importlib.util.spec_from_file_location("cover6", HERE.parent/"tools"/"cover6.py")
    cov = importlib.util.module_from_spec(spec); spec.loader.exec_module(cov)
    lm = lean_marks((HERE/"S31Cover.lean").read_text())
    assert len(lm) == 33 and sorted(lm) == sorted(cov.default_marks()), "markList differs from cover6's marks"
    entries, mtab = lean_classes((HERE/"S31Classes.lean").read_text())
    assert mtab == [lm.index((6 - x, y)) for x, y in lm], "mirror table is not x -> 6 - x"
    n = load_n31b()
    expected = engine_classes(n, lm)
    assert entries == expected and len(entries) == 273, "classList differs from n31b.classes()"
    table = engine_table(n, 64)
    assert table == (HERE/"part2"/"initial-64").read_bytes(), "part2/initial-64 is not n31b's 64-bin table"

    lean = subprocess.run(["lean", "--version"], capture_output=True, text=True, cwd=HERE).stdout.strip()
    mathlib = next(p["rev"] for p in json.loads(MANIFEST.read_text())["packages"] if p["name"] == "mathlib")
    names = (["S31Cover.lean", "build.sh", "check.py", "NOTICE.md", "lean-toolchain", "ported.patch",
              "ported/LICENSE", "S31Classes.lean"] + [f"ported/SquarePackingArchive/{m}.lean" for m in MODS]
             + ENGINE_SOURCES)
    receipt = {
        "status": "LEAN_COVER_PROVED",
        "theorem": "S31Cover.strict_cover_premise: every closed unit square, any orientation, lying strictly "
                   "inside (0,6)^2 contains one of the 33 marks of markList",
        "axioms": AXIOMS,
        "marks": [[str(x), str(y)] for x, y in lm],
        "lean": lean,
        "mathlib": mathlib,
        "chelokot_commit": CHELOKOT,
        "reduction": {
            "theorem": "S31Classes.s31_eq_six_of_classes: for every smax > 1, if ClassFree smax e holds for each "
                       "of the 273 entries e of classList, then IsMinimumSide 31 6, i.e. s(31) = 6",
            "engine_theorem": "S31Classes.s31_eq_six_of_engine: the same at smax = " + BOX_SMAX,
            "hypothesis": "ClassFree smax (a, b, cut): no open boxes of one side in (1, smax], one per mark other "
                          "than a and b, with first-quadrant unit frames, inside [0,6]^2, pairwise disjoint, each "
                          "holding its mark in the closed concentric unit square, with no mark (vacant ones "
                          "included) strictly nearer to a box's centre than its own, in the max norm of the box's "
                          "frame, and, if cut = some j, with centre x <= 3 for box j",
            "classes": len(entries),
            "cut_classes": sum(c is not None for *_, c in entries),
            "box_smax": BOX_SMAX,
            "axioms": AXIOMS,
            "n31b_sha256": hashlib.sha256((TOOLS/"n31b.py").read_bytes()).hexdigest(),
        },
        "trusted_engine": {
            "theorem": "S31Replay64.s31_eq_six_of_rows: for classes given with their files (classList index, mask, "
                       "root line, tree, replay part file) passing S31Engine.replayOK on the 64-bin table, the rows' "
                       "claims and ClassFree " + BOX_SMAX + " for the other classes give IsMinimumSide 31 6",
            "full_theorem": "S31Replay64.s31_eq_six_of_all_rows: the same for classes covering all of classList, "
                            "with the rows' claims the only hypothesis",
            "hypothesis": "S31Engine.ReplayTrueText: every verdict row of the replay's part file is right about its "
                          "query (the class's owned tiles and the row's path) on the table: a C or F row's query "
                          "is infeasible on valid rows (EngineClaim); a G row's printed state is valid (StateClaim) "
                          "and passes bandOK, which verify_band computes",
            "checked_in_lean": "the table's rows and cover (Part 2), the root line against the classList entry, "
                               "the tree's cuts and shape, the guard tiles owned, the band guard sound (Part 4), "
                               "the rows paired one to one with the tree's leaves by path (Part 6)",
            "trusted": ["Mira Cult's engine rules", "de Winter's print patch", "the incremental driver (inc_plain)",
                        "g++", "verify_band computing bandOK", "the replay writing each row for the path it ran",
                        "the Lean kernel and the native_decide compiler"],
            "table": {"bins": 64, "file": "part2/initial-64",
                      "sha256": hashlib.sha256(table).hexdigest(), "builder": "n31b.box_certified_init",
                      "certificate": "part2/cert-64"},
            "axioms": {t: expect[t] for t in ENGINE_THEOREMS + REPLAY_THEOREMS},
            "class_data": "lean_cover/part6 (all.py, run.sh): per-class batches, built once the replay's part files "
                          "exist",
        },
        "sources": {n: hashlib.sha256((HERE/n).read_bytes()).hexdigest() for n in names},
    }
    (HERE/"receipt.json").write_text(json.dumps(receipt, indent=1) + "\n")
    print("LEAN_COVER_PROVED;", *lines, *(f"'{t}' depends on axioms: {expect[t]}" for t in ENGINE_THEOREMS +
          REPLAY_THEOREMS), "part2/initial-64 is n31b's 64-bin table, " + hashlib.sha256(table).hexdigest()[:16],
          sep="\n  ")
    print("wrote", HERE/"receipt.json")


if __name__ == "__main__":
    main()
