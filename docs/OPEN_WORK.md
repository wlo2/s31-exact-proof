# Open work: what others can complete

Written 3 December 2026. The result rests today on the replay (the engine run as compiled code) and, in Lean, on the
engine's claims for each verdict row. The plan below removes those claims class by class. Each item can be done on its
own, and the theorem shape already accepts partial progress: `S31Replay64.s31_eq_six_of_rows` takes rows for some
classes and `ClassFree` for the others, so every class proved free in Lean by other means shrinks the hypothesis.

## Where things stand

| piece | state |
|---|---|
| reduction to 273 classes, cover premise, mirror, grid | proved in Lean, standard axioms |
| table (64 bins): cover and rows | proved in Lean (`native_decide`) |
| trees, band guard, rows matching leaves | proved in Lean for 272 classes (`P6.s31_eq_six_except`) |
| the engine's rules (cuts, bans, sure points, arc pairs, conflicts) | proved sound in Lean (Part 8) |
| a leaf checker for the first stage | proved sound (`engineClaim_of_check`); closes 135 of 135 sampled `C1`/`C2` leaves |
| the incremental walk | proved sound (Part 10); one class done end to end (`M3.class93_free`, 1fff7dfff) |
| pigeonhole guard | not in Lean (one class) |
| fine stage (128 bins) | rules proved sound, but the fine rows' validity is not checked in Lean (it is a premise) |
| the walk on all classes | not run |

## Items

1. **The pigeonhole guard in Lean (small).** Class 1fffffcff (index 228) has 223 pigeonhole leaves (`P0` 100, `P1`
   123); it is the `rest` hypothesis of `P6.s31_eq_six_except`. Needed: a Lean test `pigeonOK` stated like
   `verify_pigeon` in `tools/n31b.py` (more than 5k boxes, each box's live centre range within chord depth of one of k
   lines, with the split form), its soundness from the chord lemma behind `band_sound` (`S31Guard.lean`) and a
   pigeonhole count, and a `pigeon` leaf in the tree format of `part3/export.py` and `S31Tree.lean`. Then
   `part6/all.py` writes `P6.s31_eq_six`, whose only hypothesis is the rows' claims. *Alternative without new Lean:*
   replace the class's tree by one without pigeonhole leaves (other closed trees of about 10,000 nodes exist,
   `data/cases.json.sources.json`) and replay that class (minutes); the receipt and the verdict hash then change.
2. **The fine stage in Lean (Part 11).** 14,186 closed rows (`F1`, `F2`) and some guard rows come from the fine stage on
   128 bins. Lean has the rules (`closes_of_fine`, `stateClaim_of_fine`), but not the check that the fine rows the
   engine builds are valid. Its premise `RowsOK` on grid 128 is argued with margins in `docs/ENGINE_SPEC.md` §5.6, and
   no exact check has been run. Part 2's quadratic method (`part2/gen2.py`, `binQuadOK`) is the template. Also: guard
   boxes printed on grid 128 (Part 10 handles grid 64 only).
3. **Speed of the Lean walk.** Today a cut step takes 14.8 s in the standalone binary and 23.9 CPU-s inside Lean. A
   profile of one node shows `banTab` and `tileConflict` recomputing the convex hull of each sure region for every
   pair. Computing it once per tile and round looks like a 2–3× gain (measured for `banTab`, estimated for the
   rest). It should go in a new file as a memoised round with a proof that it equals `round`, so that the proof of
   class 1fff7dfff stays valid. Skipping unchanged tiles may add 1.5–2×. Why Lean's own process is 1.6–1.8 times slower
   than the binary is not known.
4. **The walk on every class (Part 12).** 17.96 M nodes. At today's speed that is 73,600 (binary) to 119,300 (Lean)
   CPU-hours, so it needs the speed work, many cores, or both. The work is independent per class and per range of leaves
   (`S31WalkRange.lean`). Run the ranges in a random fixed order, so that any prefix is a fair sample of the rate. Each class
   finished gives `ClassFree` for it with no engine claim. With all 273, `S31Classes.s31_eq_six_of_classes` gives
   s(31) = 6 with only `native_decide` facts beyond the standard axioms. The pieces for one class: `part10/m3/gen.py`,
   `run_all.sh`.
5. **An independent replay.** Run `docs/REPLAY.md` §3 on another machine, compiler and operating system (Linux, x86-64,
   GCC), and compare `verdict_sha256` and the part files' SHA-256 with `data/classes.csv`. 230 CPU-hours.
6. **A clean-room check of the engine's rules.** `docs/ENGINE_SPEC.md` states the rules as mathematics, without code.
   A second implementation written from it alone, in exact arithmetic, run on a sample of closed leaves, would be a
   line of support that shares nothing with the engine.
7. **`verify_band` and `bandOK`.** The replay ran the Python test, and the Lean premise names the Lean one. They agree on
   1,000 box sets (`part4/`). A proof that they are equal, or a run of `bandOK` itself on the printed boxes, would close
   that gap. Item 4 makes it moot.
8. **Review by a human.** Most useful on the statement of `ClassFree` and the claims (`docs/PREMISES.md` §4), the
   proofs in `docs/ENGINE_SPEC.md`, and the reduction in `S31Classes.lean`.
9. **The licence of the engine.** Mira Cult's sources carry no licence (jlevy/squares#1050). The replay downloads them
   and runs them. Their files are not in this repository, but `tools/n31b.py`'s patches quote about 5.9 KB of their code
   (`THIRD_PARTY_NOTICES.md`). A licence would settle that and allow a self-contained archive. Items 2–4 remove the
   engine from the proof altogether.

## Not open

The cover premise, the class count, the mirror reduction, the table and the band guard's soundness are proved in Lean
with no hypothesis, and the replay is complete: no class is open.
