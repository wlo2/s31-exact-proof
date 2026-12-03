# Packing 31 unit squares in the smallest square

A reviewer should start with [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md), which states what is claimed, what each claim rests on,
where to attack first and what each check costs. The claims in checkable form are in [`claims.yaml`](claims.yaml). What is
not finished, and how others can finish it, is in [`docs/OPEN_WORK.md`](docs/OPEN_WORK.md).

This repository contains a computer-assisted proof that 31 unit squares with disjoint interiors do not fit in a square
of side below 6, with the search trees, the verdict rows of the replay, the programs, the records and the Lean sources
behind it. Here s(31) is the smallest side of a square that contains 31 unit squares with disjoint interiors. The 6 × 6
grid holds 36 unit squares, so the result gives s(31) = 6. It is the k = 6 case of s(k² − 5) = k; k = 7, 8 and 9 are settled
by covers and k ≥ 10 by T-298. Before this work the tracker of the Squares Project recorded 2391/400 = 5.9775 ≤ s(31) ≤ 6
(T-232, Hosono).

## Claims and status

| claim | status |
|---|---|
| s(31) ≥ 6 | all 273 vacancy classes of the 33 marks are closed by the replay: 8,979,920 leaves, 0 failed, verdict hash `127a5091…` (`data/n31_receipt.json`). In Lean: s(31) = 6 is proved from the replay's verdict rows of 272 classes and one class statement (below) |
| s(31) = 6 | the above and the grid |

The Lean theorem `P6.s31_eq_six_except` (`lean_cover/part6/all/P6Final.lean`) is conditional on two things:

* `claims`: every verdict row of the 272 classes is right about its query. A closed row claims that the engine's query
  is infeasible (`EngineClaim`); a guard row claims that boxes printed by the engine hold every feasible placement
  (`StateClaim`). Those boxes passing the band test is checked in Lean. These are the trusted claims of the engine, which the
  replay established by running it.
* `rest`: `ClassFree` for class 1fffffcff (index 228), whose tree uses 223 pigeonhole guard leaves, for which Lean
  has no lemma yet. The replay checked them with `verify_pigeon` (Python, exact integers).

Everything else is checked by Lean: the scaling from side L < 6 to 31 boxes of side > 1 in [0, 6]², the cover premise
(every closed unit square in (0, 6)² contains a mark), the reduction to 273 classes and the mirror, the 6 × 6 grid, the
64-bin table's cover and rows, every tree's cuts and its root, every guard leaf's band test, and the match of every row
with its leaf. One class (1fff7dfff) is also proved free in Lean with no engine claim at all, by a Lean checker whose
soundness is proved (`M3.class93_free`, `lean_cover/part10/m3/`).

## How the proof works

Scale a packing of 31 unit squares in side L < 6 by 6/L: it becomes 31 disjoint open boxes (squares of side σ > 1) in
[0, 6]². That is Stromquist's box form; it turns the equality at the limit into a strict inequality. Thirty-three marks,
the red set of Bentz (arXiv:1606.03746, Fig. 3: rows y = 7/8 + (17/20)(i − 1), five or six marks each), are placed so that
every closed unit square inside the board contains one (`S31Cover.strict_cover_premise`, Lean; `tools/cover6.py`, exact).
Each box owns its nearest mark, so two marks are vacant: 528 pairs, 273 classes up to the mirror x ↦ 6 − x
(`data/recount.py`). For each class a tree of cuts splits the boxes' positions and angles. At each leaf either the engine
proves the query infeasible, or a guard closes it: the band guard finds six boxes whose centres lie on one line within
the depth at which a box meets the line in a chord longer than 1, and six disjoint chords longer than 1 do not fit on a
segment of length 6. The pigeonhole guard does the same for more than 5k boxes around k lines. The engine is Mira Cult's
geometry kernel of the n = 18 proof, built from the pinned sources and run on a table of the 33 marks built by this
project. The kernel's rules are not changed: the programs add de Winter's print patch for guard leaves, and for 269
classes an incremental driver written here replaces the program's main function and asks the kernel along each path.
`docs/METHOD.md` gives the details.

## Checkers

* `tools/n31b.py` replays every leaf and writes the verdict rows: the engine for closed leaves, `verify_band` and
  `verify_pigeon` (written apart from the search) for guard leaves, a feasible control (a real packing of 25 squares stays
  open, and no guard fires on it).
* `data/recount.py` (standard library) recounts the classes, the trees and the rows, and recomputes the verdict hash.
* Lean (`lean_cover/`): the reduction, the table, the trees, the band guard and the match of rows and leaves for 272
  classes (Part 6, `P6.s31_eq_six_except`); a Lean leaf checker with its soundness proved (`engineClaim_of_check`), run on
  a sample, and on one whole class.

`docs/INDEPENDENCE.md` records who wrote each program, what its author read and what the programs share.

## How to reproduce

`docs/REPLAY.md` gives one command for each check and its cost. Quick checks without a build:

    python3 -B data/recount.py          # classes, trees, rows and the verdict hash, from data/ (3 min; --quick: 20 s)
    python3 -B tools/cover6.py          # the cover premise in exact rationals (1 s)

The Lean assembly of the 272 classes from the shipped rows takes about 10 minutes on 4 processes after the main build.
The full replay, which regenerates the rows, takes 230 CPU-hours.

## Layout

* Documents: `REVIEW_GUIDE.md`, `claims.yaml`, `LICENSE`, `THIRD_PARTY_NOTICES.md`; `docs/`: `METHOD.md`, `PREMISES.md`,
  `REPLAY.md`, `OPEN_WORK.md`, `INDEPENDENCE.md`, `AI_ASSISTANCE.md`, `RECORD.md`, `ENGINE_SPEC.md`, `ISSUE_FINAL.md`,
  `FILING_CHECKLIST.md`.
* `data/`: `cases.json.xz` (the 273 trees, the replay's input), `parts.tar.xz` (the 8,979,920 verdict rows, one file per
  class), `classes.csv` (one row per class: vacant marks, root cut, nodes, leaves, verdicts, SHA-256 of its rows),
  `marks.json`, `n31_receipt.json`, `n31_orientation_intervals.json`, `cases.json.sources.json` (which search produced each
  tree), `SHA256SUMS` (the shipped files), `RUN_SHA256` (the unpacked rows and the replay's outputs that are not
  shipped), `recount.py`.
* `tools/`: `n31b.py` (search and replay), `cover6.py` and `test_cover6.py` (the cover premise), `replay_merge.py` (how the
  tree of each class was picked).
* `lean_cover/`: the Lean sources and their build and check scripts (`BUILD.md`); `part2/`–`part10/`, one folder per part
  of the Lean work (`lean_cover/part6/` is the assembly).
* `third_party/README.md`: the pinned upstream sources a run fetches; none is copied here.
* Release asset `n31_replay_out.zip` of the tag `claim-2026-12-03` (518 MB, 21.7 GB unpacked): the replay's full output, the certificate
  `n31_certificate.json` and the verdict file `n31_verdicts.json` (`docs/REPLAY.md`, section 3).

## Credit and licences

Credit: wlo2. Suggested credit: **wlo2 after de Winter, Mira Cult and Bentz**: the program is an adaptation of Joost de
Winter's n = 20 program, the geometry kernel is Mira Cult's, and the marks are Wolfram Bentz's red set.

Claude (Anthropic), working as an AI agent in Claude Code, did the research, devised the box form, the guards and the
search, wrote the programs, the checkers and the Lean proofs, ran the computations and drafted this repository, under the
author's direction. The author chose the problem and approved each step. The facts are in `docs/AI_ASSISTANCE.md`.

Code, Lean sources and data are under the MIT licence, documents, receipts and records under CC BY 4.0, both held by wlo2
(`LICENSE`). `tools/n31b.py` is derived from de Winter's `n20.py` (MIT). The Lean files in `lean_cover/ported/` are
chelokot's Square Packing Archive (Apache-2.0). Mira Cult's sources carry no licence (jlevy/squares#1050). Their files
are not in this repository: `n31b.py` downloads them from the pinned commit and checks each file's Git blob hash. But
`n31b.py` patches them by text replacement, and its patches quote about 5.9 KB of their code verbatim (70 passages of
30 characters or more, the longest 957 characters). About 4.6 KB of that is in search-only speed-ups, and about 1.1 KB
in the replay's incremental driver and table builder. `THIRD_PARTY_NOTICES.md` gives the details.

## Limitations

No human has reviewed any program, proof or document. All authors belong to one model family, so a shared misreading of
the problem cannot be excluded. The Lean theorem is conditional on the engine's claims for 8,975,239 rows and on one class
statement. The engine's rules are stated as mathematics with proofs (`docs/ENGINE_SPEC.md`) and partly proved in Lean
(Parts 8–10), but the Lean checker has not been run on all classes: at its present speed that is 74,000–119,000 CPU-hours
(`docs/OPEN_WORK.md`). The replay ran on one machine and toolchain. A replay by an independent party has not been done.
