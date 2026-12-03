# Issue text for jlevy/squares

Title and body of the registration request, for the template `result-registration.md`. Not posted yet; the issue gives
the full commit id of the tag `claim-2026-12-03`.

**Title.** `s(31) = 6: exact value, closing the open case n = 31: registration request`

**Credit name.** wlo2

**Claim.** One new claim for 31 unit squares.

| # | claim | status |
|---|---|---|
| 1 | `s(31) >= 6` | new. Every packing of 31 unit squares has side at least 6. The 6 × 6 grid gives the upper half, so this gives `s(31) = 6`, the case k = 6 of s(k² − 5) = k (#973 reports k ≥ 7). |

The record now holds the lower bound 2391/400 = 5.9775 (T-232) and the upper bound 6. Open reports for n = 31 include
#1112 (`2989/500`, ours) and de Winter's #1039, #1042 and #1060.

**Certificate.** [wlo2/s31-exact-proof](https://github.com/wlo2/s31-exact-proof), tag `claim-2026-12-03` (the issue gives the full
commit id). A reviewer should start with `REVIEW_GUIDE.md`; the claims in checkable form are in `claims.yaml`;
what others can complete is in `docs/OPEN_WORK.md`.

- **Method.** Stromquist's box form: a packing in side L < 6, scaled by 6/L, is 31 disjoint open boxes of side σ > 1
  in [0, 6]². Wolfram Bentz's 33 marks (arXiv:1606.03746, Fig. 3, the red set) are placed so that every closed unit
  square inside the board contains one (`tools/cover6.py`, exact; `S31Cover.strict_cover_premise`, Lean). Each box owns
  its nearest mark, so two marks are vacant: 528 pairs, 273 classes up to the mirror x ↦ 6 − x.
- **Trees and leaves.** For each class a tree of cuts on the boxes' centres and angle bins (17,959,567 nodes,
  8,979,920 leaves, `data/cases.json.xz`). At each leaf either the engine proves the query infeasible, or a guard closes
  it: six boxes on one line, each meeting it in a chord longer than 1, do not fit on a segment of length 6 (band guard,
  6,680,735 leaves); one class uses a pigeonhole form of it for more than 5k boxes around k lines (223 leaves).
- **Engine.** Mira Cult's geometry kernel of the n = 18 proof (Mira-Cult/math, commit `78bec6aa`), downloaded at run
  time and checked by Git blob hash, rules unchanged, on a 64-bin table of the 33 marks. De Winter's print patch makes it
  print boxes at guard leaves; an incremental driver written here asks it along each path for 269 classes. The program
  `tools/n31b.py` is an adaptation of de Winter's `n20.py`. The engine's sources carry no licence (#1050); they are not in
  the repository, but `n31b.py`'s patches quote about 5.9 KB of them (`THIRD_PARTY_NOTICES.md`).
- **Bytes.** The trees (`data/cases.json.xz`, 22.8 MB) and the 8,979,920 verdict rows (`data/parts.tar.xz`, 63.8 MB, one
  file per class, each file's SHA-256 in `data/classes.csv`) are in the repository. The replay's certificate
  (13.5 GB) and verdict file (8.2 GB) are in the release asset `n31_replay_out.zip` of the tag (518 MB), byte for byte
  (`data/RUN_SHA256`). The verdict hash is
  `127a5091d5b32ac56291234e3af795099da04f6dcf1a9d3d21cb9228ce57c934`.
- **Formalisation.** `lean_cover/` has the Lean 4 theorem `P6.s31_eq_six_except : IsMinimumSide 31 6` (chelokot's
  statement), from two hypotheses: `claims`, that each verdict row of 272 classes is right about its query (a closed row:
  no placement fits; a guard row: the printed boxes hold every placement), and `rest`, `ClassFree` for class 1fffffcff,
  whose pigeonhole leaves have no Lean lemma yet. Lean proves the scaling, the cover premise, the reduction to 273 classes
  and the mirror (`S31Classes.s31_eq_six_of_classes`, standard axioms), and checks the 64-bin table, every tree, every
  guard leaf's band test and the match of all 8,975,239 rows with their leaves (81 `native_decide` facts). Separately,
  the engine's rules are proved sound in Lean, and class 1fff7dfff is proved free in Lean with no engine claim
  (`M3.class93_free`).

**Checking.**

| checker | arithmetic | what it accepted |
|---|---|---|
| the engine (`verify1`/`report` for 4 classes, `inc_plain` for 269) | integer polygons; floating point only to propose sure points, each checked in integers | 2,298,962 closed leaves (`C1` 2,247,463, `C2` 37,313, `F1` 14,026, `F2` 160) |
| `verify_band`, `verify_pigeon` (`tools/n31b.py`, written apart from the search) | exact integers | 6,680,735 band leaves and 223 pigeonhole leaves on the boxes the engine printed |
| the replay as a whole (`tools/n31b.py`) | | 273 of 273 classes, 8,979,920 leaves, 0 failed, 230.0 CPU-hours on an Apple M4, ended 3 December 2026 (`data/n31_receipt.json`); the feasible control (25 boxes of side 11/10) stays open and fires no guard |
| Lean (`lean_cover/`, Part 6) | exact; `native_decide` | the table, 272 trees and all their rows; `P6.s31_eq_six_except` |
| Lean walk (Part 10) | exact | class 1fff7dfff, 1,350 leaves, with no engine claim (5 h 9 min on 4 processes) |
| `tools/cover6.py`, `S31Cover.strict_cover_premise` | exact rationals; Lean kernel | the cover premise, by two methods |
| `data/recount.py` (standard library) | exact | the classes, the trees' sizes, the verdict counts and the verdict hash, from `data/` alone |

- **Rerun.** `CAP=6 BOX_SMAX=3000/2989 BOX_OWN=closed REPLAY_PARTS=DIR python3 -I tools/n31b.py --cases cases.json --out out --jobs 10`
  (`docs/REPLAY.md`). It downloads and checks the engine's sources, builds the programs, rebuilds the tables and replays
  every leaf. Cost: 230 CPU-hours. The programs were also built without fused multiply-adds and for x86-64, with the
  same tables and verdicts on the samples tried.
- **Recount.** `python3 -B data/recount.py`: 33 marks, 528 pairs, 273 classes, the mirror cuts, the trees' SHA-256 and
  sizes, every part file's SHA-256 and counts, and the verdict hash; 3 minutes.
- **Lean assembly.** `python3 -I lean_cover/part6/all.py …`, then `zsh lean_cover/part6/run_par.sh 4`: about 10 minutes
  after the main build.
- **Negative controls.** Lean refuses mutated part files (a dropped row, a wrong stage, wrong tiles, a wrong path, a guard
  row at an engine leaf, grid 0, a duplicate row, a trailing line; `lean_cover/part6/mutate.py`), seven mutated trees
  (`lean_cover/part3/TreeTest.lean`) and mutated guard box sets (`lean_cover/part4/`); the Lean walk leaves three mutated
  trees open (`lean_cover/part10/mut.py`); `tools/test_cover6.py` checks that racks with a mark dropped or moved fail.
- **Outside review.** None.

**What the checkers share.**

- The search produced every tree and the engine every closed verdict and every printed box. The replay, the Lean
  assembly and the recount all read the same files.
- Lean checks the rows' form and their match with the trees, not the engine's verdicts, except for the class walked
  in Lean. The Lean rules and walk were written from a specification (`docs/ENGINE_SPEC.md`) whose author had read the
  engine's code.
- `bandOK` (Lean) and `verify_band` (Python) were written by one author; they agree on 1,000 box sets, and their
  equality is not proved. The pigeonhole guard has one implementation.
- All programs and proofs were written by AI models of one family and read by no human (`docs/INDEPENDENCE.md`).

**Not done.**

- No human has checked the proofs or the programs. No outside review.
- The Lean theorem assumes the engine's claims for 8,975,239 rows, which the replay established by running compiled
  C++ once, on one machine and toolchain (Apple M4, Apple clang 21.0.0, Python 3.13.12).
- `ClassFree` for class 1fffffcff is a hypothesis in Lean; the replay closed it.
- The fine stage's own 128-bin rows are argued with margins (`docs/ENGINE_SPEC.md` §5.6), not checked exactly.
- The Lean walk, which needs no engine claim, ran on one class of 273. All classes would take 73,600 to 119,300
  CPU-hours at today's speed. `docs/OPEN_WORK.md` lists this and the other open items for anyone who wants to take
  them.
- Replay by an independent party on another machine has not been done.

**Lineage and credit.** The box form is Stromquist's. The marks are Wolfram Bentz's red set (arXiv:1606.03746). The
geometry kernel is Mira Cult's, from the n = 18 proof (Mira-Cult/math). The program is an adaptation of Joost de
Winter's `n20.py` (MIT), and the print patch is his. The statement `IsMinimumSide`, the grid and the staggered-lattice
theorem used for the cover premise are chelokot's Square Packing Archive (Apache-2.0). The lower bound this replaces is
Hosono's fine-net certificate (T-232). Suggested credit: wlo2 after de Winter, Mira Cult and Bentz.

**AI assistance.** Claude (Anthropic), working as an AI agent in Claude Code, did the research, devised the box form,
the guards and the search, wrote the programs, the checkers and the Lean proofs, ran the computations and drafted this
submission, under my direction. I chose the problem and approved each step.
