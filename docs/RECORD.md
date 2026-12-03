# Record of the work

Dated key events, 2026, times local (Eastern European Time, UTC+2). The working notes these are taken from are not published.

| date | event |
|---|---|
| 26 November | The box form for side 6 and a prototype of the search on the 33 marks. The cover premise proved exactly in rationals (`tools/cover6.py`, `test_cover6.py`). |
| 26–27 November | The band guard, guard-directed branching, the engine settings, the census of the 528 vacant pairs and 273 classes, and the mirror reduction. |
| 28 November | Review of the class route; cheaper nodes and smaller trees; overnight search. |
| 29 November | The resumable replay and the merge step (`tools/replay_merge.py`). Lean: the trusted-engine chain (`S31Engine.lean`, `S31Tree.lean`, `S31Guard.lean`, `S31Replay64.lean`, Parts 1–6 of the Lean plan), wired into the main build; the Lean receipt `f15b2379…`. The engine's rules written as mathematics (`docs/ENGINE_SPEC.md`), proved sound in Lean (Part 8), and a Lean leaf checker proved sound and run on a sample (Part 9). |
| 30 November, 00:03 | The search closed: a tree for each of the 273 classes. Classes re-searched under cheaper rules until 04:22; the replay split by subtree. |
| 30 November, 04:21–14:41 | Replay, first run, 10 workers. |
| 1 December, 01:57–12:08 | Replay, second run (resumed from the saved classes). |
| 1 December, 18:45–23:54 | Part 10: class 1fff7dfff proved free in Lean with no engine claim (`M3.class93_free`), 5 h 9 min on 4 processes. |
| 3 December, 02:22–02:52 | The replay's programs built three ways (as run, without fused multiply-adds, x86-64): identical tables and verdicts on the 4 from-scratch classes (8,459 leaves), two incremental classes and the feasible control. |
| 3 December, 02:53–05:57 | Replay, third run. At 05:57:34 the replay ended `COMPLETE`: 273 classes, 8,979,920 leaves, 0 failed, 230.0 CPU-hours in all. |
| 3 December | Re-check of the results: `lean_cover/check.py`, `tools/cover6.py`, `test_cover6.py`, `data/recount.py` (the verdict hash reproduced from the shipped rows). Lean Part 6: the rows of 272 classes assembled into `P6.s31_eq_six_except`; mutants of a part file refused. This repository assembled. |

## What changed in the programs during the work

* The trees of 1fbfffff7, 1ffefffef, the 50 full-row classes and seven others were re-searched on 30 November under
  cheaper rules before the replay; `data/cases.json.sources.json` gives the search that produced each final tree.
* `tools/n31b.py` was last changed when the replay began (30 November, 04:21); the replay's rows carry its program key
  (`433040d2b154d383…`), and the run refuses rows saved under another key.
* The Lean receipt `lean_cover/receipt.json` was written on 29 November, with the build of `n31b.py` before the split
  replay (`docs/REPLAY.md`, section 2).
