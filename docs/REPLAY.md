# How to rerun each check

Written 3 December 2026. Times are from an Apple M4 (10 cores) with Apple clang 21.0.0, Python 3.13 and Lean 4.36.0.
Commands run from the repository's root unless stated.

## 0. Setup

* Python 3.10 or later; the checks of `data/` need only the standard library.
* For Lean: elan with Lean 4.36.0 (`lean_cover/lean-toolchain`), and a Lake project with Mathlib at
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, built. Set `LEAN_PKGS` to its `.lake/packages` folder
  (`lean_cover/BUILD.md`).
* For `lean_cover/check.py` and the replay: a C++ compiler called as `g++`, and the pinned upstream sources in
  `third_party/` (`third_party/README.md`). Nothing of them is in this repository.
* For the Lean assembly, the data unpacked where the scripts expect them (2.6 GB and 0.7 GB):

      mkdir -p runs/replay
      tar -xJf data/parts.tar.xz -C runs/replay
      xz -dc data/cases.json.xz > runs/replay/cases.json

## 1. Without a build

| check | command | cost |
|---|---|---|
| classes, trees, rows, verdict hash | `python3 -B data/recount.py` (`--quick` skips the rows) | 3 min (20 s) |
| cover premise, exact | `python3 -B tools/cover6.py` | 1 s |
| cover premise, controls (broken racks must fail) | `python3 -B tools/test_cover6.py` | 30 s |

## 2. Lean

| check | command | cost |
|---|---|---|
| main build: cover premise, reduction, trusted-engine chain | `zsh lean_cover/build.sh` | about 1 min (Mathlib built) |
| the same, with checks of axioms, marks, classes and the 64-bin table, writes `lean_cover/receipt.json` | `python3 -I lean_cover/check.py` | 70 s |
| Part 6: write the 78 batches from the data | `python3 -I lean_cover/part6/all.py runs/replay/cases.json runs/replay/parts lean_cover/part6/all` | 2 min |
| Part 6: build them and the final theorem | `zsh lean_cover/part6/run_par.sh 4` | 8 min on 4 processes (1,658 CPU-s), 3 GB of `.olean`; then `P6Final` 2 s |
| Part 6: mutants of one part file (dropped row, wrong stage, tiles, path, guard at an engine leaf, grid 0, duplicate, trailing line) | `python3 -I lean_cover/part6/mutate.py runs/replay/parts lean_cover/part6/mut`, then `lean lean_cover/part6/ReplayTest.lean` with `LEAN_PATH` as in `run.sh` | 20 s |
| Parts 2–4: all four tables, the tree test with mutations, the guard test | `zsh lean_cover/part2/run.sh`, `part3/run.sh`, `part4/run.sh` (from `lean_cover`) | minutes each; part4 first needs `part4/real_boxes.py` |
| Part 8: the engine's rules | `zsh lean_cover/part8/run.sh` (from `lean_cover`) | 23 s |
| Part 10, M3: class 1fff7dfff with no engine claim | build the library (`part10/native/build_all.sh`, then `dylib10.sh`; about 7 min on one core), then `zsh part10/m3/run_all.sh 4 DYLIB` (from `lean_cover`) | 5 h 9 min on 4 processes |

`check.py` records the SHA-256 of `tools/n31b.py` in `receipt.json`. The receipt shipped here was written when `n31b.py`
was the build before the split replay (`6f777cc3…`). A rerun on 3 December 2026 gave the same receipt except that one
field (`b436be83…`, the build that ran the replay). The replay's receipt names the shipped receipt
(`f15b2379…`). In the shipped `lean_cover/`, `build.sh`, `check.py` and `NOTICE.md` differ from the files that receipt
hashes only in the path and the name of the local Mathlib project (`lean_cover/BUILD.md`), so a rerun also changes
those three hashes.

## 3. The replay

    mkdir n31-replay-run && cd n31-replay-run
    CAP=6 BOX_SMAX=3000/2989 BOX_OWN=closed REPLAY_PARTS=$PWD/parts \
      python3 -I ../tools/n31b.py --cases ../runs/replay/cases.json --out out --jobs 10

* It downloads the 20 pinned Mira Cult sources and checks each file's Git blob hash. `--upstream DIR` reads them from
  a folder instead.
* It builds the programs, rebuilds the four tables, replays every leaf and ends with `COMPLETE` and exit 0. The
  receipt `out/n31_receipt.json` must give `verdict_sha256` `127a5091d5b32ac56291234e3af795099da04f6dcf1a9d3d21cb9228ce57c934`,
  the counts of `data/n31_receipt.json`, and every `parts/<mask>.json` the SHA-256 of `data/classes.csv`.
* Cost: 230.0 CPU-hours here (the sum of the classes' times), about 23 h on 10 workers. The final assembly writes
  `n31_certificate.json` (13.5 GB), `n31_verdicts.json` (8.2 GB) and a zip archive, so leave about 25 GB free.
* The output of the run of 3 December 2026 is the release asset `n31_replay_out.zip` of the tag `claim-2026-12-03` (518 MB).
  `unzip n31_replay_out.zip n31_certificate.json n31_verdicts.json` (22 GB) gives the two files with the SHA-256 of
  `data/RUN_SHA256`. Its receipt and `lean_cover/build.sh`, `check.py` and `NOTICE.md` are this repository's copies,
  with local paths removed; every other member is as the run wrote it.
* `REPLAY_PARTS` makes the run resumable: stop it by killing the `n31b.py` process, and run the same command again.
  Saved classes and blocks are keyed to the program's hash, the binaries and the tables, so a different machine or
  compiler starts from scratch.
* The programs that keep Mira Cult's build command (`report`, `verify0`, `verify1`, the table builder) contain six
  fused multiply-adds on arm64 with Apple clang, in the part that proposes sure points. A build without fusion and an
  x86-64 build gave the same tables and verdicts on the samples tried (`docs/RECORD.md`, 3 December). A Linux build
  with GCC and `-march=native` was not tried.
