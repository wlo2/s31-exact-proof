# Third-party notices

This repository builds on, copies parts of and is derived from the work below.

## Joost de Winter, `n20.py`

Source: https://github.com/JoostdeWinter/square-packing, `lower_n20/n20.py` at commit `dad9c3fd34`. Licence: MIT,
reproduced below. Research direction of that work: Joost de Winter; its AI author: GPT6.2 Astra (as its header states).

`tools/n31b.py` is an adaptation of `n20.py`: the download and hash check of the pinned sources, the case tree, the replay, the print patch that makes
the engine print bounding boxes (`diagnostic_program`), the feasible control and the receipt come from it. This
project added the box form for side 6, the band and pigeonhole guards and their checkers, the 33-mark rack, the
mirror reduction, the incremental driver, the search heuristics and the resumable replay.

```
MIT License

Copyright (c) 2026 Joost de Winter

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Mira Cult, geometry kernel of the n = 18 proof (no licence)

Source: https://github.com/Mira-Cult/math at commit `78bec6aacebf304d942a9225e16c2f18165778ff`, folder
`notes/geometry/unit-square-packing-18/replay/`, 20 files whose Git blob hashes `tools/n31b.py` lists (`BLOBS`). The
repository has no licence file. The tracker of the Squares Project asked for one on jlevy/squares#1050 (21 November
2026), and there was no answer as of 3 December 2026.

* None of these files is in this repository. `tools/n31b.py` downloads them at run time from the pinned commit, or reads
  them from `--upstream DIR`, and refuses any file whose blob hash differs.
* `tools/n31b.py` patches the C++ it builds from them by text replacement. Its patch strings quote about 5.9 KB of that
  code verbatim: 70 passages of 30 characters or more, the longest 957 characters. About 4.6 KB is in search-only
  speed-ups that the replay never runs (`MEMO_ROUND_OLD`, `MEMO_ROUND`, `LIN_CHANGES`, `diag_rounds`, `FAST_HELPER`,
  `fast_program`, `memo_rounds`). About 1.1 KB is in the replay's incremental driver (`INC_MAIN`, which replaces the
  program's `main`) and the table builder's patch (`box_certified_init`).
* The release asset `n31_replay_out.zip` contains the same `n31b.py` and none of the upstream files.
* The 64-bin table (`lean_cover/part2/initial-64`), the trees, the verdict rows and the receipts are this project's
  data, produced by running those programs.
* `docs/ENGINE_SPEC.md` states the rules the kernel applies as mathematics, with proofs, and contains no code. The Lean
  files of Parts 8–10 (`S31Geom.lean` … `S31WalkRange.lean`) were written from that statement, not from the code.

## chelokot, Square Packing Archive

Source: https://github.com/chelokot/square-packing-archive at commit `e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`.
Licence: Apache License 2.0, reproduced in `lean_cover/ported/LICENSE`. The nine files in
`lean_cover/ported/SquarePackingArchive/` are copied from its `formal/` folder unchanged, except `Area.lean`, which
`lean_cover/ported.patch` changes in five lines for Mathlib v4.36.0 (a modified file, as the licence's section 4 requires
to be stated). `lean_cover/check.py` checks both facts against a checkout. `S31Classes.lean` copies the case split of its
`Records/Square34.lean` with this project's row heights. Its NOTICE file reads:

```
Square Packing Archive
Copyright 2026 Square Packing Archive contributors
```

followed by acknowledgements of Erich Friedman's survey and David Ellsworth's tracker, from which its catalogue is
derived.

## Wolfram Bentz

The 33 marks are the red set of Figure 3 of Wolfram Bentz, arXiv:1606.03746. Only the coordinates are used.

## Mathlib and Lean

Mathlib (Apache-2.0) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Lean 4.36.0 are used as built packages; nothing
of them is copied here.
