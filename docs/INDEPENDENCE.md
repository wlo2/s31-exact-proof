# Independence record of the programs

For each program that decides something in this repository: who wrote it, what its author read, what it shares with
the others, and whether it was written clean-room. The labels are those of the tracker: `same-implementation`,
`shared-components`, `independent-implementation`.

## Who wrote what

Every program, proof and document of this repository that is not upstream was written by Claude models (Anthropic)
working as agents in Claude Code under the owner's direction (`docs/AI_ASSISTANCE.md`), in one long session and its
subagents. No program here was written by a separate agent with separate instructions, so the diversity of authorship
is low, and a misreading of the problem that is natural for this model family could be shared by all programs below.
No human and no outside party has reviewed any of them.

## Programs of record and what they share

| program | decides | written by | read when writing | label |
|---|---|---|---|---|
| Mira Cult's kernel (`report`, `verify0`, `verify1` and the table builder, built from the pinned sources) | closed verdicts of the 4 from-scratch classes; the 64- and 128-bin tables | upstream (Mira-Cult/math, the n = 18 proof) | | the engine; its rules unchanged |
| `inc_plain` (the kernel with the incremental driver `INC_MAIN` of `tools/n31b.py` in place of its main function) | closed verdicts of 269 classes; printed boxes at guard leaves | this repository, on the upstream kernel | the kernel | `same-implementation` with the kernel for every rule; the driver is ours |
| `tools/n31b.py` (the search) | nothing; produces every tree in `data/cases.json.xz` | this repository, derived from de Winter's `n20.py` | `n20.py`, the kernel | the generator of the trees |
| `verify_band`, `verify_pigeon` (in `tools/n31b.py`) | the guard leaves | this repository, written apart from the search's own guard tests | the chord lemma (`docs/METHOD.md`) | exact integers; one implementation each in Python |
| `bandOK` with `band_sound` (`lean_cover/S31Guard.lean`) | the guard leaves in Lean (premise of `RowClaim`) | this repository | `verify_band` | `independent-implementation` of `verify_band`'s code by an author who had read it; agrees on 1,000 box sets (`lean_cover/part4/`); soundness proved in Lean |
| `tools/cover6.py` and `test_cover6.py` | the cover premise | this repository | Bentz's figure | exact rationals |
| `S31Cover.strict_cover_premise` (Lean) | the cover premise | this repository, on chelokot's staggered-lattice theorem (upstream, Apache-2.0) | `cover6.py`, chelokot's `Records/Square34.lean` | a second proof of the same fact by another method (row gaps and margins, not `cover6.py`'s sweeps), checked by the Lean kernel |
| `S31Classes.lean`, `S31Tree.lean`, `S31Assembly.lean`, `lean_cover/part6/` | the reduction to classes, the mirror, the trees, the match of rows and leaves | this repository | `n31b.py` (the formats of the trees and the rows) | the Lean side reads the same tree and row files as the replay, through its own parser |
| `S31Rules.lean`, `S31Check.lean`, `S31Walk.lean`, `S31WalkRange.lean` (Parts 8–10) | the engine's rules in Lean; the leaf checker; the walk of one class | this repository, from `docs/ENGINE_SPEC.md` | the kernel's sources and the specification | `independent-implementation` of the kernel's code, not clean-room: its author had read the kernel; soundness proved in Lean |
| `data/recount.py` | the class census, tree sizes, verdict counts, verdict hash | this repository | the formats of `data/` | reads only `data/`; imports no project script |

## What the programs share

* The trees. The search produced every tree, and the replay, the Lean assembly and the recount all read the same file
  (`data/cases.json.xz`, held to its SHA-256). A tree that the search did not produce cannot be checked.
* The engine's verdicts. The replay produced every row, and the Lean assembly reads them unchanged; Lean checks their
  form and their match with the trees, not their truth, except for the one class walked in Lean.
* The 64-bin table: built by the kernel's table builder from the marks, checked in Lean (`cover64`, `rows64`).
* The reduction from packings to vacancy classes and the cover premise are common to every claim.
* `docs/ENGINE_SPEC.md` was written from the kernel's code; the Lean rules were written from that specification.

## Not done

* No clean-room implementation of the engine's rules written by someone who has not read the kernel.
* No second implementation of `verify_pigeon`.
* No human and no outside review of any program, proof or document.
