# Building the Lean files

## What is needed

* Lean 4.36.0 (`lean-toolchain`), for example through elan.
* A Lake project with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, built (`lake build` or `lake exe cache get`).
  Set `LEAN_PKGS` to its `.lake/packages` folder. The scripts put every `*/.lake/build/lib/lean` under it on
  `LEAN_PATH`, and `check.py` reads Mathlib's commit from the project's `lake-manifest.json`, two levels up.
* For `check.py` only: a C++ compiler called as `g++` (it rebuilds the 64-bin table as the replay builds it), and the
  upstream sources in `../third_party/` (`../third_party/README.md`): Mira Cult's replay files in `../third_party/mira`
  and chelokot's archive in `../third_party/chelokot_spa`. `check.py` compares every file of `ported/` with chelokot's.

```sh
export LEAN_PKGS=/path/to/a/mathlib/project/.lake/packages
zsh lean_cover/build.sh                 # about 1 minute once Mathlib is built
python3 -I lean_cover/check.py          # 70 s; rewrites lean_cover/receipt.json
```

`docs/REPLAY.md` lists the commands of every part (`part2/` to `part10/`).

## How these files differ from the ones that were run

The Lean sources, the tables (`part2/initial-64`, `part2/cert-64`), the part files of the tests, the trees and the receipt
are copied byte for byte. Files that named local absolute paths were changed as follows, and in no other way:

* The Mathlib packages' path is replaced by `$LEAN_PKGS` (a required environment variable) in `build.sh`,
  `part2/run.sh`, `part3/mk.sh`, `part3/run.sh`, `part4/run.sh`, `part6/run.sh`, `part6/run_par.sh`, `part8/run.sh`,
  `part10/m3/build.sh`, `part10/native/dylib10.sh`, `part10/native/build_all.sh`, `part10/native/relink10e.sh` and
  `part10/native/closure.py`; `check.py` reads the manifest through `LEAN_PKGS`.
* `part10/native/*.sh` and `closure.py` find `lean_cover` relative to themselves. `part10/m3/build.sh` takes the path of
  the compiled library as its second argument instead of a default in a scratch folder.
* `build.sh` (a comment) and `NOTICE.md` name "a local Lake project" in place of the name of the local project that
  held Mathlib.
* In the logs and lists (`build.log`, `part10/native/allc.txt`, `part10/nine_1fff7dfff/sha.txt`,
  `part6/all/run_par.log`), the Mathlib path is written `$LEAN_PKGS`, the project's own folder is dropped from paths,
  and a scratch folder is written `$SCRATCH/`.

`receipt.json` is the receipt as written on the machine that ran the work. It hashes `build.sh`, `check.py` and
`NOTICE.md` before these changes, so a fresh run of `check.py` gives the same receipt except for those three hashes and
for `n31b_sha256` (`docs/REPLAY.md`, section 2).

Comments in the sources name the working notes of the project: `S31_ENGINE_SPEC.md` is published as
`docs/ENGINE_SPEC.md`; `S31_LEAN_PLAN.md` (the plan of Parts 1–12) and `S31_EXACT_ROUTE.md` (the lab notes) are not
published. The sources were left unchanged so that their hashes match the receipts; `docs/OPEN_WORK.md` names the Parts
that are still open.

## Generated files that are not shipped

`build/`, every `olean/` folder, `part3/all`, `part3/trees`, `part3/mut`, the 78 batches and trees of `part6/all`
(about 3.3 GB once built; `part6/all.py` writes them from `data/`), and the compiled library of `part10/native`.
