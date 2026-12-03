#!/bin/zsh
# Part 8 of the engine-out-of-trust stage (S31_LEAN_PLAN.md §11, S31_ENGINE_SPEC.md): the geometry, the sound moves,
# the fine stage and the verdict theorems. Builds the Part 8 files into part8/olean against the main build (build/lib/lean, from build.sh).
# Not part of build.sh, check.py or the receipt.  Usage (from lean_cover): zsh part8/run.sh [File ...]
set -e
cd ${0:A:h}/..
O=$PWD/part8/olean
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$O:$PWD/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
if (( $# )); then FILES=($@); else FILES=(S31Geom S31Sep S31Arc S31Rules S31Fine S31Check); fi
for f in $FILES; do echo "== $f"; lean -R $PWD -o $O/$f.olean -i $O/$f.ilean $PWD/$f.lean; done
