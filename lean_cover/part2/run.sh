#!/bin/zsh
# Part 2 of the trusted-engine variant (S31_LEAN_PLAN.md §10): build S31Engine, S31Table, S31Init into part2/olean and
# check RowsValid (RowsAll.lean) and TableCovers (CoverAll.lean) on the four replay tables. Not part of build.sh,
# check.py or the receipt.  Usage (from lean_cover): zsh part2/run.sh
# Regenerate a certificate: python3 -I part2/gen2.py part2/initial-64 part2/cert-64   (about 2 min, one core)
set -e
cd ${0:A:h}/..
O=$PWD/part2/olean
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$O:$PWD/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
for f in S31Engine S31Table S31Init; do lean -R $PWD -o $O/$f.olean $PWD/$f.lean; done
lean part2/RowsAll.lean
lean part2/CoverAll.lean
