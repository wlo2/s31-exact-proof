#!/bin/zsh
# Compile one lean_cover module into part3/olean (Part 2's oleans from part2/olean).  Usage (from lean_cover): zsh part3/mk.sh S31Tree
set -e
cd ${0:A:h}/..
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$PWD/part3/olean:$PWD/part2/olean:$PWD/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
nice -n 5 lean -R $PWD -o $PWD/part3/olean/$1.olean $PWD/$1.lean
