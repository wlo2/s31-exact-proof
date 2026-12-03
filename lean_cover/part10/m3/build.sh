#!/bin/zsh
# Part 10, M3: compiles one file of part10/m3 with the compiled library loaded (native_decide then runs compiled code).
# Usage (from anywhere): zsh part10/m3/build.sh FILE [DYLIB]     FILE: Data, Piece<k>, Class, or another .lean here
setopt nobgnice
set -e
HERE=${0:A:h}; cd $HERE/../..                # lean_cover
LEAN=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
DY=${2:?path to libS31WalkRange.dylib, built by part10/native/build_all.sh and dylib10.sh}
O=$PWD/part8/olean; LP=$O:$PWD/build/lib/lean
for d in ${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}/*/.lake/build/lib/lean; do LP=$LP:$d; done
export LEAN_PATH=$LP
mkdir -p $O/part10/m3
/usr/bin/time -l nice -n ${NICE:-5} $LEAN -R $PWD --load-dynlib=$DY -o $O/part10/m3/$1.olean -i $O/part10/m3/$1.ilean part10/m3/$1.lean
