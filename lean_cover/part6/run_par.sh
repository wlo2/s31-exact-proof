#!/bin/zsh
# Part 6 on all batches in parallel (P processes, default 4; part6/one.sh each), then P6Final.  Same checks as
# run.sh, without the replay test.  Usage (from lean_cover): zsh part6/run_par.sh [P]
set -e
cd ${0:A:h}/..
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$PWD/part6/all/olean:$PWD/build/lib/lean
for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
export R=$PWD/part6/all; mkdir -p $R/olean
ls $R/P6Chunk*.lean | sort -V | xargs -P ${1:-4} -n 1 zsh $PWD/part6/one.sh
s=$(date +%s); nice -n 5 lean -R $R $R/P6Final.lean; echo "P6Final ok, $(( $(date +%s) - s )) s"
