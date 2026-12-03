#!/bin/zsh
# Parts 3-4 of the trusted-engine variant (S31_LEAN_PLAN.md §10): build S31Tree and S31Guard into part3/olean, run
# the tree test (three classes: shape, every leaf's line against n31b, FreeFromLeaves, mutations), then every batch
# in part3/all (classOK: root line, tree shape, guard tiles owned).
# Needs part2/olean (zsh part2/run.sh).  Usage (from lean_cover): zsh part3/run.sh [skip-test]
# Regenerate the batches (from s31_marks): python3 -I lean_cover/part3/all.py runs/replay/cases.json lean_cover/part3/all
set -e
cd ${0:A:h}/..
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$PWD/part3/olean:$PWD/part2/olean:$PWD/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
mkdir -p part3/olean
nice -n 5 lean -R $PWD -o $PWD/part3/olean/S31Tree.olean $PWD/S31Tree.lean
nice -n 5 lean -R $PWD -o $PWD/part3/olean/S31Guard.olean $PWD/S31Guard.lean
[ "${1:-}" = skip-test ] || nice -n 5 lean part3/TreeTest.lean
for f in part3/all/Chunk*.lean(n); do
  s=$(date +%s); out=$(nice -n 5 lean $f 2>&1)
  echo "$out" | grep -q "error" && { echo "$f FAILED"; echo "$out" | head -20; exit 1; }
  echo "$f ok, $(( $(date +%s) - s )) s: $(echo "$out" | tr '\n' ' ' | sed 's/  */ /g')"
done
