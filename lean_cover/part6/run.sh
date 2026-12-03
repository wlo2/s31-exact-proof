#!/bin/zsh
# Part 6 of the trusted-engine variant (S31_LEAN_PLAN.md §10): run the replay test (three classes' part files,
# mutations), then build every batch in part6/all and the final theorem P6Final.
# Needs the main build (zsh build.sh, or python3 -I check.py): S31Assembly and S31Replay64 come from build/lib/lean.
# Usage (from lean_cover): zsh part6/run.sh [skip-test]
# Regenerate (from s31_marks): python3 -I lean_cover/part6/all.py runs/replay/cases.json runs/replay/parts lean_cover/part6/all
#   and python3 -I lean_cover/part6/mutate.py runs/replay/parts lean_cover/part6/mut
set -e
cd ${0:A:h}/..
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$PWD/part6/all/olean:$PWD/build/lib/lean
for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
mkdir -p part6/all/olean
R=$PWD/part6/all
[ "${1:-}" = skip-test ] || nice -n 5 lean part6/ReplayTest.lean
for f in $R/P6Chunk*.lean(n); do
  s=$(date +%s); out=$(nice -n 5 lean -R $R -o $R/olean/${f:t:r}.olean $f 2>&1)
  echo "$out" | grep -q "error" && { echo "$f FAILED"; echo "$out" | head -20; exit 1; }
  echo "${f:t} ok, $(( $(date +%s) - s )) s"
done
nice -n 5 lean -R $R $R/P6Final.lean
