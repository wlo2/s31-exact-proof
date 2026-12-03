#!/bin/zsh
# Part 4 of the trusted-engine variant (S31_LEAN_PLAN.md §10): build S31Guard into part3/olean and run the guard test.
# Needs part2/olean and part3/olean (zsh part2/run.sh, zsh part3/run.sh).  Usage (from lean_cover): zsh part4/run.sh
# Regenerate the test data (from s31_marks): python3 -I lean_cover/part4/gen_test.py
#   and python3 -I lean_cover/part4/real_boxes.py runs/replay/cases.json 100 1fffffff6 1fff7dfff 1ffffffbe
set -e
cd ${0:A:h}/..
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$PWD/part4/olean:$PWD/part3/olean:$PWD/part2/olean:$PWD/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
mkdir -p part4/olean
nice -n 5 lean -R $PWD -o $PWD/part3/olean/S31Guard.olean $PWD/S31Guard.lean
nice -n 5 lean -R $PWD/part4 -o $PWD/part4/olean/GuardData.olean $PWD/part4/GuardData.lean
nice -n 5 lean part4/GuardTest.lean
nice -n 5 lean part4/RealTest.lean
