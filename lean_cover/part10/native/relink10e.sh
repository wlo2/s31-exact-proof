#!/bin/zsh
# Build the Part 10 harness natively: C and objects for S31Tree, S31Guard, S31Walk, then WalkRun. Usage: relink10.sh [Module ...]
N=${0:A:h}; cd $N
L=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanc
LEAN=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
LC=${0:A:h:h:h}
O=$LC/part8/olean; PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$O:$LC/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
FILES=($@); (( $#FILES )) || FILES=(S31Tree S31Guard S31Walk)
for f in $FILES; do
  echo "== $f $(date +%T)"
  $LEAN -R $LC -c c/$f.c $LC/$f.lean > /dev/null 2> c/$f.log || { echo "FAIL C $f"; tail -5 c/$f.log; exit 1; }
  $L -c -O3 -DNDEBUG -o o/$f.o c/$f.c || { echo "FAIL O $f"; exit 1; }
done
echo "== WalkRun $(date +%T)"
$LEAN -R $LC -c mains/WalkRunE.c $LC/part10/WalkRun.lean > mains/WalkRun.log 2>&1 || { echo "FAIL C WalkRun"; head -20 mains/WalkRun.log; exit 1; }
$L -c -O3 -DNDEBUG -o mains/WalkRunE.o mains/WalkRunE.c || exit 1
$L -o bin/WalkRunE o/*.o mains/WalkRunE.o mo/*.o 2>&1 | grep -v warning | head -20
ls -la bin/WalkRunE | awk '{print $5, $9}'; echo "link done $(date +%T)"
