#!/bin/zsh
# Native Part 9 harness: compile the import closure's C (Mathlib cache ir/), our modules' C, and link. Single core.
N=${0:A:h}; cd $N
L=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanc
LC=${0:A:h:h:h}
O=$LC/part8/olean; PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$O:$LC/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
mkdir -p mo c o
s=$(date +%s); i=0
for f in $(cat allc.txt); do
  i=$((i+1)); b=$(echo $f | sed 's|.*/build/ir/||; s|/|.|g; s|\.c$||')
  [[ -e mo/$b.o ]] || $L -c -O1 -DNDEBUG -o mo/$b.o $f 2>/dev/null || echo "FAIL $f"
  (( i % 250 == 0 )) && echo "$i compiled, $(( $(date +%s) - s )) s"
done
echo "mathlib closure done: $i files, $(( $(date +%s) - s )) s"
cd $LC
for m in Geometry Area Unavoidable BoundaryUnavoidable Triangle Friedman FriedmanStrip StaggeredLattice Records/SquareNumbers; do
  b=SPA_$(echo $m | tr / _); lean -R $LC/ported -c $N/c/$b.c $LC/ported/SquarePackingArchive/$m.lean > /dev/null 2>&1 || echo "FAIL C $m"
done
for f in S31Cover S31Classes; do lean -R $LC -c $N/c/$f.c $LC/$f.lean > /dev/null 2>&1 || echo "FAIL C $f"; done
echo "our C done, $(( $(date +%s) - s )) s"
cd $N
for f in c/*.c; do b=$(basename $f .c); $L -c -O3 -DNDEBUG -o o/$b.o $f || echo "FAIL $f"; done
$L -o run9 o/*.o mo/*.o 2>&1 | grep -v "warning" | head -30
ls -la run9 && echo "link done, $(( $(date +%s) - s )) s"
