#!/bin/zsh
# C and object of S31WalkRange, then one shared library of the project's modules and their Mathlib closure, for
# `lean --load-dynlib` (native_decide then calls compiled code). Usage: dylib10.sh
N=${0:A:h}; cd $N
TC=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin; L=$TC/leanc; LEAN=$TC/lean
LC=${0:A:h:h:h}
O=$LC/part8/olean; PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
LP=$O:$LC/build/lib/lean; for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done; export LEAN_PATH=$LP
for f in S31WalkRange; do
  $LEAN -R $LC -c c/$f.c $LC/$f.lean > /dev/null 2> c/$f.log || { echo "FAIL C $f"; exit 1; }
  $L -c -O3 -DNDEBUG -o o/$f.o c/$f.c || { echo "FAIL O $f"; exit 1; }
done
$L -shared -o bin/libS31WalkRange.dylib o/*.o mo/*.o 2>&1 | grep -v warning | head -20
ls -la bin/libS31WalkRange.dylib
nm -gU bin/libS31WalkRange.dylib | grep -E "initialize_(S31WalkRange|S31Walk|S31Classes|mathlib_Mathlib_Tactic)$" | head
