#!/bin/zsh
# Build the Lean proofs without lake and without downloads: the strict cover premise (S31Cover.lean), the
# reduction of s(31) = 6 to the 273 per-class statements (S31Classes.lean), and the trusted-engine chain from the
# replay's verdict rows to those statements (S31Engine, S31Table, S31Init, S31Tree, S31Guard, S31Assembly, and
# S31Replay64 on the replay's 64-bin table, part2/initial-64 with its certificate part2/cert-64).
#   chelokot's files (Apache-2.0, commit pinned in NOTICE.md) are copied to ported/ (Records/SquareNumbers.lean
#   gives the 6 x 6 grid); only Area.lean differs from
#   third_party/chelokot_spa, by ported.patch (Mathlib v4.36.0 fixes);
#   Mathlib and its dependencies are the prebuilt v4.36.0 packages of a local Lake project ($LEAN_PKGS), used read-only;
#   every output goes to lean_cover/build.
# Usage (from anywhere): zsh lean_cover/build.sh
set -euo pipefail
HERE=${0:A:h}
SRC=$HERE/ported                           # chelokot's files, Area.lean patched for Mathlib v4.36.0 (ported.patch)
PKG=${LEAN_PKGS:?set LEAN_PKGS to the .lake/packages folder of a built Mathlib project, see lean_cover/BUILD.md}
OUT=$HERE/build/lib/lean
mkdir -p $OUT/SquarePackingArchive/Records
LP=$OUT
for d in $PKG/*/.lake/build/lib/lean; do LP=$LP:$d; done
export LEAN_PATH=$LP
cd $HERE                                   # lean-toolchain here pins v4.36.0
MODS=(Geometry Area Unavoidable BoundaryUnavoidable Triangle Friedman FriedmanStrip StaggeredLattice
      Records/SquareNumbers)
for m in $MODS; do
  f=$SRC/SquarePackingArchive/$m.lean; o=$OUT/SquarePackingArchive/$m
  if [[ ! -e $o.olean || $f -nt $o.olean ]]; then
    echo "lean $m"; lean -R $SRC -o $o.olean -i $o.ilean $f
  fi
done
echo "lean S31Cover"
lean -R $HERE -o $OUT/S31Cover.olean -i $OUT/S31Cover.ilean $HERE/S31Cover.lean
echo "lean S31Classes"
lean -R $HERE -o $OUT/S31Classes.olean -i $OUT/S31Classes.ilean $HERE/S31Classes.lean
for m in S31Engine S31Table S31Init S31Tree S31Guard S31Assembly S31Replay64; do
  echo "lean $m"
  lean -R $HERE -o $OUT/$m.olean -i $OUT/$m.ilean $HERE/$m.lean
done
