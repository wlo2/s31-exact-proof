#!/bin/zsh
# Objects with exported symbols (as Lake builds precompiled modules), then one shared library for `lean --load-dynlib`.
# Mathlib closure: the C files in allc.txt (Mathlib cache ir/), -O1. Project modules: c/*.c, -O3. Usage: export10.sh [JOBS]
setopt nobgnice
N=${0:A:h}; cd $N; J=${1:-4}; s=$(date +%s)
L=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanc; export L
mkdir -p mox ox
cat > onex.sh <<'X'
#!/bin/zsh
f=$1; b=$(echo $f | sed 's|.*/build/ir/||; s|/|.|g; s|\.c$||')
[[ -e mox/$b.o ]] || $L -c -O1 -DNDEBUG -DLEAN_EXPORTING -o mox/$b.o $f 2>/dev/null || echo "FAIL $f"
X
tr ' ' '\n' < allc.txt | grep . | xargs -P $J -n 1 zsh onex.sh
echo "mathlib closure: $(ls mox | wc -l) objects, $(( $(date +%s) - s )) s"
for f in c/*.c; do b=$(basename $f .c); $L -c -O3 -DNDEBUG -DLEAN_EXPORTING -o ox/$b.o $f || echo "FAIL $f"; done
$L -shared -o bin/libS31WalkRange.dylib ox/*.o mox/*.o 2>&1 | grep -v warning | head -20
ls -la bin/libS31WalkRange.dylib; nm -gU bin/libS31WalkRange.dylib | grep -cE "initialize_"
echo "done, $(( $(date +%s) - s )) s"
