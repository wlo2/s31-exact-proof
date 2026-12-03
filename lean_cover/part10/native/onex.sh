#!/bin/zsh
f=$1; b=$(echo $f | sed 's|.*/build/ir/||; s|/|.|g; s|\.c$||')
[[ -e mox/$b.o ]] || $L -c -O1 -DNDEBUG -DLEAN_EXPORTING -o mox/$b.o $f 2>/dev/null || echo "FAIL $f"
