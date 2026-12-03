#!/bin/zsh
# Part 10, M3: builds Piece K unless its .olean exists; logs its time. Usage: one.sh K [DYLIB]
setopt nobgnice
k=$1; HERE=${0:A:h}; D=$HERE; O=$HERE/../../part8/olean/part10/m3
[[ -e $O/Piece$k.olean ]] && { print "Piece$k already built"; exit 0; }
s=$(date +%s)
if zsh $HERE/build.sh Piece$k ${2:-} > $D/log/Piece$k.log 2>&1; then r=ok; else r=FAIL; fi
print "Piece$k $r $(( $(date +%s) - s )) s"
