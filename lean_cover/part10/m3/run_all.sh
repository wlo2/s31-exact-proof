#!/bin/zsh
# Part 10, M3: builds every Piece<k>.lean (P at a time), then Class.lean. Skips pieces already built (their .olean), so a
# stopped run resumes by running this again. Logs: part10/m3/log/Piece<k>.log. Usage: run_all.sh P [DYLIB]
setopt nobgnice
P=${1:-4}; HERE=${0:A:h}; cd $HERE/../..
D=$PWD/part10/m3; O=$PWD/part8/olean/part10/m3; mkdir -p $D/log
for k in $(ls $D/Piece*.lean | sed -E 's/.*Piece([0-9]+)\.lean/\1/' | sort -n); do print $k; done |
  xargs -P $P -n 1 -I{} zsh $HERE/one.sh {} ${2:-}
zsh $HERE/build.sh Class ${2:-} > $D/log/Class.log 2>&1 && print "Class ok" || print "Class FAIL"
tail -n 5 $D/log/Class.log
