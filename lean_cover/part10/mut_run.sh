#!/bin/zsh
# Part 10: runs the walk on each wrong tree for leaf 0 (after the other Part 10 runs). Usage: mut_run.sh BIN
setopt nobgnice
B=$1; LC=${0:A:h:h}; cd $LC; D=part10/mut
until ! pgrep -f 'bin/OpenRun' > /dev/null; do sleep 10; done
for m in axis tile drop; do
  nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root $D/1fff7dfff.$m.tree 24 4 0 1 > $D/$m.log 2>&1
done
nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 0 1 > $D/control.log 2>&1
