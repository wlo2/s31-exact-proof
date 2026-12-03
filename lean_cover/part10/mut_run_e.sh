#!/bin/zsh
# Part 10: the wrong trees of leaf 0 under the walk with E = 2 retries, and the true tree as the control (runs last).
# Usage: mut_run_e.sh BIN   (waits for mut_run.sh, which uses the older binary)
setopt nobgnice
B=$1; LC=${0:A:h:h}; cd $LC; D=part10/mut
until ! pgrep -f 'part10/mut_run.sh' > /dev/null; do sleep 10; done
for m in axis tile drop; do
  nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root $D/1fff7dfff.$m.tree 24 4 2 0 1 > $D/retry/$m.log 2>&1
done
nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 2 0 1 > $D/retry/control.log 2>&1
grep -hE '^(tableRowsOK|l|c|done)' $D/retry/*.log
