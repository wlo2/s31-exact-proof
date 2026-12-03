#!/bin/zsh
# Part 10: the walk of class 1fff7dfff on four leaf ranges, one process each. Usage: run.sh BIN
B=$1; LC=${0:A:h:h:h}; cd $LC; D=part10/run_1fff7dfff
edges=(0 338 676 1013 1350)
for i in 1 2 3 4; do
  a=${edges[$i]}; b=${edges[$((i+1))]}
  nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 $a $b > $D/w$i.log 2> $D/w$i.err &
done
wait
