#!/bin/zsh
# Part 10: the nine leaves of 1fff7dfff left open by the walk without retries, with E = 2 retries at the leaf.
# Usage: run.sh BIN TAG LEAF_A:LEAF_B ...
setopt nobgnice
B=$1; TAG=$2; shift 2; LC=${0:A:h:h:h}; cd $LC; D=part10/nine_1fff7dfff
for r in $@; do
  nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 2 ${r%:*} ${r#*:} >> $D/$TAG.log 2>> $D/$TAG.err
done
