#!/bin/zsh
setopt nobgnice
B=$1; LC=${0:A:h:h:h}; cd $LC; D=part10/open_1fff7dfff
nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 6 1069 200 283 > $D/o1.log 2>&1 &
nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 6 276 308 309 > $D/o2.log 2>&1 &
nice -n 5 $B part2/initial-64 part3/trees/1fff7dfff.root part3/trees/1fff7dfff.tree 24 4 6 912 913 1168 > $D/o3.log 2>&1 &
wait; echo all done >> $D/o1.log
