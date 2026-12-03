#!/bin/zsh
# Waits for the nine-leaf run and the wrong-tree tests, then runs the M3 pieces. Usage: wait_run.sh P
setopt nobgnice
until ! pgrep -f 'bin/WalkRunE' > /dev/null && ! pgrep -f 'mut_run_e.sh' > /dev/null && ! pgrep -f 'nine_1fff7dfff/run.sh' > /dev/null; do sleep 20; done
exec caffeinate -i zsh ${0:A:h}/run_all.sh ${1:-4}
