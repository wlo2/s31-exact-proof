#!/bin/zsh
# Build one Part 6 batch (path to P6Chunk<k>.lean); LEAN_PATH and R from run_par.sh.
f=$1; s=$(date +%s); out=$(nice -n 5 lean -R $R -o $R/olean/${f:t:r}.olean $f 2>&1)
if echo "$out" | grep -q "error" || ! echo "$out" | grep -q "depends on axioms"; then echo "${f:t} FAILED"; echo "$out" | head -20; exit 1; fi
echo "${f:t} ok, $(( $(date +%s) - s )) s; $(echo "$out" | tr -s ' \n' ' ' | grep -o "depends on axioms: \[[^]]*\]")"
