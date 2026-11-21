#!/bin/zsh
# launch.sh -- run all (mode, dataset) jobs, 8 at a time; strep first (validation), SH0ES last.
PY=python3
cd "$(dirname "$0")"
ORDER=(strep cars Hubble anorexia Moore GISTEMP Chinchilla CardKrueger Boston_nox Mincer_educ Galton_slope0 Galton_slope1 ReinhartRogoff Hubble_creationist SH0ES)
for nm in $ORDER; do for mode in 0 2; do echo "$mode $nm"; done; done | xargs -P 8 -L 1 sh -c "$PY driver2.py \$0 \$1 36000 > /dev/null 2>&1"
echo ALL_DONE
