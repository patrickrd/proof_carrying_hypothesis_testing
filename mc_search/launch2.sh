#!/bin/zsh
PY=python3
cd "$(dirname "$0")"
ORDER=(cars Hubble anorexia strep Moore GISTEMP Chinchilla CardKrueger Boston_nox Mincer_educ Galton_slope0 Galton_slope1 ReinhartRogoff Hubble_creationist)
for nm in $ORDER; do echo "2 $nm"; done | xargs -P 7 -L 1 sh -c "$PY driver2.py \$0 \$1 36000 > /dev/null 2>&1"
echo ALL_DONE2
