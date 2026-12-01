#!/bin/bash
# Pull the small per-task records (out/<reasoner>/chunks/*.jsonl) and profiles from Ibex.
cd /mnt/data1/leechuck/km-work/bench-competitors
mkdir -p data/records
for r in $(ssh -o BatchMode=yes ibex "ls /ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/out" 2>/dev/null | grep -v '^#'); do
  mkdir -p data/records/$r; rsync -a ibex:/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/out/$r/chunks data/records/$r/ 2>/dev/null
done
du -sh data/records
