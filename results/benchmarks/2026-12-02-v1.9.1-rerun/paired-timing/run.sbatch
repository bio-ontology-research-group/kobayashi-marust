#!/bin/bash
#SBATCH --job-name=slow191
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --cpus-per-task=1
#SBATCH --mem=20G
#SBATCH --time=02:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/slow191/%j.log
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
for o in 7499 3215 12451 7557 12567 205; do f=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files/ore_ont_$o.owl
 for rep in 1 2; do for v in 1.9.0-fix 1.9.1; do
  s=$(date +%s.%N); KM_TIMING=1 timeout 300 $R/bin/km-$v/km classify $f > /dev/null 2> $R/slow191/$o-$v-$rep.err; e=$(date +%s.%N)
  echo "$o $v $rep $(echo "$e - $s" | bc) $(grep -o 'route=[a-z_-]*' $R/slow191/$o-$v-$rep.err | sort -u | tr '\n' ' ')"
 done; done; done
