#!/bin/bash
#SBATCH --job-name=km170-gate
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=2
#SBATCH --mem=48G
#SBATCH --time=12:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --array=0-15
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201/logs/gate-%A_%a.log
# every pool input: reference then candidate on the same core, release flags, 240 s
module load python/3.11.0
cd /ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201; mkdir -p out tmp-$SLURM_ARRAY_TASK_ID
C=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
export TMPDIR=/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201/tmp-$SLURM_ARRAY_TASK_ID KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 KM_FAST_IRI_GRAMMAR=1 KM_JSON_GRAPH_EDGES=1
CORE=$(python3 -c "import os; print(sorted(os.sched_getaffinity(0))[0])")
i=0
while read n; do
  i=$((i+1)); [ $((i%16)) -eq $SLURM_ARRAY_TASK_ID ] || continue
  for k in ref cand; do
    [ -s out/$n.$k.rc ] && continue
    /usr/bin/time -f '%e %M' -o out/$n.$k.time taskset -c $CORE timeout 240 ./bin-$k classify $C/$n.owl > out/$n.$k.out 2> out/$n.$k.err
    echo "$? $(tail -1 out/$n.$k.time)" > out/$n.$k.rc
    python3 canon.py out/$n.$k.out > out/$n.$k.hash; rm -f out/$n.$k.out
    rm -rf $TMPDIR/km-* 2>/dev/null
  done
done < pool.txt
echo GATE-DONE-$SLURM_ARRAY_TASK_ID
