#!/bin/bash
#SBATCH --job-name=km-bisect-run
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=2
#SBATCH --mem=48G
#SBATCH --time=06:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201/logs/run-%A_%a.log
# usage: sbatch --array=0-N run.sbatch <inputs-file> <outdir> <bin names...>
module load python/3.11.0
cd /ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201; LIST=$1; OUT=$2; shift 2; BINS="$@"
n=$(sed -n "$((SLURM_ARRAY_TASK_ID+1))p" $LIST); mkdir -p $OUT tmp-$OUT-$SLURM_ARRAY_TASK_ID
C=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
export TMPDIR=/ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201/tmp-$OUT-$SLURM_ARRAY_TASK_ID KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 KM_FAST_IRI_GRAMMAR=1 KM_JSON_GRAPH_EDGES=1
CORE=$(python3 -c "import os; print(sorted(os.sched_getaffinity(0))[0])")
for rep in 1 2; do for k in $BINS; do
  /usr/bin/time -f '%e %M' -o $OUT/$n.$k.$rep.time taskset -c $CORE timeout 240 ./bin-$k classify $C/$n.owl > $OUT/$n.$k.$rep.out 2> /dev/null
  rc=$?; echo "$n $k $rep $rc $(tail -1 $OUT/$n.$k.$rep.time) $(python3 canon.py $OUT/$n.$k.$rep.out) $(stat -c %s $OUT/$n.$k.$rep.out)" >> $OUT/$n.res
  rm -f $OUT/$n.$k.$rep.out; rm -rf $TMPDIR/km-* 2>/dev/null
done; done
for k in $BINS; do KM_ROUTE_TRACE=1 taskset -c $CORE timeout 240 ./bin-$k classify $C/$n.owl > /dev/null 2> $OUT/$n.$k.trace; done
echo RUN-DONE
