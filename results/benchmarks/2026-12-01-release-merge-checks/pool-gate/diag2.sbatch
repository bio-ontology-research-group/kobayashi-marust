#!/bin/bash
module load python/3.11.0
R=/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201; cd $R; mkdir -p diag2 tmp-diag2
C=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
export TMPDIR=$R/tmp-diag2 KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 KM_FAST_IRI_GRAMMAR=1 KM_JSON_GRAPH_EDGES=1
CORE=$(python3 -c "import os; print(sorted(os.sched_getaffinity(0))[0])")
# 7203 under gate conditions, 3 repeats each
for i in 1 2 3; do for k in ref cand; do
  taskset -c $CORE timeout 240 ./bin-$k classify $C/ore_ont_7203.owl > diag2/7203.$k.$i.json 2>/dev/null; echo "7203 $k $i $(python3 canon.py diag2/7203.$k.$i.json)"
done; done
# route traces
for n in ore_ont_15753 ore_ont_15803 ore_ont_7203; do for k in ref cand; do
  KM_ROUTE_TRACE=1 timeout 600 ./bin-$k classify --lines $C/$n.owl > /dev/null 2> diag2/$n.$k.trace; echo "trace $n $k rc $?"
done; done
python3 diag2.py
echo DIAG2-DONE
