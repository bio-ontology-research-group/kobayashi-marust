#!/bin/bash
module load python/3.11.0
R=/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201; cd $R; mkdir -p diag tmp-diag
C=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files
for v in $(env | grep -o '^KM_[A-Z0-9_]*'); do unset $v; done
export TMPDIR=$R/tmp-diag KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 KM_FAST_IRI_GRAMMAR=1 KM_JSON_GRAPH_EDGES=1
for n in $(cat diag.txt); do
  for k in ref cand; do
    [ -s diag/$n.$k.json ] && continue
    timeout 600 ./bin-$k classify $C/$n.owl > diag/$n.$k.json 2> diag/$n.$k.err; echo $? > diag/$n.$k.rc
  done
done
python3 diag.py > diag-report.txt
echo DIAG-DONE
