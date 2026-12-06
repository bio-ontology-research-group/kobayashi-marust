#!/bin/bash
#SBATCH --job-name=kmb-prep
#SBATCH --cpus-per-task=2
#SBATCH --mem=72G
#SBATCH --time=06:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205/logs/prep-%A_%a.out
# usage: sbatch --array=0-N prep.sbatch SET   (SET = obo | bioportal); 8 ontologies per task
set -uo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-obo-bioportal-20261205
CP=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/harness/java/hermit/target/runner-hermit.jar
SET=$1
[ -f $R/harness/Prepare.class ] || { echo "Prepare.class missing"; exit 1; }
ls $R/raw/$SET | sort | sed -n "$((SLURM_ARRAY_TASK_ID*8+1)),$((SLURM_ARRAY_TASK_ID*8+8))p" | while read f; do
  id=${f%.owl}; d=$R/inputs/$SET/$id
  [ -f $d/meta.tsv ] && continue
  rm -rf $d; mkdir -p $d
  timeout 5400 /usr/bin/java -Xmx64g -DentityExpansionLimit=0 -cp $R/harness:$CP Prepare $R/raw/$SET/$f $d $SET-$id > $d/prepare.log 2>&1
  echo "$id rc=$?"
done
echo TASK-DONE
