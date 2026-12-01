#!/bin/bash
#SBATCH --job-name=bc-java
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=2
#SBATCH --mem=8G
#SBATCH --time=01:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/build-java-%j.log
set -uo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
module load maven/3.9.1; javac -version; mvn -v | head -1
cd $R/harness/java
for r in hermit jfact openllet elk whelk factpp; do
  (cd $r && rm -rf target && mvn -B -q -Dmaven.repo.local=$R/m2 package > build.log 2>&1; echo "$r rc=$?"; tail -5 build.log; ls -la target/runner-$r.jar)
  (cd $r && mvn -B -q -Dmaven.repo.local=$R/m2 dependency:tree -DoutputFile=deptree.txt > /dev/null 2>&1; grep -E 'owlapi|hermit|jfact|openllet|elk|whelk' deptree.txt | head -8)
done
echo BUILD-DONE
