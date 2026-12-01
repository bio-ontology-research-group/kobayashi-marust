#!/bin/bash
#SBATCH --job-name=bc-sequoia
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=4
#SBATCH --mem=16G
#SBATCH --time=02:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/build-sequoia-%j.log
# Sequoia 0.6.1-alpha, newest commit c5248ec7 (no tagged release); sbt 1.3.8 per project, JDK 8 for the build.
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
module load java/8u162 sbt/1.9.0-RC2
java -version 2>&1 | head -1
export SBT_OPTS="-Dsbt.global.base=$R/sbt/global -Dsbt.boot.directory=$R/sbt/boot -Dsbt.ivy.home=$R/sbt/ivy -Dsbt.coursier.home=$R/sbt/coursier -Xmx4g -Xss4m" COURSIER_CACHE=$R/sbt/coursier
rm -rf $R/build/sequoia; mkdir -p $R/build/sequoia
cd $R/src/sequoia-src; git rev-parse HEAD; git archive HEAD | tar -x -C $R/build/sequoia
cd $R/build/sequoia
sbt -batch -java-home "$JAVA_HOME" 'project cli' 'universal:stage' 2>&1 | tail -40 || sbt -batch projects
d=$(dirname $(dirname $(find . -path '*universal/stage/bin/*' -type f | head -1)))
echo "stage dir $d"; rm -rf $R/bin/sequoia; cp -r $d $R/bin/sequoia; ls $R/bin/sequoia/bin
mv $R/bin/sequoia/bin/$(ls $R/bin/sequoia/bin | grep -v '\.bat$' | head -1) $R/bin/sequoia/bin/sequoia 2>/dev/null || true
ls $R/bin/sequoia/bin $R/bin/sequoia/lib | head -40
echo BUILD-DONE
