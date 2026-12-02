#!/bin/bash
#SBATCH --job-name=bs-build-1.9.0
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --cpus-per-task=16
#SBATCH --mem=48G
#SBATCH --time=03:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/%x-%j.log
# KM 1.9.0 rerun: build km (as the competitor run built km-head) and the Protégé-6 plugin jar from
# $R/src/km-$V.tgz (`git archive` of release/v1.9.0), then register both (add_release_190.py).
# usage: sbatch build-1.9.0.sbatch [VERSION]   (default 1.9.0; 1.9.0-fix for the second rerun)
set -uo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
V=${1:-1.9.0}
module load maven/3.9.1
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0
rm -rf $R/build/km-$V && mkdir -p $R/build/km-$V && tar xzf $R/src/km-$V.tgz -C $R/build/km-$V
COMMIT=$(cat $R/src/km-$V.commit)
(cd $R/build/km-$V/engine && CARGO_TARGET_DIR=$R/build/km-target-$V cargo build --release --features mimalloc --bin km -j 16) || exit 1
mkdir -p $R/bin/km-$V && cp $R/build/km-target-$V/release/km $R/bin/km-$V/km
echo "KM $V (release/v1.9.0 $COMMIT), release build on Ibex (cargo build --release --features mimalloc, rustc 1.95.0), not PGO" > $R/bin/km-$V/VERSION
sha256sum $R/bin/km-$V/km
rm -rf $R/java/km-owlapi-$V && mkdir -p $R/java/km-owlapi-$V
(cd $R/build/km-$V/protege && mvn -B -q -Pprotege6 -DskipTests -Dmaven.repo.local=$R/m2 package \
    dependency:copy-dependencies -DincludeScope=compile -DoutputDirectory=$R/java/km-owlapi-$V/lib > $R/java/km-owlapi-$V.build.log 2>&1) || { tail $R/java/km-owlapi-$V.build.log; exit 1; }
cp $R/build/km-$V/protege/target/protege6/kobayashi-marust-protege6-*.jar $R/java/km-owlapi-$V/
sha256sum $R/java/km-owlapi-$V/*.jar
/usr/bin/python3.9 $R/src/suites/add_release_190.py "$COMMIT" "$V" || exit 1
echo BUILD-DONE
