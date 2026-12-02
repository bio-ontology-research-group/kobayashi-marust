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
# $R/src/km-1.9.0.tgz (`git archive` of release/v1.9.0), then register both (add_release_190.py).
set -uo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
module load maven/3.9.1
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0
rm -rf $R/build/km-1.9.0 && mkdir -p $R/build/km-1.9.0 && tar xzf $R/src/km-1.9.0.tgz -C $R/build/km-1.9.0
COMMIT=$(cat $R/src/km-1.9.0.commit)
(cd $R/build/km-1.9.0/engine && CARGO_TARGET_DIR=$R/build/km-target-1.9.0 cargo build --release --features mimalloc --bin km -j 16) || exit 1
mkdir -p $R/bin/km-1.9.0 && cp $R/build/km-target-1.9.0/release/km $R/bin/km-1.9.0/km
echo "KM 1.9.0 (release/v1.9.0 $COMMIT), release build on Ibex (cargo build --release --features mimalloc, rustc 1.95.0), not PGO" > $R/bin/km-1.9.0/VERSION
sha256sum $R/bin/km-1.9.0/km
rm -rf $R/java/km-owlapi-1.9.0 && mkdir -p $R/java/km-owlapi-1.9.0
(cd $R/build/km-1.9.0/protege && mvn -B -q -Pprotege6 -DskipTests -Dmaven.repo.local=$R/m2 package \
    dependency:copy-dependencies -DincludeScope=compile -DoutputDirectory=$R/java/km-owlapi-1.9.0/lib > $R/java/km-owlapi-1.9.0.build.log 2>&1) || { tail $R/java/km-owlapi-1.9.0.build.log; exit 1; }
cp $R/build/km-1.9.0/protege/target/protege6/kobayashi-marust-protege6-*.jar $R/java/km-owlapi-1.9.0/
sha256sum $R/java/km-owlapi-1.9.0/*.jar
/usr/bin/python3.9 $R/src/suites/add_release_190.py "$COMMIT" || exit 1
echo BUILD-DONE
