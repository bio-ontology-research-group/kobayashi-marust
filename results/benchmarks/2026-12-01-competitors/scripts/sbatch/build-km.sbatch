#!/bin/bash
#SBATCH --job-name=bc-km-build
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=03:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/build-km-%j.log
# usage: sbatch build-km.sbatch <commit> <bin name> <version text>   (src/km-<commit>.tgz is a git archive of that commit)
# Same recipe as the 2026-12-01 pool gate (v180-merge-20261201/build.sbatch): rustc 1.95.0, --features mimalloc.
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201; c=$1; name=${2:-km-head}; text=${3:-KM goal/release-merge head $1}
export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0
rm -rf $R/build/km-$c; mkdir -p $R/build/km-$c; tar xzf $R/src/km-$c.tgz -C $R/build/km-$c
cd $R/build/km-$c/engine && CARGO_TARGET_DIR=$R/build/km-target-$c cargo build --release --features mimalloc --bin km -j 16
mkdir -p $R/bin/$name; cp $R/build/km-target-$c/release/km $R/bin/$name/km
echo "$text, release build on Ibex (cargo build --release --features mimalloc, rustc 1.95.0), not PGO" > $R/bin/$name/VERSION
sha256sum $R/bin/$name/km; echo BUILD-DONE
