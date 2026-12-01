#!/bin/bash
#SBATCH --job-name=km170-build
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=16
#SBATCH --mem=64G
#SBATCH --time=03:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201/logs/build-%j.log
set -euo pipefail
cd /ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201; export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0
for k in ref cand; do
  rm -rf src-$k; tar xzf $k.tgz; mv $k src-$k
  (cd src-$k/engine && CARGO_TARGET_DIR=/ibex/scratch/projects/c2014/hohndor/km/v180-merge-20261201/target-$k cargo build --release --features mimalloc --bin km -j 16)
  cp target-$k/release/km bin-$k; sha256sum bin-$k
done
echo BUILD-DONE
