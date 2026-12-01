#!/bin/bash
#SBATCH --job-name=km-fix-build
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=16
#SBATCH --mem=48G
#SBATCH --time=03:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201/logs/build1-%j.log
set -euo pipefail
cd /ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201; export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0
n=$1
mkdir -p src-tmp-$n; tar xzf $n.tgz -C src-tmp-$n; mv src-tmp-$n/$n src-$n; rmdir src-tmp-$n
(cd src-$n/engine && CARGO_TARGET_DIR=/ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201/target-$n cargo build --release --features mimalloc --bin km -j 16)
cp target-$n/release/km bin-$n; sha256sum bin-$n
echo BUILD-DONE
