#!/bin/bash
#SBATCH --job-name=km-bisect-build
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=16
#SBATCH --mem=48G
#SBATCH --time=03:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --array=0-7
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201/logs/build-%A_%a.log
set -euo pipefail
cd /ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201; export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0
P=(p0-ref p1-fa p2-el p3-cb p4-cbr p5-kr p6-htoff p7-head); n=${P[$SLURM_ARRAY_TASK_ID]}
rm -rf src-$n; mkdir -p src-tmp-$n; tar xzf $n.tgz -C src-tmp-$n; mv src-tmp-$n/$n src-$n; rmdir src-tmp-$n
(cd src-$n/engine && CARGO_TARGET_DIR=/ibex/scratch/projects/c2014/hohndor/km/v180-bisect-20261201/target-$n cargo build --release --features mimalloc --bin km -j 16)
cp target-$n/release/km bin-$n; sha256sum bin-$n
echo BUILD-DONE
