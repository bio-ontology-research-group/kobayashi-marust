#!/bin/bash
# Competitor benchmark of 2026-12-01: classification and consistency on the 1,708 ORE pool
# inputs (the 585 held-out inputs are a subset), KM release protocol, Ibex gold-6248 nodes.
# Each step is one command; run them in order on the Ibex login node (Slurm does the work)
# and wait for each step's jobs before the next. R is an empty Ibex scratch directory.
#
#   bash reproduce.sh <step> [args]
set -euo pipefail
R=${R:-/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201}
H=$R/harness
step=${1:-help}; shift || true
case $step in
stage)      # copy these scripts to $R/harness, the pool list to $R/inputs, fetch sources
  mkdir -p $R/{logs,src,bin,out,inputs,build} && cp -r "$(dirname "$0")"/. $H/ && cp $H/../inputs/pool.txt $R/inputs/ 2>/dev/null || true
  cd $R/src && git clone https://github.com/konclude/Konclude.git konclude-git \
    && git clone --branch v2.1.2 https://github.com/sievericcardo/oxidowl.git oxidowl-src \
    && git clone https://github.com/andrewdbate/Sequoia.git sequoia-src \
    && git clone https://github.com/tweag/factplusplus.git factpp-src \
    && mkdir -p rustdl && cd rustdl && for f in rustdl-x86_64-unknown-linux-musl SHA256SUMS; do
         curl -sSLO https://github.com/MaastrichtU-IDS/rustdl/releases/download/v0.4.44/$f; done \
    && grep x86_64-unknown-linux-musl SHA256SUMS | sha256sum -c && chmod +x rustdl-x86_64-unknown-linux-musl
  (cd $R/src/oxidowl-src && CARGO_HOME=$R/cargo-home RUSTUP_TOOLCHAIN=1.95.0 cargo fetch) ;;
manifest)   # input manifest (hashes, verified OWL/XML conversions, signatures)
  sbatch -p batch -A pi-hohndor -t 60 -c 1 --mem=4G -o $R/logs/manifest-%j.log --wrap "/usr/bin/python3.9 $H/mk_manifest.py $R" ;;
build)      # Konclude release + master, OxidOWL, FaCT++ JNI; Sequoia; Java runner jars
  sbatch $H/sbatch/build.sbatch; sbatch $H/sbatch/build-sequoia.sbatch; sbatch $H/sbatch/build-java.sbatch ;;
build-km)   # build-km <commit> <bin name> <version text>; needs $R/src/km-<commit>.tgz (git archive)
  sbatch $H/sbatch/build-km.sbatch "$@" ;;
inventory)  # artifacts, hashes and commands -> harness/inventory.json
  /usr/bin/python3.9 $H/mk_inventory.py $R ;;
smoke)      # five inputs, one reasoner, into $R/smoke
  sbatch --array=0 --job-name=bc-smoke-$1 --time=01:00:00 $H/sbatch/run.sbatch $1 \
    --only ore_ont_10004,ore_ont_10503,ore_ont_10008,ore_ont_10053,ore_ont_10032 --out smoke ;;
run)        # run <reasoner id>: 107 tasks of 16 inputs, classification and consistency
  sbatch --array=0-106%60 --job-name=bc-$1 $H/sbatch/run.sbatch $1 ;;
untimed)    # OWL 2 profiles, km features, failure categories
  sbatch $H/sbatch/profiles.sbatch; sbatch $H/sbatch/features.sbatch
  sbatch -p batch -A pi-hohndor -t 120 -c 1 --mem=8G -o $R/logs/categorize-%j.log \
    --wrap "/usr/bin/python3.9 $H/categorize.py $R $R/failure-per-run.tsv > $R/failure-categories.tsv" ;;
aggregate)  # on a machine with the records pulled (pull.sh): tables, CSV, subsets
  D=${2:-data}
  python3 aggregate.py $D/records $D/manifest.tsv $D/profiles.tsv $D/agg
  python3 aggregate.py $D/records $D/manifest.tsv $D/profiles.tsv $D/agg-heldout $D/held-out-585.txt
  python3 subsets.py $D/agg/per-input.tsv $D/features $D/profiles.tsv $D/agg/disagreements-classification.tsv $D/agg/subsets.md
  python3 make_csv.py $D/agg/per-input.tsv $D/failure-per-run.tsv $D/agg $D/held-out-585.txt $D/agg/per-input.csv ;;
differences) # how disputed answers differ (cases.tsv: ontology, reasoner, reference) and hand checks
  sbatch -p batch -A pi-hohndor -t 600 -c 1 --mem=96G -o $R/logs/bulkdiff-%j.log \
    --wrap "/usr/bin/python3.9 $H/bulk_diff.py $R $H/cases.tsv > $R/answer-differences.tsv"
  sbatch $H/sbatch/analysis.sbatch ;;
*) sed -n '2,8p' "$0"; grep -o '^[a-z-]*)' "$0" ;;
esac
