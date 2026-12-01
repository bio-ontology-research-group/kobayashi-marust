#!/bin/bash
#SBATCH --job-name=bc-build
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=8
#SBATCH --mem=32G
#SBATCH --time=03:00:00
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --array=0-3
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/build-%A_%a.log
# 0 Konclude v0.7.0-1138 (latest release tag), 1 Konclude master 681d2ca1 (unreleased),
# 2 OxidOWL v2.1.2 (0a63bf3e), 3 FaCT++ JNI library (tweag mirror d7f37735)
set -euo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
mkdir -p $R/bin $R/build
case $SLURM_ARRAY_TASK_ID in
0|1)
  if [ $SLURM_ARRAY_TASK_ID = 0 ]; then rev=v0.7.0-1138; name=konclude-1138; else rev=681d2ca11ac00c5f3097610a191ac0904ec55592; name=konclude-head; fi
  export PATH=/usr/bin:/bin LC_ALL=C LANG=C TZ=UTC
  source /etc/profile.d/modules.sh; module purge; module use /sw/rl9c/modulefiles/compilers; module load qt/5.15.5/gnu-12.2.0
  unset LD_RUN_PATH
  rm -rf $R/build/$name; mkdir -p $R/build/$name/src
  (cd $R/src/konclude-git && git rev-parse $rev^{commit} && git archive $rev | tar -x -C $R/build/$name/src)
  cd $R/build/$name/src
  qmake -o Makefile KoncludeWithoutRedland.pro "CONFIG+=no_qt_rpath"
  make -j8 > ../build.log 2>&1 || { tail -30 ../build.log; exit 1; }
  mkdir -p $R/bin/$name; cp Release/Konclude $R/bin/$name/Konclude
  mkdir -p $R/bin/$name/runtime-lib
  ldd $R/bin/$name/Konclude | awk '$2=="=>" && substr($3,1,1)=="/"{print $3}' | grep '^/sw/' | while read p; do cp -L $p $R/bin/$name/runtime-lib/; done
  sha256sum $R/bin/$name/Konclude
  LD_LIBRARY_PATH=$R/bin/$name/runtime-lib $R/bin/$name/Konclude 2>&1 | head -5 || true
  ;;
2)
  module load cmake/3.28.4/gnu-11.3.1
  export PATH=$HOME/.cargo/bin:$PATH RUSTUP_TOOLCHAIN=1.95.0 CARGO_HOME=$R/cargo-home
  export LIBCLANG_PATH=/ibex/scratch/projects/c2014/hohndor/km/oxidowl-bench-20261125/libclang-py/clang/native BINDGEN_EXTRA_CLANG_ARGS=-I/usr/lib/gcc/x86_64-redhat-linux/11/include  # libclang from the PyPI libclang wheel, as the 2026-11-25 OxidOWL build
  export CC=/usr/bin/gcc CXX=/usr/bin/g++
  cd $R/src/oxidowl-src; git rev-parse HEAD
  CARGO_TARGET_DIR=$R/build/oxidowl-target cargo build --release --offline --bin oxidowl -j 8
  mkdir -p $R/bin/oxidowl; cp $R/build/oxidowl-target/release/oxidowl $R/bin/oxidowl/oxidowl
  sha256sum $R/bin/oxidowl/oxidowl; $R/bin/oxidowl/oxidowl --version; $R/bin/oxidowl/oxidowl --help | head -40
  ;;
3)
  rm -rf $R/build/factpp; mkdir -p $R/build/factpp
  (cd $R/src/factpp-src && git rev-parse HEAD && git archive HEAD | tar -x -C $R/build/factpp)
  cd $R/build/factpp
  export JAVA_HOME=$(dirname $(dirname $(readlink -f $(which javac))))
  make OS=LINUX fpp_jni -j8 > build.log 2>&1 || { tail -40 build.log; exit 1; }
  find . -name 'libFaCTPlusPlusJNI*' -exec ls -la {} \;
  mkdir -p $R/bin/factpp/lib; cp $(find . -name 'libFaCTPlusPlusJNI.so' | head -1) $R/bin/factpp/lib/
  sha256sum $R/bin/factpp/lib/libFaCTPlusPlusJNI.so; ldd $R/bin/factpp/lib/libFaCTPlusPlusJNI.so
  ;;
esac
echo BUILD-DONE
