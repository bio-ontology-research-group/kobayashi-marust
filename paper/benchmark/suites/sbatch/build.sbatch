#!/bin/bash
#SBATCH --job-name=bs-build
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --constraint=cpu_intel_gold_6248
#SBATCH --cpus-per-task=4
#SBATCH --mem=16G
#SBATCH --time=02:00:00
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/logs/build-%j.log
# Builds everything the three suites and the Protégé variant need, under $R/java:
#   km-owlapi-head, km-owlapi-1.7.0 : KM Protégé-6 plugin jar (mvn -Pprotege6 package, OWL API 5.5.1,
#                                     OWL Explanation 5.0.1) + its compile/provided dependencies in lib/
#   expl5/, expl2/                  : OWL Explanation 5.0.1 (OWL API 5) and 2.0.1 (OWL API 4, FaCT++) jars
#   tools5/, tools4/                : org.kmbenchmark tools compiled against OWL API 5.5.1 / 4.5.29
#   openllet-inc/                   : Openllet 2.6.5 + openllet-modularity (incremental classifier) fat jar
# KM binaries are not built here: bin/km-head and bin/km-1.7.0 of the competitor run are reused.
set -uo pipefail
R=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201
C=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
M2=$R/m2          # own Maven repository (downloads from Maven Central)
module load maven/3.9.1
javac -version; mvn -v | head -1
mkdir -p $R/java && cd $R/java
for v in head 1.7.0; do
  rm -rf src-$v && mkdir src-$v && tar xzf $R/src/protege-$v.tgz -C src-$v
  (cd src-$v/protege && mvn -B -q -Pprotege6 -DskipTests -Dmaven.repo.local=$M2 package \
      dependency:copy-dependencies -DincludeScope=compile -DoutputDirectory=$R/java/km-owlapi-$v/lib > $R/java/km-owlapi-$v.build.log 2>&1)
  echo "km-owlapi-$v rc=$?"; tail -3 $R/java/km-owlapi-$v.build.log
  cp src-$v/protege/target/protege6/kobayashi-marust-protege6-*.jar km-owlapi-$v/ && ls km-owlapi-$v
  sha256sum km-owlapi-$v/*.jar
done
L=$R/java/km-owlapi-head/lib
mkdir -p expl5 expl2
cp $L/owlexplanation-*.jar $L/telemetry-*.jar $L/hppcrt-*.jar expl5/ ; ls expl5
for a in net.sourceforge.owlapi:owlexplanation:2.0.1 net.sourceforge.owlapi:telemetry:2.0.0; do
  mvn -B -q -Dmaven.repo.local=$M2 dependency:get -Dartifact=$a -Dtransitive=false
done
cp $M2/net/sourceforge/owlapi/owlexplanation/2.0.1/owlexplanation-2.0.1.jar $M2/net/sourceforge/owlapi/telemetry/2.0.0/telemetry-2.0.0.jar expl2/; ls expl2
S=$R/src/suites
SRC="$S/java/org/kmbenchmark/*.java $S/runners/FullIriClassifier.java $S/runners/IncrementalClassifier.java $S/runners/ConvertSyntax.java $S/runners/SourceSignature.java $S/runners/ConsistencyCheck.java"
rm -rf tools5 tools4 && mkdir tools5 tools4
javac --release 11 -nowarn -cp "$L/*" -d tools5 $SRC && echo tools5 ok
javac --release 11 -nowarn -cp "$C/harness/java/factpp/target/runner-factpp.jar:expl2/*" -d tools4 $S/java/org/kmbenchmark/ExplainAll.java $S/runners/FullIriClassifier.java $S/runners/IncrementalClassifier.java $S/runners/ConsistencyCheck.java && echo tools4 ok
# Openllet incremental (modularity) runner
mkdir -p openllet-inc && cd openllet-inc
bash $C/harness/java/mkpom.sh openllet-inc 5.5.1 com.github.galigator.openllet:openllet-modularity:2.6.5 com.github.galigator.openllet:openllet-owlapi:2.6.5 \
  | sed 's#<sourceDirectory>../src/main/java</sourceDirectory>#<sourceDirectory>src</sourceDirectory>#' > pom.xml
mkdir -p src && mvn -B -q -Dmaven.repo.local=$M2 package > build.log 2>&1; echo "openllet-inc rc=$?"; tail -3 build.log
unzip -l target/runner-openllet-inc.jar | grep -i -E 'Incremen[a-z]*(Reasoner)?Factory|modularity/IncrementalClassifier' | head
sha256sum target/runner-openllet-inc.jar
cd $R/java
sha256sum tools5/org/kmbenchmark/*.class tools4/org/kmbenchmark/*.class > tools.sha256
echo BUILD-DONE
