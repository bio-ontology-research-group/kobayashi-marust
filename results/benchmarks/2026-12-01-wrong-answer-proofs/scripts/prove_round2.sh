#!/bin/bash
# Second round for witnesses the first round could not settle (prove_one.sh).
#   prove_round2.sh WITNESS_ID ORACLE      ORACLE: konclude | km | hermit | keep
# konclude / km: recompute the justification J with that reasoner as the consistency oracle
# (QuickXplain, same module); keep: reuse the first-round J. Then check J+Q and every
# (J - a)+Q, or for countermodel witnesses O+Q, with seven reasoners: HermiT, Openllet, JFact,
# FaCT++, Konclude 0.7.0, Konclude master and KM. Output in w2/<id>/.
set -u
I=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202
C=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
WID=$1; ORACLE=$2
IFS=$'\x1f' read -r _ SUITE ONTO Q A B SERVES < <(awk -F'\t' -v OFS='\x1f' -v w="$WID" '$1==w{$1=$1; print}' $I/diff/witnesses.tsv)
D=$I/w2/$WID; rm -rf "$D"; mkdir -p "$D"; cd "$D" || exit 1
if [ "$SUITE" = ore ]; then ONT=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files/$ONTO.owl
else ONT=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/random/files/$ONTO.ofn; fi
ONT=${ONT_OVERRIDE:-$ONT}   # e.g. the input without its DL-safe rules
printf 'witness\t%s\nsuite\t%s\nontology\t%s\nsource\t%s\nquery\t%s\nA\t%s\nB\t%s\nserves\t%s\nround2_oracle\t%s\n' \
  "$WID" "$SUITE" "$ONTO" "$ONT" "$Q" "$A" "$B" "$SERVES" "$ORACLE" > witness.tsv
export TMPDIR=$D/tmp; mkdir -p $TMPDIR
TOOLS=$C/harness/java/tools/target/tools.jar; WP=$I/jars/wp.jar
JX="/usr/bin/java -Xmx24g -Dwp.timeout=600000 -Dwp.tmp=$TMPDIR"
KM=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/bin/km-1.9.0-fix/km
KON=$C/bin/konclude-1138/Konclude; KONH=$C/bin/konclude-head/Konclude
export KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 KM_FAST_IRI_GRAMMAR=1 KM_THREADS=1
case "$Q" in sub|unsat|inconsistent)
  case $ORACLE in
    konclude) timeout 14400 $JX -Dwp.timeout=900000 -cp $TOOLS:$WP org.kmbenchmark.WitnessProof reducecli "$KON consistency -w 1 -i {in}" owx '(?i)is (consistent|inconsistent)\b' "$ONT" "$Q" "$A" "$B" . > status 2> stderr
              [ -f S.ofn ] && mv S.ofn J.ofn && mv S.tsv J.tsv && mv stats-reduce.tsv stats-justify.tsv
              echo "konclude	$(cat status)" > justify-attempts.tsv;;
    km) timeout 14400 $JX -Dwp.timeout=900000 -cp $TOOLS:$WP org.kmbenchmark.WitnessProof reducecli "$KM classify --lines {in}" ofn 'CONSISTENT (1|0)' "$ONT" "$Q" "$A" "$B" . > status 2> stderr
              [ -f S.ofn ] && mv S.ofn J.ofn && mv S.tsv J.tsv && mv stats-reduce.tsv stats-justify.tsv
              echo "km	$(cat status)" > justify-attempts.tsv;;
    hermit) st=$(timeout 14400 $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof justify org.semanticweb.HermiT.ReasonerFactory "$ONT" "$Q" "$A" "$B" . 2> stderr | tail -1)
            echo "hermit	$st" > justify-attempts.tsv;;
    keep) cp $I/w/$WID/J.ofn $I/w/$WID/J.tsv $I/w/$WID/stats-justify.tsv $I/w/$WID/justify-attempts.tsv . ;;
  esac
  [ -f J.ofn ] && $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof variants J.ofn "$Q" "$A" "$B" var 2>/dev/null
  files=(var/v*.ofn)
  [ -f J.ofn ] && $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof elprofile J.ofn > el-violations.tsv 2>/dev/null ;;
*) $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof extend "$ONT" "$Q" "$A" "$B" ext.ofn ext.owx 2>/dev/null; files=(ext.ofn) ;;
esac
[ -e "${files[0]}" ] || { echo "PROVE2-DONE $WID (no files)"; exit; }
for f in org.semanticweb.HermiT.ReasonerFactory:hermit openllet.owlapi.OpenlletReasonerFactory:openllet uk.ac.manchester.cs.jfact.JFactFactory:jfact; do
  timeout 7200 $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof check ${f%%:*} "${files[@]}" 2>/dev/null | sed "s/\t/\t${f##*:}\t/" >> checks.tsv
done
timeout 7200 /usr/bin/java -Xmx24g -Dwp.timeout=600000 -Djava.library.path=$C/bin/factpp/lib -cp $WP:$C/harness/java/factpp/target/runner-factpp.jar \
  org.kmbenchmark.WitnessProof check uk.ac.manchester.cs.factplusplus.owlapiv3.FaCTPlusPlusReasonerFactory "${files[@]}" 2> factpp.stderr | sed "s/\t/\tfactpp\t/" >> checks.tsv
for v in "${files[@]}"; do
  for k in "$KON:konclude" "$KONH:konclude-head"; do
    r=$(timeout 900 ${k%%:*} consistency -w 1 -i "${v%.ofn}.owx" 2>&1 | grep -o -i -E 'is (consistent|inconsistent)' | head -1 | awk '{print $2}')
    printf '%s\t%s\t%s\n' "$v" "${k##*:}" "${r:-error}" >> checks.tsv
  done
  r=$(timeout 900 $KM classify --lines "$v" 2>/dev/null | awk '$1=="CONSISTENT"{print ($2==1?"consistent":"inconsistent")} $1=="DROPPED" && $2>0{print "dropped"}' | sort -u | tr '\n' ' ')
  printf '%s\tkm\t%s\n' "$v" "${r:-error}" >> checks.tsv
done
rm -rf $TMPDIR var/*.owx ext.owx; gzip -f ext.ofn 2>/dev/null
echo "PROVE2-DONE $WID"
