#!/bin/bash
# Prove one witness (row of witnesses.tsv) on Ibex. Untimed analysis, not a benchmark.
#   prove_one.sh WITNESS_ID
# Entailment witnesses (sub / unsat / inconsistent): STAR module, QuickXplain justification J
# with HermiT (fallback Openllet, JFact), then J+Q and every (J - a)+Q checked for consistency by
# HermiT, Openllet, Konclude 0.7.0 and KM; OWL 2 EL violations of J listed.
# Countermodel witnesses (nonsub / sat / consistent): O+Q checked by the same reasoners, KM model
# export; then, per erring reasoner, the smallest subset S of O on which it still makes the wrong
# claim (QuickXplain with that reasoner as oracle) and S+Q checked + exported the same way.
set -u
I=/ibex/scratch/projects/c2014/hohndor/km/wrong-answer-proofs-20261202
C=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201
WID=$1
# (\x1f is not IFS whitespace, so the empty A / B fields of some queries are kept)
IFS=$'\x1f' read -r _ SUITE ONTO Q A B SERVES < <(awk -F'\t' -v OFS='\x1f' -v w="$WID" '$1==w{$1=$1; print}' $I/diff/witnesses.tsv)
D=$I/w/$WID; rm -rf "$D"; mkdir -p "$D"; cd "$D" || exit 1
if [ "$SUITE" = ore ]; then ONT=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files/$ONTO.owl
else ONT=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/random/files/$ONTO.ofn; fi
printf 'witness\t%s\nsuite\t%s\nontology\t%s\nsource\t%s\nquery\t%s\nA\t%s\nB\t%s\nserves\t%s\n' \
  "$WID" "$SUITE" "$ONTO" "$ONT" "$Q" "$A" "$B" "$SERVES" > witness.tsv
sha256sum "$ONT" | cut -c1-64 > source.sha256
export TMPDIR=$D/tmp; mkdir -p $TMPDIR
JX="/usr/bin/java -Xmx24g -Dwp.timeout=600000 -Dwp.tmp=$TMPDIR"
TOOLS=$C/harness/java/tools/target/tools.jar
WP=$I/jars/wp.jar
KM=/ibex/scratch/projects/c2014/hohndor/km/bench-suites-20261201/bin/km-1.9.0-fix/km
KON=$C/bin/konclude-1138/Konclude
export KM_HT_DDB=1 KM_HT_NATIVE_FULL=1 KM_CACHE_CONFORMANCE=1 KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE=1 \
       KM_FAST_IRI_GRAMMAR=1 KM_THREADS=1 RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1
HF=org.semanticweb.HermiT.ReasonerFactory; OF=openllet.owlapi.OpenlletReasonerFactory; JF=uk.ac.manchester.cs.jfact.JFactFactory
erring() { case ",$SERVES," in *",$1/"*) return 0;; esac; return 1; }

# consistency checks of a list of .ofn files (each has a .owx twin) -> checks.tsv rows: file checker verdict
check_all() {  # out.tsv files...
  local out=$1; shift
  for f in "$HF" "$OF"; do
    n=$( [ $f = $HF ] && echo hermit || echo openllet )
    timeout 7200 $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof check $f "$@" 2>/dev/null | sed "s/\t/\t$n\t/" >> $out
  done
  for v in "$@"; do
    r=$(timeout 600 $KON consistency -w 1 -i "${v%.ofn}.owx" 2>&1 | grep -o -i -E 'is (consistent|inconsistent)' | head -1 | awk '{print $2}')
    printf '%s\tkonclude\t%s\n' "$v" "${r:-error}" >> $out
    r=$(timeout 600 $KM classify --lines "$v" 2>/dev/null | awk '$1=="CONSISTENT"{print ($2==1?"consistent":"inconsistent")} $1=="DROPPED" && $2>0{print "dropped"}' | sort -u | tr '\n' ' ')
    printf '%s\tkm\t%s\n' "$v" "${r:-error}" >> $out
  done
}

case "$Q" in
sub|unsat|inconsistent)
  st=none
  for f in $HF $OF $JF; do
    n=$(case $f in $HF) echo hermit;; $OF) echo openllet;; *) echo jfact;; esac)
    erring $n && continue
    st=$(timeout 14400 $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof justify $f "$ONT" "$Q" "$A" "$B" . 2>>justify.stderr | tail -1)
    echo "$n	$st" >> justify-attempts.tsv
    case "$st" in ok*) break;; esac
  done
  if [[ "$st" == ok* ]]; then
    $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof variants J.ofn "$Q" "$A" "$B" var 2>/dev/null
    check_all checks.tsv var/v*.ofn
    $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof elprofile J.ofn > el-violations.tsv 2>/dev/null
  fi
  ;;
nonsub|sat|consistent)
  $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof extend "$ONT" "$Q" "$A" "$B" ext.ofn ext.owx 2>/dev/null
  check_all checks.tsv ext.ofn
  timeout 1800 $KM classify --lines --export-model ext-model.jsonl --export-model-budget 600 ext.ofn > /dev/null 2> ext-model.stderr
  for r in $(echo "$SERVES" | tr ',' '\n' | cut -d/ -f1 | sort -u); do
    R=reduce-$r; mkdir -p $R
    case $r in
      jfact) cp="$TOOLS:$WP"; f=$JF; jo="";;
      openllet) cp="$TOOLS:$WP"; f=$OF; jo="";;
      elk) cp="$WP:$C/harness/java/elk/target/runner-elk.jar"; f=org.semanticweb.elk.owlapi.ElkReasonerFactory; jo="";;
      whelk) cp="$WP:$C/harness/java/whelk/target/runner-whelk.jar"; f=org.geneontology.whelk.owlapi.WhelkOWLReasonerFactory; jo="";;
      factpp) cp="$WP:$C/harness/java/factpp/target/runner-factpp.jar"; f=uk.ac.manchester.cs.factplusplus.owlapiv3.FaCTPlusPlusReasonerFactory; jo="-Djava.library.path=$C/bin/factpp/lib";;
      *) f=cli;;
    esac
    if [ "$f" = cli ]; then
      case $r in
        konclude) cmd="$KON consistency -w 1 -i {in}"; fmt=owx; pat='(?i)is (consistent|inconsistent)\b';;
        konclude-head) cmd="$C/bin/konclude-head/Konclude consistency -w 1 -i {in}"; fmt=owx; pat='(?i)is (consistent|inconsistent)\b';;
        oxidowl) if [ "$Q" = consistent ]; then cmd="$C/bin/oxidowl/oxidowl --max-memory-mb 20480 -k {in}"
                 else cmd="$C/bin/oxidowl/oxidowl --max-memory-mb 20480 classification -i {in} -o {out}"; fi
                 fmt=ofn; pat='Consistency check: (CONSISTENT|INCONSISTENT)';;
        rustdl) cmd="$C/src/rustdl/rustdl-x86_64-unknown-linux-musl consistent --json {in}"; fmt=ofn; pat='"consistent"\s*:\s*(true|false)';;
        sequoia) cmd="$C/bin/sequoia/bin/sequoia -no-version-check -main com.sequoiareasoner.cli.Sequoia consistency {in}"; fmt=ofn; pat='Consistent: (Yes|No)';;
      esac
      timeout 14400 $JX -Dwp.timeout=300000 -cp $TOOLS:$WP org.kmbenchmark.WitnessProof reducecli "$cmd" $fmt "$pat" "$ONT" "$Q" "$A" "$B" $R > $R/status 2> $R/stderr
    else
      timeout 14400 /usr/bin/java -Xmx24g -Dwp.timeout=600000 $jo -cp "$cp" org.kmbenchmark.WitnessProof reduce $f "$ONT" "$Q" "$A" "$B" $R > $R/status 2> $R/stderr
    fi
    if [ -s $R/S.tsv ]; then
      $JX -cp $TOOLS:$WP org.kmbenchmark.WitnessProof extend $R/S.ofn "$Q" "$A" "$B" $R/ext.ofn $R/ext.owx 2>/dev/null
      check_all $R/checks.tsv $R/ext.ofn
      timeout 1800 $KM classify --lines --export-model $R/ext-model.jsonl --export-model-budget 600 $R/ext.ofn > /dev/null 2> $R/ext-model.stderr
    fi
  done
  ;;
esac
rm -rf $TMPDIR var/*.owx
gzip -f ext.ofn ext.owx 2>/dev/null
echo "PROVE-DONE $WID"
