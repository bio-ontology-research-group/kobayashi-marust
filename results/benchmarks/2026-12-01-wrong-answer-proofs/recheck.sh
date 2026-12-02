#!/bin/bash
# Recheck every proof in this directory with one command:
#
#   TOOLS_JAR=/path/tools.jar KM=/path/km [KONCLUDE=/path/Konclude] [LEAN=/path/lean/.lake/build/bin] \
#     [CORPUS=dir-with-ore_ont_N.owl] [RANDOM_FILES=dir-with-random-inputs] bash recheck.sh [wNNNN ...]
#
# TOOLS_JAR: the OWL API 5.5.1 + HermiT 1.4.5 + Openllet 2.6.5 + JFact jar built by
#   ../2026-12-01-competitors/scripts/java/tools/pom.xml (mvn package).
# For each witness: entailment witnesses regenerate the variants J+Q and (J - a)+Q from J.ofn
# and check them with HermiT, Openllet (via TOOLS_JAR), Konclude and KM (when given); the
# countermodel witnesses check S+Q of every reduce-*/S.ofn, and O+Q when the corpus is given.
# Each verdict is compared with the stored checks.tsv; with LEAN, scripts/lean_checks.py runs too.
# Output: recheck-results.tsv (witness, file, checker, stored, now) and a one-line summary.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
: "${TOOLS_JAR:?set TOOLS_JAR}" "${KM:?set KM}"
WORK=${WORK:-$HERE/.recheck}; mkdir -p "$WORK"
export TMPDIR=$WORK/tmp; mkdir -p "$TMPDIR"
javac --release 11 -cp "$TOOLS_JAR" -d "$WORK/classes" "$HERE/scripts/WitnessProof.java" || exit 1
CP=$TOOLS_JAR:$WORK/classes
JX="java -Xmx16g -Dwp.timeout=600000 -cp $CP org.kmbenchmark.WitnessProof"
HF=org.semanticweb.HermiT.ReasonerFactory; OF=openllet.owlapi.OpenlletReasonerFactory
OUT=$HERE/recheck-results.tsv; : > "$OUT"
ws=("$@"); [ ${#ws[@]} -eq 0 ] && ws=($(ls "$HERE/witnesses"))
for w in "${ws[@]}"; do
  D=$HERE/witnesses/$w; R=$WORK/$w; rm -rf "$R"; mkdir -p "$R"
  get() { awk -F'\t' -v k="$1" '$1==k{print $2}' "$D/witness.tsv"; }
  Q=$(get query); A=$(get A); B=$(get B); ONTO=$(get ontology); SUITE=$(get suite)
  files=()
  if [ -f "$D/J.ofn" ]; then
    $JX variants "$D/J.ofn" "$Q" "$A" "$B" "$R/var" 2>/dev/null; files=("$R"/var/v*.ofn); stored=$D/checks.tsv
  fi
  for s in "$D"/reduce-*/S.ofn; do
    [ -f "$s" ] || continue; rz=$(basename "$(dirname "$s")"); mkdir -p "$R/$rz"
    $JX extend "$s" "$Q" "$A" "$B" "$R/$rz/ext.ofn" "$R/$rz/ext.owx" 2>/dev/null; files+=("$R/$rz/ext.ofn")
  done
  src=""; [ "$SUITE" = ore ] && [ -n "${CORPUS:-}" ] && src=$CORPUS/$ONTO.owl
  [ "$SUITE" = random ] && [ -n "${RANDOM_FILES:-}" ] && src=$RANDOM_FILES/$ONTO.ofn
  if [ -z "$(ls "$D"/J.ofn 2>/dev/null)" ] && [ -n "$src" ] && [ -f "$src" ]; then
    $JX extend "$src" "$Q" "$A" "$B" "$R/ext.ofn" "$R/ext.owx" 2>/dev/null; files+=("$R/ext.ofn")
  fi
  [ ${#files[@]} -eq 0 ] && continue
  for f in $HF $OF; do
    n=$([ $f = $HF ] && echo hermit || echo openllet)
    $JX check $f "${files[@]}" 2>/dev/null | sed "s/\t/\t$n\t/"
  done > "$R/checks.tsv"
  for v in "${files[@]}"; do
    if [ -n "${KONCLUDE:-}" ]; then
      r=$(timeout 600 "$KONCLUDE" consistency -w 1 -i "${v%.ofn}.owx" 2>&1 | grep -o -i -E 'is (consistent|inconsistent)' | head -1 | awk '{print $2}')
      printf '%s\tkonclude\t%s\n' "$v" "${r:-error}" >> "$R/checks.tsv"
    fi
    r=$(timeout 600 "$KM" classify --lines "$v" 2>/dev/null | awk '$1=="CONSISTENT"{print ($2==1?"consistent":"inconsistent")}')
    printf '%s\tkm\t%s\n' "$v" "${r:-error}" >> "$R/checks.tsv"
  done
  # compare with the stored verdicts (stored rows name var/vN.ofn, ext.ofn or reduce-X/ext.ofn)
  python3 - "$D" "$R" "$w" >> "$OUT" <<'EOF'
import sys
from pathlib import Path
D, R, w = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
def key(p):
    p = Path(p); return (p.parent.name + '/' + p.name) if p.parent.name.startswith('reduce-') else p.name
def load(f):
    d = {}
    if f.exists():
        for l in open(f):
            r = l.rstrip('\n').split('\t')
            if len(r) >= 3: d[(key(r[0]), r[1])] = r[2].strip().split(' ')[0] or 'error'
    return d
old = load(D / 'checks.tsv')
for g in D.glob('reduce-*/checks.tsv'):
    old.update(load(g))
new = load(R / 'checks.tsv')
for k, v in sorted(new.items()):
    print('\t'.join([w, k[0], k[1], old.get(k, '-'), v]))
EOF
  if [ -n "${LEAN:-}" ]; then
    cp -r "$D/witness.tsv" "$R/"; [ -f "$D/J.ofn" ] && cp "$D/J.ofn" "$R/"
    python3 "$HERE/scripts/lean_checks.py" "$KM" "$LEAN" "$R" > /dev/null && cp "$R/lean.tsv" "$R/lean-recheck.tsv"
  fi
done
awk -F'\t' '{n++; if ($4 != "-" && $4 != "error" && $5 != "error" && $4 != $5) {d++; print "CHANGED:", $0}} END {printf "recheck: %d verdicts, %d differ from the stored ones\n", n, d+0}' "$OUT"
