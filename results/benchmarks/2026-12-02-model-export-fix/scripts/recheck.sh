#!/bin/bash
# Re-run KM's model export on the 53 inputs and the 2 minimal tests and check every export
# independently.
#   KM=/path/km LEAN=/path/lean/.lake/build/bin TOOLS_JAR=/path/tools.jar OUT=dir bash recheck.sh
# TOOLS_JAR: OWL API 5.5.1 + HermiT + Openllet (../2026-12-01-competitors/scripts/java/tools).
# Writes $OUT/results.tsv: case, KM exit, export status, route, unseparated pairs, Lean finite-model
# check, OWL API axiom-by-axiom check, HermiT and Openllet on the ontology plus the model's diagram,
# HermiT vs KM classification.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); TOP=$(cd "$HERE/.." && pwd)
FIX=$(cd "$TOP/../../../engine/tests/fixtures/export_model_is_a_model" && pwd)
: "${KM:?}" "${LEAN:?}" "${TOOLS_JAR:?}" "${OUT:?}"
mkdir -p "$OUT/classes"; export TMPDIR=${TMPDIR:-$OUT}
javac -cp "$TOOLS_JAR" -d "$OUT/classes" "$HERE/ModelCheck.java" "$HERE/ClassCompare.java" 2>/dev/null || exit 1
CP=$TOOLS_JAR:$OUT/classes
printf 'case\tkm_exit\tstatus\troute\tunseparated\tlean\taxiom_check\thermit_diagram\topenllet_diagram\tclassification_vs_hermit\n' > "$OUT/results.tsv"
for o in "$TOP"/cases/*.ofn "$FIX/export-inverse.ofn" "$FIX/export-self-inverse-functional.ofn"; do
  n=$(basename "$o" .ofn); j=$OUT/$n.jsonl
  "$KM" classify --lines --iris full --export-model "$j" --export-model-budget 60 "$o" > "$OUT/$n.out" 2> "$OUT/$n.err"; rc=$?
  h=$(head -1 "$j" | python3 -c 'import json,sys; h=json.load(sys.stdin); print(h.get("status"), h.get("route","-"), len(h.get("unseparated_rows",[])), sep="\t")')
  if python3 "$HERE/to_finite.py" "$j" "$OUT/$n.fm.json" 2>/dev/null; then
    "$LEAN/km-owl-finite-model-check" "$o" "$OUT/$n.fm.json" > /dev/null 2>&1 && lean=accepted || lean=REJECTED
  else lean=no-model; fi
  jh=$(java -Xmx4g -cp "$CP" ModelCheck "$o" "$j" hermit 2>/dev/null | tr '\n' '\t')
  jo=$(java -Xmx4g -cp "$CP" ModelCheck "$o" "$j" openllet 2>/dev/null | sed -n 2p)
  cc=$(java -Xmx4g -cp "$CP" ClassCompare "$o" "$OUT/$n.out" 2>/dev/null | cut -c1-60)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$n" "$rc" "$h" "$lean" "$(echo "$jh" | cut -f1 | cut -c1-60)" \
    "$(echo "$jh" | cut -f3)" "$jo" "$cc" >> "$OUT/results.tsv"
done
cut -f3,6,7,8,9 "$OUT/results.tsv" | tail -n +2 | sed 's/ [0-9]* elements//' | sort | uniq -c
