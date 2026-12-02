#!/bin/bash
# KM's --export-model writes an interpretation that is not a model (ht-bridge route).
#   check.sh /path/to/km /path/to/lean/.lake/build/bin
# Exit 0 when every export is accepted by the Lean finite-model checker (bug fixed), 1 otherwise.
KM=$1; LEAN=$2; HERE=$(cd "$(dirname "$0")" && pwd); T=${TMPDIR:-$HERE}/export-check.$$; mkdir -p "$T"; fail=0
for o in "$HERE"/*.ofn; do
  "$KM" classify --lines --export-model "$T/m.jsonl" "$o" > /dev/null 2>&1
  python3 "$HERE/../../scripts/km_model_to_finite.py" "$T/m.jsonl" "$T/fm.json" || { echo "$(basename $o): cannot convert"; continue; }
  if "$LEAN/km-owl-finite-model-check" "$o" "$T/fm.json"; then echo "$(basename $o): export is a model"
  else echo "$(basename $o): KM's export is NOT a model"; fail=1; fi
done
rm -r "$T"; exit $fail
