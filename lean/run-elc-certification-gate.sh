#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
lean_root="$repo_root/lean"
engine_root="$repo_root/engine"
bin_root="$lean_root/.lake/build/bin"
work_root="${KM_WORK_ROOT:-$repo_root/.work}"
target_root="$work_root/target"
artifact_root="$work_root/artifacts"
surface_log="$artifact_root/elc-certification-surface.log"

mkdir -p "$artifact_root"
preflight="$repo_root/tools/workspace-preflight.sh"
if [[ -x "$preflight" ]]; then
    "$preflight"
else
    /home/leechuck/Public/software/kobayashi-marust/tools/workspace-preflight.sh
fi

checker="$bin_root/elc-cert-check"
cleanup_native_checker() {
    [[ "${KM_CERT_KEEP_NATIVE_CHECKERS:-0}" == "1" ]] && return
    [[ ! -e "$checker" ]] || unlink "$checker"
}
trap cleanup_native_checker EXIT

(
    cd "$lean_root"
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build elc-cert-check
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build \
        ContextCalculus.ELCompletionExecutablePublication \
        ContextCalculus.ELNormalCheckerTermEmbedding \
        ContextCalculus.ELCommonSourceWire \
        2>&1 | tee "$surface_log"
)

if grep -q 'sorryAx' "$surface_log"; then
    echo "ELC certification surface depends on an admitted theorem" >&2
    exit 1
fi

grep -q "ELCompletionPublication.*checkV5_publication_semantics\|'ContextCalculus.ELCompletion.DecodedCertificate.checkV5_publication_semantics'" \
    "$surface_log" || {
    echo "missing ELC publication-surface axiom audit" >&2
    exit 1
}

grep -q "ELCompletionExecutablePublication.*check_publication_semantics\|'ContextCalculus.ELCompletion.WireCertificate.check_publication_semantics'" \
    "$surface_log" || {
    echo "missing executable ELC wire-publication axiom audit" >&2
    exit 1
}

grep -q "'ContextCalculus.ELCompletion.WireCertificate.checkFast_publication_semantics'" \
    "$surface_log" || {
    echo "missing axiom audit of the fast ELC wire check run by elc-cert-check" >&2
    exit 1
}

for theorem in \
    models_encodeNormalOntology_modelOfNormalAndRaw \
    commonCombinedEntails_iff_elcSource \
    commonMappedCombinedEntails_iff_finite \
    finiteELCSourceEntails_iff_publicationSource \
    WireCertificate.check_common_source_sound
do
    grep -q "$theorem" "$surface_log" || {
        echo "missing ELC common-source axiom audit: $theorem" >&2
        exit 1
    }
done

[[ -x "$checker" ]] || {
    echo "missing Lean checker: $checker" >&2
    exit 1
}

(
    cd "$engine_root"
    export CARGO_TARGET_DIR="$target_root"
    export KM_ELC_TEST_LEAN_CHECKER="$checker"
    cargo test --release --lib \
        elcomplete::tests::lean_certificate_reconstructs_and_audits_the_production_fixpoint \
        -- --nocapture
    cargo test --release --lib \
        elcomplete::tests::lean_v5_certificate_checks_source_partition_and_rejects_tampering \
        -- --nocapture
    cargo test --release --lib \
        elcomplete::tests::lean_residual_compilation_payload_accepts_and_tampering_fails \
        -- --nocapture
    cargo test --release --lib \
        elcomplete::tests::pure_el_existential_gets_an_identity_witness_record \
        -- --nocapture
    cargo test --release --lib \
        elcomplete::tests::lean_checker_accepts_a_bottom_head_normal_form \
        -- --nocapture
    cargo test --release --lib \
        elcomplete::tests::lean_checker_accepts_an_existential_with_an_unsatisfiable_filler \
        -- --nocapture
    cargo test --release --test elc_certificate -- --nocapture
)

echo "ELC certification gate passed"
