#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
lean_root="$repo_root/lean"
engine_root="$repo_root/engine"
bin_root="$lean_root/.lake/build/bin"
work_root="${KM_WORK_ROOT:-$repo_root/.work}"
target_root="$work_root/target"
artifact_root="$work_root/artifacts"
surface_log="$artifact_root/ht-certification-surface.log"

mkdir -p "$artifact_root"

preflight="$repo_root/tools/workspace-preflight.sh"
if [[ -x "$preflight" ]]; then
    "$preflight"
else
    free_kib=$(df -Pk "$repo_root" | awk 'NR == 2 { print $4 }')
    available_kib=$(awk '/^MemAvailable:/ { print $2 }' /proc/meminfo)
    (( free_kib >= 20 * 1024 * 1024 )) || {
        echo "HT certification gate requires at least 20 GiB free disk" >&2
        exit 1
    }
    (( available_kib >= 16 * 1024 * 1024 )) || {
        echo "HT certification gate requires at least 16 GiB available memory" >&2
        exit 1
    }
fi

checkers=(
    ht-cert-check
    ht-eq-cert-check
    ht-cardinality-cert-check
    ht-regular-cert-check
    ht-regular-cardinality-cert-check
    ht-regular-decision-cert-check
    ht-cover-obstruction-check
    ht-endpoint-role-evidence-check
    ht-cover-refinement-check
    ht-projection-cert-check
    ht-frontier-check
    ht-address-refinement-check
    ht-doubling-trace-check
    ht-cardinality-doubling-trace-check
    ht-rooted-cardinality-doubling-trace-check
    ht-ordinary-production-run-check
    ht-ordinary-unsat-production-run-check
    ht-cardinality-production-run-check
    ht-rooted-cardinality-production-run-check
    ht-rooted-ordinary-production-run-check
    ht-rooted-ordinary-taxonomy-production-run-check
    ht-rooted-cardinality-taxonomy-production-run-check
    ht-cardinality-taxonomy-production-run-check
    ht-ordinary-taxonomy-production-run-check
    ht-production-blocking-check
    ht-production-trace-check
    ht-finite-production-terminal-check
    ht-regular-production-terminal-check
    ht-equality-production-blocking-check
    ht-equality-production-trace-check
    ht-equality-production-terminal-check
    ht-cardinality-frontier-check
    ht-rooted-cardinality-frontier-check
    ht-native-abox-decision-cert-check
    ht-native-abox-source-decision-cert-check
    ht-native-abox-taxonomy-cert-check
    ht-native-abox-taxonomy-matrix-cert-check
    ht-native-abox-cardinality-taxonomy-cert-check
    ht-native-abox-cardinality-taxonomy-decision-check
    ht-native-abox-cardinality-taxonomy-run-matrix-check
    ht-cardinality-taxonomy-run-matrix-check
    ht-ordinary-taxonomy-run-matrix-check
    ht-source-bound-ordinary-taxonomy-check
    ht-source-bound-ordinary-global-check
    ht-source-bound-cardinality-global-check
    ht-source-bound-cardinality-taxonomy-check
    ht-cardinality-common-taxonomy-check
    ht-source-bound-native-abox-global-check
    ht-source-bound-native-abox-cardinality-global-check
    ht-source-bound-native-abox-taxonomy-check
    ht-source-bound-native-abox-cardinality-taxonomy-check
    ht-executable-publication-check
    ht-native-abox-taxonomy-run-matrix-check
    ht-direct-native-abox-cardinality-taxonomy-cert-check
    ht-mixed-native-abox-cardinality-taxonomy-cert-check
    ht-native-abox-taxonomy-source-cert-check
    ht-native-abox-cardinality-taxonomy-source-cert-check
    ht-joint-native-abox-classification-cert-check
    ht-anchored-premises-check
    ht-anchored-eq-cert-check
    ht-anchored-cardinality-cert-check
    ht-taxonomy-cert-check
    ht-subset-unravelling-check
)

# These statically linked executables are disposable gate products and can
# collectively occupy many gigabytes. Preserve the proof-library cache, but
# reclaim the checker binaries on exit unless explicitly retained for audit.
cleanup_native_checkers() {
    [[ "${KM_CERT_KEEP_NATIVE_CHECKERS:-0}" == "1" ]] && return
    local checker
    for checker in "${checkers[@]}"; do
        [[ ! -e "$bin_root/$checker" ]] || unlink "$bin_root/$checker"
    done
}
trap cleanup_native_checkers EXIT

# Keep the release gate exhaustive as checker executables are added. A new HT
# checker in the Lake manifest must be deliberately added above and exercised
# by this gate rather than silently remaining outside release validation.
mapfile -t declared_ht_checkers < <(
    awk '
        /^name = "ht-/ {
            value = $3
            gsub(/"/, "", value)
            print value
        }
    ' "$lean_root/lakefile.toml" | sort -u
)
checker_drift=$(
    comm -3 \
        <(printf '%s\n' "${checkers[@]}" | sort -u) \
        <(printf '%s\n' "${declared_ht_checkers[@]}")
)
if [[ -n "$checker_drift" ]]; then
    echo "HT checker manifest and certification gate differ:" >&2
    echo "$checker_drift" >&2
    exit 1
fi

(
    cd "$lean_root"
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build
    # The default Lake facets build the libraries, not every native checker.
    # Build the exact executables consumed below so an old binary can never
    # make a cross-language certification test pass or fail spuriously.
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build "${checkers[@]}"
)

# Build the release theorem surface separately and retain its axiom report.
# A cached replay still emits the `#print axioms` messages, so this audit does
# not silently disappear on incremental builds.
(
    cd "$lean_root"
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build ContextCalculus.HypertableauCertificationSurface \
        2>&1 | tee "$surface_log"
)

# Subset-blocked production terminals (docs/HYBRID-CB-HT.md section 9).
(
    cd "$lean_root"
    LEAN_NUM_THREADS="${KM_CERT_LEAN_THREADS:-4}" lake build ContextCalculus.HypertableauSubsetUnravelling \
        2>&1 | tee -a "$surface_log"
)
for theorem in SubsetUnravelling.check_sound SubsetUnravelling.check_not_unsatisfiable \
    SubsetUnravelling.check_not_entailsSub WireSubsetUnravelling.check_sound; do
    grep -q "'ContextCalculus.Hypertableau.$theorem' depends on axioms" "$surface_log" || {
        echo "missing subset-unravelling axiom audit: $theorem" >&2
        exit 1
    }
done

if grep -q 'sorryAx' "$surface_log"; then
    echo "HT certification surface depends on an admitted theorem" >&2
    exit 1
fi

surface_theorems=(
    certifiedHTGlobalPublication
    certifiedHTRegularTaxonomyPublication
    certifiedHTCardinalityTaxonomyPublication
    certifiedHTCardinalityTaxonomyRunMatrixPublication
    certifiedHTOrdinaryTaxonomyRunMatrixPublication
    certifiedHTNativeABoxTaxonomyPublication
    certifiedHTNativeABoxCardinalityTaxonomyPublication
    certifiedHTSourceBoundNativeABoxGlobalPublication
    certifiedHTSourceBoundNativeABoxCardinalityGlobalPublication
    certifiedHTSourceBoundNativeABoxTaxonomyPublication
    certifiedHTSourceBoundNativeABoxCardinalityTaxonomyPublication
    certifiedHTExecutableGlobalPublication
    certifiedHTExecutableTaxonomyPublication
    certifiedHTDirectCommonTaxonomyPublication
    certifiedHTMixedCommonTaxonomyPublication
    certifiedHTBundleCommonTaxonomyPublication
    certifiedHTDirectCardinalityCommonTaxonomyPublication
    certifiedHTMixedCardinalityCommonTaxonomyPublication
    certifiedHTBundleCardinalityCommonTaxonomyPublication
)
for theorem in "${surface_theorems[@]}"; do
    grep -q "HypertableauCertificationSurface.*$theorem\|'ContextCalculus.Hypertableau.$theorem'" \
        "$surface_log" || {
        echo "missing HT certification-surface axiom audit: $theorem" >&2
        exit 1
    }
done

for theorem in DLSafeRulePath.rolling_iff DLSafeRulePath.endpoint_compilation_iff DLSafeRuleForest.body_only_elimination DLSafeRuleForest.named_cover_exists DLSafeRuleForest.independent_branches; do
    grep -Fq "'ContextCalculus.$theorem' does not depend on any axioms" "$surface_log" || {
        echo "missing axiom-free DL-safe rule compiler lemma: $theorem" >&2
        exit 1
    }
done

grep -Fq "'ContextCalculus.Hypertableau.selectedSubjectPublicPublication' does not depend on any axioms" "$surface_log" || {
    echo "missing selected-subject publication axiom audit" >&2
    exit 1
}

# Require reports for the numeric support lemmas, including those using the
# standard classical axioms. The global sorryAx check above still applies.
for theorem in DatatypeValueEmbedding.has_value_iff DatatypeValueEmbedding.disjunctive_has_value_iff DatatypeValueEmbedding.subproperty_iff FunctionalDatatypeQuotient.functional_preserved FunctionalDatatypeQuotient.exists_preserved FunctionalDatatypeQuotient.forall_preserved FunctionalDatatypeQuotient.global_range_implies_local FunctionalDatatypeQuotient.redundant_local_range FunctionalDatatypeQuotient.literal_assertion_preserved FunctionalDatatypeQuotient.cardinality_preserved FunctionalDatatypeQuotient.maximum_cardinality_preserved FunctionalDatatypeQuotient.exact_cardinality_preserved IntegerProfileCover.cut_cover IntegerProfileCover.same_profile IntegerProfileCover.predicate_family_cover IntegerProfileCover.deduplicated_family_cover IntegerProfileCover.bounded_cut_cover; do
    grep -Fq "'ContextCalculus.$theorem'" "$surface_log" || {
        echo "missing numeric-support axiom audit: $theorem" >&2
        exit 1
    }
done

for theorem in atLeast_congr class_preserved tbox_preserved abox_preserved; do
    grep -Fq "'ContextCalculus.DatatypeClassTransport.$theorem' does not depend on any axioms" "$surface_log" || {
        echo "missing axiom-free datatype class transport audit: $theorem" >&2
        exit 1
    }
done

for theorem in formula_transfer sensitive_exact fresh_value_avoids_literals two_distinct_realizers top_positive atomic_cell_decides cell_cover_valid; do
    grep -Fq "'ContextCalculus.DatatypeCellRealization.$theorem' does not depend on any axioms" "$surface_log" || {
        echo "missing axiom-free datatype cell realization audit: $theorem" >&2
        exit 1
    }
done

for theorem in asymmetric_iff_disjoint_inverse asymmetric_irreflexive irreflexive_iff_global_not_self irreflexive_of_empty reflexive_role_nonempty mirrored_negation_detects_either_orientation merge_conflict_incident reported_conflict_is_merged_clash top_identity_abox_entailment_iff top_identity_abox_consistent_iff; do
    grep -Fq "'ContextCalculus.RoleDisjointnessNormalization.$theorem' does not depend on any axioms" "$surface_log" || {
        echo "missing axiom-free role-disjointness audit: $theorem" >&2
        exit 1
    }
done

for theorem in relocated_link_holds relocated_self_link_holds representative_label_holds realizes_comp; do
    grep -Fq "'ContextCalculus.MergeRelocation.$theorem'" "$surface_log" || {
        echo "missing merge-relocation audit: $theorem" >&2
        exit 1
    }
done

for theorem in countermodel_refutes known_super_refutes and_left_necessary and_right_necessary marker_refutes_host marker_extension_conservative marker_extension_implies; do
    grep -Fq "'ContextCalculus.CandidateModelRefutation.$theorem'" "$surface_log" || {
        echo "missing candidate-model refutation audit: $theorem" >&2
        exit 1
    }
done

for theorem in sound model_preserved; do
    grep -Fq "'ContextCalculus.SourceSubsumerClosure.$theorem' does not depend on any axioms" "$surface_log" || {
        echo "missing axiom-free source-closure audit: $theorem" >&2
        exit 1
    }
done

for checker in "${checkers[@]}"; do
    [[ -x "$bin_root/$checker" ]] || {
        echo "missing Lean checker: $bin_root/$checker" >&2
        exit 1
    }
done

(
    cd "$engine_root"
    export CARGO_TARGET_DIR="$target_root"
    # Route-selection unit tests run before certificate-path overrides below.
    cargo test --release --lib orchestrate::race::tests -- --test-threads=1
    cargo test --release --lib reflexivity_global_self_encoding_preserves_root_and_successor_consequences -- --test-threads=1
    cargo test --release --lib singleton_value_identity_rejects_distinct_successors -- --nocapture
    cargo test --release --lib finite_datatype_cover_controls_cardinality_and_missing_evidence_defers -- --nocapture --test-threads=1
    cargo test --release --lib bridge_plain_string_literal_is_the_xsd_string_abbreviation -- --nocapture --test-threads=1
    cargo test --release --lib bridge_datetime_literals_preserve_owl_value_identity -- --nocapture --test-threads=1
    cargo test --release --lib bridge_tbox_datatype_extension_ -- --nocapture --test-threads=1
    cargo test --release --lib bridge_equivalent_non_candidate_definition_is_tested -- --nocapture --test-threads=1
    cargo test --release --test bridge_conditional_full_replay -- --test-threads=1
    cargo test --release --lib bridge_role_disjointness_ -- --nocapture --test-threads=1
    cargo test --release --lib disjoint_role_merge_check_ -- --nocapture --test-threads=1
    cargo test --release --lib top_identity_abox_separation_certificate_fails_closed -- --nocapture --test-threads=1
    cargo test --release --test integral_datatype_difference -- --test-threads=1
    cargo test --release --lib explicit_finite_cover_is_not_truncated_by_interval_enumeration_cap -- --nocapture --test-threads=1
    cargo test --release --lib data_domain_zero_cardinality_forces_empty_property -- --nocapture --test-threads=1
    cargo test --release --lib native_same_individual -- --nocapture --test-threads=1
    cargo test --release --lib original_data_assertions_preserve_value_identity_and_functional_clashes -- --nocapture --test-threads=1
    cargo test --release --lib source_closure_ -- --test-threads=1
    cargo test --release --lib source_post_closure_ -- --test-threads=1
    cargo test --release --lib definition_containment_subsumers_reach_the_classification_output -- --test-threads=1
    cargo test --release --lib bridge_candidate_ -- --test-threads=1
    cargo test --release --lib bridge_model_positive_tags_reads_cow_additional_alias_with_local_shadowing -- --test-threads=1
    cargo test --release --lib node_vector_cow_tests -- --test-threads=1
    cargo test --release --lib konclude_ht::process::db1::tests:: -- --test-threads=1
    cargo test --release --lib konclude_ht::completion::context::context_init_tests:: -- --test-threads=1
    cargo test --release --lib classification_message_analyser_visit_reuse_preserves_all_ordered_payloads -- --test-threads=1
    cargo test --release --lib preferred_nominal_probe_ -- --test-threads=1
    cargo test --release --lib orchestrate::public_subjects::tests -- --test-threads=1
    cargo test --release --lib production_subject_subset_matches_full_taxonomy_projection -- --test-threads=1
    cargo test --release --lib frontend::data_abox_projection:: -- --test-threads=1
    cargo test --release --lib frontend::ground -- --test-threads=1
    cargo test --release --lib frontend::rule_paths:: -- --test-threads=1
    cargo test --release --lib orchestrate::data_source:: -- --test-threads=1
    cargo test --release --test data_abox_projection -- --test-threads=1
    cargo test --release --lib orchestrate::data_source:: -- --test-threads=1
    export KM_HT_TEST_REGULAR_LEAN_CHECKER="$bin_root/ht-regular-cert-check"
    export KM_HT_TEST_LEAN_PROJECTION_CHECKER="$bin_root/ht-projection-cert-check"
    export KM_HT_LEAN_FRONTIER_CHECKER="$bin_root/ht-address-refinement-check"
    export KM_HT_LEAN_CARDINALITY_FRONTIER_CHECKER="$bin_root/ht-cardinality-frontier-check"
    export KM_HT_LEAN_ROOTED_CARDINALITY_FRONTIER_CHECKER="$bin_root/ht-rooted-cardinality-frontier-check"
    export KM_HT_TEST_LEAN_FRONTIER_CHECKER="$bin_root/ht-address-refinement-check"
    export KM_HT_LEAN_DOUBLING_TRACE_CHECKER="$bin_root/ht-doubling-trace-check"
    export KM_HT_TEST_LEAN_DOUBLING_TRACE_CHECKER="$bin_root/ht-doubling-trace-check"
    export KM_HT_LEAN_CARDINALITY_DOUBLING_TRACE_CHECKER="$bin_root/ht-cardinality-doubling-trace-check"
    export KM_HT_TEST_LEAN_CARDINALITY_DOUBLING_TRACE_CHECKER="$bin_root/ht-cardinality-doubling-trace-check"
    export KM_HT_LEAN_ROOTED_CARDINALITY_DOUBLING_TRACE_CHECKER="$bin_root/ht-rooted-cardinality-doubling-trace-check"
    export KM_HT_TEST_LEAN_ROOTED_CARDINALITY_DOUBLING_TRACE_CHECKER="$bin_root/ht-rooted-cardinality-doubling-trace-check"
    export KM_HT_LEAN_ORDINARY_PRODUCTION_RUN_CHECKER="$bin_root/ht-ordinary-production-run-check"
    export KM_HT_TEST_LEAN_ORDINARY_PRODUCTION_RUN_CHECKER="$bin_root/ht-ordinary-production-run-check"
    export KM_HT_LEAN_ORDINARY_UNSAT_PRODUCTION_RUN_CHECKER="$bin_root/ht-ordinary-unsat-production-run-check"
    export KM_HT_TEST_LEAN_ORDINARY_UNSAT_PRODUCTION_RUN_CHECKER="$bin_root/ht-ordinary-unsat-production-run-check"
    export KM_HT_LEAN_CARDINALITY_PRODUCTION_RUN_CHECKER="$bin_root/ht-cardinality-production-run-check"
    export KM_HT_TEST_LEAN_CARDINALITY_PRODUCTION_RUN_CHECKER="$bin_root/ht-cardinality-production-run-check"
    export KM_HT_LEAN_ROOTED_CARDINALITY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-cardinality-production-run-check"
    export KM_HT_TEST_LEAN_ROOTED_CARDINALITY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-cardinality-production-run-check"
    export KM_HT_LEAN_ROOTED_ORDINARY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-ordinary-production-run-check"
    export KM_HT_TEST_LEAN_ROOTED_ORDINARY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-ordinary-production-run-check"
    export KM_HT_LEAN_ROOTED_ORDINARY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-ordinary-taxonomy-production-run-check"
    export KM_HT_TEST_LEAN_ROOTED_ORDINARY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-ordinary-taxonomy-production-run-check"
    export KM_HT_LEAN_ROOTED_CARDINALITY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-cardinality-taxonomy-production-run-check"
    export KM_HT_TEST_LEAN_ROOTED_CARDINALITY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-rooted-cardinality-taxonomy-production-run-check"
    export KM_HT_LEAN_CARDINALITY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-cardinality-taxonomy-production-run-check"
    export KM_HT_TEST_LEAN_CARDINALITY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-cardinality-taxonomy-production-run-check"
    export KM_HT_LEAN_ORDINARY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-ordinary-taxonomy-production-run-check"
    export KM_HT_TEST_LEAN_ORDINARY_TAXONOMY_PRODUCTION_RUN_CHECKER="$bin_root/ht-ordinary-taxonomy-production-run-check"
    export KM_HT_LEAN_PRODUCTION_BLOCKING_CHECKER="$bin_root/ht-production-blocking-check"
    export KM_HT_TEST_LEAN_PRODUCTION_BLOCKING_CHECKER="$bin_root/ht-production-blocking-check"
    export KM_HT_LEAN_PRODUCTION_TRACE_CHECKER="$bin_root/ht-production-trace-check"
    export KM_HT_TEST_LEAN_PRODUCTION_TRACE_CHECKER="$bin_root/ht-production-trace-check"
    export KM_HT_LEAN_FINITE_PRODUCTION_TERMINAL_CHECKER="$bin_root/ht-finite-production-terminal-check"
    export KM_HT_TEST_LEAN_FINITE_PRODUCTION_TERMINAL_CHECKER="$bin_root/ht-finite-production-terminal-check"
    export KM_HT_LEAN_REGULAR_PRODUCTION_TERMINAL_CHECKER="$bin_root/ht-regular-production-terminal-check"
    export KM_HT_TEST_LEAN_REGULAR_PRODUCTION_TERMINAL_CHECKER="$bin_root/ht-regular-production-terminal-check"
    export KM_HT_LEAN_EQUALITY_PRODUCTION_BLOCKING_CHECKER="$bin_root/ht-equality-production-blocking-check"
    export KM_HT_TEST_LEAN_EQUALITY_PRODUCTION_BLOCKING_CHECKER="$bin_root/ht-equality-production-blocking-check"
    export KM_HT_LEAN_EQUALITY_PRODUCTION_TRACE_CHECKER="$bin_root/ht-equality-production-trace-check"
    export KM_HT_TEST_LEAN_EQUALITY_PRODUCTION_TRACE_CHECKER="$bin_root/ht-equality-production-trace-check"
    export KM_HT_LEAN_EQUALITY_PRODUCTION_TERMINAL_CHECKER="$bin_root/ht-equality-production-terminal-check"
    export KM_HT_TEST_LEAN_EQUALITY_PRODUCTION_TERMINAL_CHECKER="$bin_root/ht-equality-production-terminal-check"
    export KM_HT_TEST_LEAN_CARDINALITY_FRONTIER_CHECKER="$bin_root/ht-cardinality-frontier-check"
    export KM_HT_TEST_LEAN_ROOTED_CARDINALITY_FRONTIER_CHECKER="$bin_root/ht-rooted-cardinality-frontier-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_TAXONOMY_MATRIX_CHECKER="$bin_root/ht-native-abox-taxonomy-matrix-cert-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_CARDINALITY_TAXONOMY_MATRIX_CHECKER="$bin_root/ht-native-abox-cardinality-taxonomy-cert-check"
    export KM_HT_LEAN_NATIVE_ABOX_CARDINALITY_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-native-abox-cardinality-taxonomy-run-matrix-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_CARDINALITY_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-native-abox-cardinality-taxonomy-run-matrix-check"
    export KM_HT_LEAN_CARDINALITY_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-cardinality-taxonomy-run-matrix-check"
    export KM_HT_TEST_LEAN_CARDINALITY_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-cardinality-taxonomy-run-matrix-check"
    export KM_HT_LEAN_ORDINARY_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-ordinary-taxonomy-run-matrix-check"
    export KM_HT_TEST_LEAN_ORDINARY_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-ordinary-taxonomy-run-matrix-check"
    export KM_HT_LEAN_SOURCE_BOUND_ORDINARY_GLOBAL_CHECKER="$bin_root/ht-source-bound-ordinary-global-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_ORDINARY_GLOBAL_CHECKER="$bin_root/ht-source-bound-ordinary-global-check"
    export KM_HT_LEAN_SOURCE_BOUND_CARDINALITY_GLOBAL_CHECKER="$bin_root/ht-source-bound-cardinality-global-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_CARDINALITY_GLOBAL_CHECKER="$bin_root/ht-source-bound-cardinality-global-check"
    export KM_HT_LEAN_SOURCE_BOUND_CARDINALITY_TAXONOMY_CHECKER="$bin_root/ht-source-bound-cardinality-taxonomy-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_CARDINALITY_TAXONOMY_CHECKER="$bin_root/ht-source-bound-cardinality-taxonomy-check"
    export KM_HT_LEAN_CARDINALITY_COMMON_TAXONOMY_CHECKER="$bin_root/ht-cardinality-common-taxonomy-check"
    export KM_HT_TEST_LEAN_CARDINALITY_COMMON_TAXONOMY_CHECKER="$bin_root/ht-cardinality-common-taxonomy-check"
    export KM_HT_LEAN_SOURCE_BOUND_ORDINARY_TAXONOMY_CHECKER="$bin_root/ht-source-bound-ordinary-taxonomy-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_ORDINARY_TAXONOMY_CHECKER="$bin_root/ht-source-bound-ordinary-taxonomy-check"
    export KM_HT_LEAN_SOURCE_BOUND_NATIVE_ABOX_GLOBAL_CHECKER="$bin_root/ht-source-bound-native-abox-global-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_NATIVE_ABOX_GLOBAL_CHECKER="$bin_root/ht-source-bound-native-abox-global-check"
    export KM_HT_LEAN_SOURCE_BOUND_NATIVE_ABOX_CARDINALITY_GLOBAL_CHECKER="$bin_root/ht-source-bound-native-abox-cardinality-global-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_NATIVE_ABOX_CARDINALITY_GLOBAL_CHECKER="$bin_root/ht-source-bound-native-abox-cardinality-global-check"
    export KM_HT_LEAN_SOURCE_BOUND_NATIVE_ABOX_TAXONOMY_CHECKER="$bin_root/ht-source-bound-native-abox-taxonomy-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_NATIVE_ABOX_TAXONOMY_CHECKER="$bin_root/ht-source-bound-native-abox-taxonomy-check"
    export KM_HT_LEAN_SOURCE_BOUND_NATIVE_ABOX_CARDINALITY_TAXONOMY_CHECKER="$bin_root/ht-source-bound-native-abox-cardinality-taxonomy-check"
    export KM_HT_TEST_LEAN_SOURCE_BOUND_NATIVE_ABOX_CARDINALITY_TAXONOMY_CHECKER="$bin_root/ht-source-bound-native-abox-cardinality-taxonomy-check"
    export KM_HT_LEAN_EXECUTABLE_PUBLICATION_CHECKER="$bin_root/ht-executable-publication-check"
    export KM_HT_TEST_LEAN_EXECUTABLE_PUBLICATION_CHECKER="$bin_root/ht-executable-publication-check"
    export KM_HT_LEAN_NATIVE_ABOX_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-native-abox-taxonomy-run-matrix-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_TAXONOMY_RUN_MATRIX_CHECKER="$bin_root/ht-native-abox-taxonomy-run-matrix-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_TAXONOMY_SOURCE_CHECKER="$bin_root/ht-native-abox-taxonomy-source-cert-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_CARDINALITY_TAXONOMY_SOURCE_CHECKER="$bin_root/ht-native-abox-cardinality-taxonomy-source-cert-check"
    export KM_HT_TEST_LEAN_JOINT_NATIVE_ABOX_CLASSIFICATION_CHECKER="$bin_root/ht-joint-native-abox-classification-cert-check"
    # The global verdict, taxonomy and remaining HT test checkers. Without
    # them the tests below fall back to /bin/true or skip their Lean step, so
    # a wire mismatch with these checkers stayed outside the gate (defects H1
    # and T1, docs/HYBRID-CB-HT.md section 10).
    export KM_HT_TEST_LEAN_CHECKER="$bin_root/ht-cert-check"
    export KM_HT_TEST_LEAN_GLOBAL_CHECKER="$bin_root/ht-cert-check"
    export KM_HT_TEST_LEAN_TAXONOMY_CHECKER="$bin_root/ht-taxonomy-cert-check"
    export KM_HT_TEST_LEAN_CARDINALITY_CHECKER="$bin_root/ht-cardinality-cert-check"
    export KM_HT_TEST_NATIVE_ABOX_DECISION_CHECKER="$bin_root/ht-native-abox-decision-cert-check"
    export KM_HT_TEST_PROJECTION_CHECKER="$bin_root/ht-projection-cert-check"
    export KM_HT_TEST_LEAN_NATIVE_ABOX_SOURCE_DECISION_CHECKER="$bin_root/ht-native-abox-source-decision-cert-check"

    cargo test --release --lib equality_decision_pairwise_blocks_and_checks_a_satisfiable_cycle -- --nocapture
    cargo test --release --lib cardinality_decision_blocks_and_checks_a_cyclic_minimum -- --nocapture
    cargo test --release --lib cardinality_frontier_distinguishes_minimum_siblings_and_lean_checks_it -- --nocapture
    cargo test --release --lib certified_unsat_refutation_deepens_past_the_historical_node_cap -- --nocapture
    cargo test --release --lib regular_decision_envelope_carries_finite_unsat_and_lean_checks_it -- --nocapture
    cargo test --release --lib regular_decision_prefers_a_checked_finite_sat_model -- --nocapture
    cargo test --release --lib equality_free_decision_emits_sat_or_unsat_checker_ready_evidence -- --nocapture
    cargo test --release --lib global_decision_wraps_regular_evidence_for_the_main_lean_checker -- --nocapture
    cargo test --release --lib lean_preprocessing_wire_certifies_trigger_and_contrapositives -- --nocapture
    cargo test --release --lib lean_taxonomy_wire_covers_every_concept_and_ordered_pair -- --nocapture
    cargo test --release --lib lean_taxonomy_wire_uses_anchored_negative_cells_for_a_genuine_equality_head -- --nocapture
    cargo test --release --lib ordinary_unsat_production_run_rejects_a_sat_terminal -- --nocapture
    cargo test --release --lib equality_decision_emits_sat_or_unsat_checker_ready_evidence -- --nocapture
    cargo test --release --lib equality_production_blocking_checks_rejection_provenance -- --nocapture
    cargo test --release --lib native_abox_production_blocking_checks_joint_rejection_provenance -- --nocapture
    cargo test --release --lib equality_and_cardinality_folds_copy_incoming_blocker_edges -- --nocapture
    cargo test --release --lib equality_free_refutation_pairwise_blocks_a_satisfiable_cycle -- --nocapture
    cargo test --release --lib cardinality_doubling_histories_reject_stale_single_and_multi_root_rounds -- --nocapture
    cargo test --release --lib cardinality_decision_emits_sat_or_unsat_checker_ready_evidence -- --nocapture
    cargo test --release --lib cardinality_taxonomy_run_matrix_binds_every_query_coordinate -- --nocapture
    cargo test --release --lib ordinary_taxonomy_run_matrix_binds_every_query_coordinate -- --nocapture
    cargo test --release --lib source_bound_ordinary_taxonomy_rejects_an_unrelated_valid_target -- --nocapture
    cargo test --release --lib native_abox_global_decision_uses_joint_sat_wire -- --nocapture
    cargo test --release --lib rooted_ordinary_run_rejects_a_terminal_from_another_abox -- --nocapture
    KM_HT_LEAN_NATIVE_ABOX_TAXONOMY_CHECKER="$bin_root/ht-native-abox-taxonomy-cert-check" \
      KM_HT_TEST_LEAN_NATIVE_ABOX_TAXONOMY_CHECKER="$bin_root/ht-native-abox-taxonomy-cert-check" \
      cargo test --release --lib native_abox_taxonomy_cells_use_one_joint_checked_state -- --nocapture
    cargo test --release --lib native_abox_taxonomy_matrix_is_complete_and_tamper_evident -- --nocapture
    KM_HT_LEAN_NATIVE_ABOX_CARDINALITY_TAXONOMY_CHECKER="$bin_root/ht-native-abox-cardinality-taxonomy-decision-check" \
      KM_HT_TEST_LEAN_NATIVE_ABOX_CARDINALITY_TAXONOMY_CHECKER="$bin_root/ht-native-abox-cardinality-taxonomy-decision-check" \
      cargo test --release --lib native_abox_cardinality_taxonomy_matrix_is_joint_and_tamper_evident -- --nocapture
    cargo test --release --lib native_abox_cardinality_global_decision_uses_joint_wire -- --nocapture
    cargo test --release --lib every_cardinality_taxonomy_projection_passes_the_common_lean_checker -- --nocapture
    cargo test --release --lib source_matrix_passes_real_lean_checker -- --nocapture
    cargo test --release --lib joint_native_abox_classification_carries_one_source_and_abox -- --nocapture
    cargo test --release --lib joint_native_abox_source_matrix_passes_real_lean_checker_on_all_six_routes -- --nocapture
    cargo test --release --lib certified_input_coverage_matches_the_lean_truth_table -- --nocapture
    cargo test --release --lib conditional_full_nominal_filler_preserves_asserted_type_subsumption -- --nocapture
    cargo test --release --lib unfinished_saturation_seeds_cannot_publish_a_taxonomy -- --nocapture
    cargo test --release --lib terminal_separator -- --nocapture
    cargo test --release --lib s07_successor_work_budget_preserves_pending_work_and_allows_a_finite_drain -- --nocapture
    cargo test --release --lib s07_successor_deadline_interrupts_cyclic_qualified_notifications -- --nocapture
    cargo test --release --lib regular_certificate_serializes_general_guarded_residual_bodies -- --nocapture
    # Tests that read the variables above and are not listed earlier. Lean
    # checkers fail to start threads near the host's commit limit when many
    # run in parallel, so these run one at a time.
    for test in \
        identity_normalized_regular_source_lists_the_lean_target_ontology \
        regular_decision_prefers_a_checked_finite_sat_model \
        lean_taxonomy_checker_accepts_a_materialized_equality_body \
        lean_taxonomy_wire_passes_native_checker_when_configured \
        lean_query_wires_pass_native_checker_when_configured \
        lean_unsat_wire_passes_native_checker_when_configured \
        lean_equality_query_wires_pass_native_checker_when_configured \
        lean_equality_refutation_query_wires_serialize \
        lean_equality_sat_wire_passes_native_checker_when_configured \
        lean_equality_unsat_wire_passes_native_checker_when_configured \
        lean_body_equality_normalization_wire_certifies_the_source_clause \
        lean_cardinality_sat_wire_passes_native_checker_when_configured \
        lean_distinct_cardinality_wire_passes_native_checker_when_configured \
        anchored_equality_producer_derives_a_unique_nominal_representative \
        native_abox_cardinality_refutation_uses_joint_lean_boundary \
        native_abox_unsat_refutation_uses_joint_lean_boundary \
        certified_raw_role_chain_participates_in_ht_refutation \
        _native_abox_refutation_passes_real_lean_checker \
        _native_abox_cardinality_refutation_passes_real_lean_checker \
        _native_abox_sat_source_decision_passes_real_lean_checker \
        _native_abox_cardinality_sat_source_decision_passes_real_lean_checker; do
        cargo test --release --lib "$test" -- --nocapture --test-threads=1
    done
    cargo test --release --test ht_taxonomy_certificate -- --nocapture --test-threads=1
    KM_REQUIRE_LEAN_CHECKERS=1 \
      KM_HT_TEST_SUBSET_MODEL_CHECKER="$bin_root/ht-subset-unravelling-check" \
      cargo test --release --test ht_subset_model_certificate -- --nocapture --test-threads=1
)
