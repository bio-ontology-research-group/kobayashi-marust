#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
lean_root="$repo_root/lean"
engine_root="$repo_root/engine"
bin_path="$lean_root/.lake/build/bin/km-automatic-routing-check"
ref_bin_path="$lean_root/.lake/build/bin/km-el-reference"
owl_bin_path="$lean_root/.lake/build/bin/km-owl-reference"
finite_model_bin_path="$lean_root/.lake/build/bin/km-owl-finite-model-check"
finite_reference_bin_path="$lean_root/.lake/build/bin/km-owl-finite-cover-reference"
finite_publication_bin_path="$lean_root/.lake/build/bin/km-owl-finite-cover-publication"
general_nominal_bin_path="$lean_root/.lake/build/bin/km-general-nominal-tests"
general_loop_free_bin_path="$lean_root/.lake/build/bin/km-general-loop-free-tests"
general_publication_bin_path="$lean_root/.lake/build/bin/km-owl-general-publication"
general_rule_bin_path="$lean_root/.lake/build/bin/km-general-rule-query-tests"
general_rule_publication_bin_path="$lean_root/.lake/build/bin/km-owl-general-rule-publication"
general_query_bin_path="$lean_root/.lake/build/bin/km-owl-general-query-publication"
general_query_batch_bin_path="$lean_root/.lake/build/bin/km-owl-general-query-batch-publication"
owl_fixtures="$engine_root/tests/fixtures/reference_stage"
work_root="${KM_WORK_ROOT:-$repo_root/.work}"
target_root="$work_root/target"
artifact_root="$work_root/artifacts"
surface_log="$artifact_root/routing-certification-surface.log"
lean_threads=${KM_CERT_LEAN_THREADS:-1}
lean_cpuset=${KM_CERT_LEAN_CPUSET:-0-3}

mkdir -p "$artifact_root"

preflight="$repo_root/tools/workspace-preflight.sh"
if [[ -x "$preflight" ]]; then
    "$preflight"
else
    /home/leechuck/Public/software/kobayashi-marust/tools/workspace-preflight.sh
fi

cleanup_checker() {
    [[ "${KM_CERT_KEEP_NATIVE_CHECKERS:-0}" == "1" ]] && return
    [[ ! -e "$bin_path" ]] || unlink "$bin_path"
    [[ ! -e "$ref_bin_path" ]] || unlink "$ref_bin_path"
    [[ ! -e "$owl_bin_path" ]] || unlink "$owl_bin_path"
    [[ ! -e "$finite_model_bin_path" ]] || unlink "$finite_model_bin_path"
    [[ ! -e "$finite_reference_bin_path" ]] || unlink "$finite_reference_bin_path"
    [[ ! -e "$finite_publication_bin_path" ]] || unlink "$finite_publication_bin_path"
    [[ ! -e "$general_nominal_bin_path" ]] || unlink "$general_nominal_bin_path"
    [[ ! -e "$general_loop_free_bin_path" ]] || unlink "$general_loop_free_bin_path"
    [[ ! -e "$general_publication_bin_path" ]] || unlink "$general_publication_bin_path"
    [[ ! -e "$general_rule_bin_path" ]] || unlink "$general_rule_bin_path"
    [[ ! -e "$general_rule_publication_bin_path" ]] || unlink "$general_rule_publication_bin_path"
    [[ ! -e "$general_query_bin_path" ]] || unlink "$general_query_bin_path"
    [[ ! -e "$general_query_batch_bin_path" ]] || unlink "$general_query_batch_bin_path"
}
trap cleanup_checker EXIT

(
    cd "$lean_root"
    LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" lake build \
        ContextCalculus \
        ContextCalculus.CertifiedRouting \
        ContextCalculus.KMAutomaticRouting \
        ContextCalculus.KMAutomaticSupervisor \
        ContextCalculus.KMWorkerPublication \
        ContextCalculus.KMCommonRoutingSource \
        ContextCalculus.KMConcreteWorkerAdapters \
        ContextCalculus.KMConcreteAutomaticSupervisor \
        ContextCalculus.KMIncrementalExplanationCertification \
        ContextCalculus.IncrementalHornActivation \
        ContextCalculus.IncrementalSourceLocality \
        ContextCalculus.IncrementalDeletionSupport \
        ContextCalculus.IncrementalModuleReuse \
        ContextCalculus.IncrementalDataModuleReuse \
        ContextCalculus.IncrementalUnionConsistency \
        ContextCalculus.IncrementalDataConsistency \
        ContextCalculus.IncrementalDataCardinality \
        ContextCalculus.IncrementalVerifiedSupport \
        ContextCalculus.IncrementalGlobalTold \
        ContextCalculus.KMAtomicABoxPublication \
        ContextCalculus.HypertableauABoxQuotient \
        ContextCalculus.ABoxBooleanInclusion \
        ContextCalculus.EndpointTransitivity \
        ContextCalculus.EndpointRoleHierarchy \
        ContextCalculus.GuardedTransitivity \
        ContextCalculus.AbsorbingTransitivity \
        ContextCalculus.DLSafeAtomicTaxonomyExtension \
        ContextCalculus.DLSafeRuleJoinOrdering \
        ContextCalculus.TaxonomyGraphSerialization \
        ContextCalculus.DLSafeGroundRuleNormalization \
        ContextCalculus.InverseRoleChainNormalization \
        ContextCalculus.NativeCardinalityNormalization \
        ContextCalculus.ELCheckerTermEmbedding \
        ContextCalculus.ELNormalCheckerTermEmbedding \
        ContextCalculus.ELCommonSourceWire \
        ContextCalculus.HTCheckerTermEmbedding \
        ContextCalculus.HTDirectCommonSourceWire \
        ContextCalculus.HTDirectTaxonomyCommonPublication \
        ContextCalculus.HTMixedTaxonomyCommonPublication \
        ContextCalculus.HTBundleTaxonomyCommonPublication \
        ContextCalculus.HTSkolemPairCheckerTermEmbedding \
        ContextCalculus.HTMixedCommonSourceWire \
        ContextCalculus.HTSkolemBundleCheckerTermEmbedding \
        ContextCalculus.HTBundleCommonSourceWire \
        ContextCalculus.HTCardinalityCheckerTermEmbedding \
        ContextCalculus.HTDirectCardinalityCommonSourceWire \
        ContextCalculus.HTMixedCardinalityCommonSourceWire \
        ContextCalculus.HTBundleCardinalityCommonSourceWire \
        ContextCalculus.HTCommonRoutingWire \
        ContextCalculus.HTRoutingSource \
        ContextCalculus.ELCommonSourceRecognizer \
        ContextCalculus.ELReferenceSaturation \
        ContextCalculus.ALCCommonSourceRecognizer \
        ContextCalculus.ALCReferenceSaturation \
        ContextCalculus.SparseTaxonomy \
        ContextCalculus.KMSupervisorInstance \
        ContextCalculus.OWL.Semantics \
        ContextCalculus.OWL.Fragment \
        ContextCalculus.OWL.Parse \
        ContextCalculus.OWL.Names \
        ContextCalculus.OWL.ParseTests \
        ContextCalculus.OWL.Datatypes.StringRefinementTests \
        ContextCalculus.OWL.Datatypes.OracleStringTests \
        ContextCalculus.OWLFrontend.ELTranslateCorrect \
        ContextCalculus.OWLFrontend.ELTranslateTests \
        ContextCalculus.OWLFrontend.ALCTranslateCorrect \
        ContextCalculus.OWLFrontend.ALCTranslateTests \
        ContextCalculus.OWLFrontend.Reference \
        ContextCalculus.OWLFrontend.ReferenceReadout \
        ContextCalculus.OWLFrontend.RuleHintRows \
        ContextCalculus.OWLFrontend.FiniteCoverCompleteness \
        ContextCalculus.OWLFrontend.RuleQueryTransport \
        ContextCalculus.OWLFrontend.FiniteModelCheck \
        ContextCalculus.OWLFrontend.FiniteModelCompleteness \
        ContextCalculus.OWLFrontend.FiniteCoverDecision \
        ContextCalculus.OWLFrontend.FiniteCoverPublication \
        ContextCalculus.SROIQ.RegularLanguageObstacleDFA \
        ContextCalculus.SRIQN.CountedNeighbours \
        ContextCalculus.SRIQN.NominalPromotionBound \
        ContextCalculus.SRIQN.PromotionOperations \
        ContextCalculus.SRIQN.ModelGuidedReindex \
        ContextCalculus.SROIQ.AutomatonClosureObstacle \
        ContextCalculus.SROIQ.AutomatonRanked \
        ContextCalculus.SROIQ.AutomatonRankCheck \
        ContextCalculus.SROIQ.ChainEncodingWithListing \
        ContextCalculus.SROIQ.ChainRanked \
        ContextCalculus.SROIQ.AutomatonRankedTests \
        ContextCalculus.SROIQ.AutomatonRankSynthesisTests \
        ContextCalculus.SRIQN.GeneralBoundCheck \
        ContextCalculus.SRIQN.GeneralStreaming \
        ContextCalculus.SRIQN.GeneralProcedure \
        ContextCalculus.SRIQN.GeneralProcedureExamples \
        ContextCalculus.SRIQN.GeneralDataParts \
        ContextCalculus.OWLFrontend.SROIQGeneralReference \
        ContextCalculus.OWLFrontend.GeneralNominalRows \
        ContextCalculus.SRIQN.ModelGuidedLoopFree \
        ContextCalculus.SRIQN.SelfLoopFree \
        ContextCalculus.SRIQN.GeneralLoopFreeProcedure \
        ContextCalculus.SRIQN.GeneralLoopFreeExamples \
        ContextCalculus.SRIQN.GeneralLoopFreeDataParts \
        ContextCalculus.OWLFrontend.GeneralSelfReference \
        ContextCalculus.OWLFrontend.GeneralSelfRows \
        ContextCalculus.OWL.Datatypes.StringRefinementLength \
        ContextCalculus.OWL.Datatypes.StringRefinementLengthTests \
        ContextCalculus.OWL.Datatypes.StringTokenScanner \
        ContextCalculus.OWL.Datatypes.StringLanguageScanner \
        ContextCalculus.OWL.Datatypes.StringUnicodeCounts \
        ContextCalculus.OWL.Datatypes.StringLengthCounters \
        ContextCalculus.OWL.Datatypes.StringSimpleLengthCounters \
        ContextCalculus.OWL.Datatypes.StringProfileCounts \
        ContextCalculus.OWL.Datatypes.StringLengthCells \
        ContextCalculus.OWL.Datatypes.StringLengthCounterTests \
        ContextCalculus.SRIQN.GeneralNominalHintFast \
        ContextCalculus.OWL.Datatypes.OracleStringLengthTests \
        ContextCalculus.SROIQ.ChainNominalWithListing \
        ContextCalculus.SROIQ.ChainSelfWithListing \
        ContextCalculus.SROIQ.RankedNominalChain \
        ContextCalculus.OWLFrontend.RankedGeneralReference \
        ContextCalculus.OWLFrontend.RankedGeneralSelfReference \
        ContextCalculus.OWLFrontend.RankedGeneralFallback \
        ContextCalculus.OWLFrontend.RankedGeneralTests \
        ContextCalculus.OWLFrontend.GeneralPublication \
        ContextCalculus.OWL.Datatypes.WeightedArrayDP \
        ContextCalculus.OWL.Datatypes.WeightedArrayDPTests \
        ContextCalculus.OWL.Datatypes.FiniteDFACount \
        ContextCalculus.OWL.Datatypes.FiniteDFACardinality \
        ContextCalculus.OWL.Datatypes.FiniteDFAWeighted \
        ContextCalculus.OWL.Datatypes.FiniteDFACountTests \
        ContextCalculus.OWL.Datatypes.ValueLengthCells \
        ContextCalculus.OWL.Datatypes.ValueLengthCellsTests \
        ContextCalculus.SROIQ.ReflexiveRoleCollapse \
        ContextCalculus.SROIQ.ReflexiveRoleLanguage \
        ContextCalculus.SROIQ.FiniteAutomatonEncoding \
        ContextCalculus.SROIQ.RoleGrammarCongruence \
        ContextCalculus.SROIQ.ReflexiveAutomatonEncoding \
        ContextCalculus.OWLFrontend.GeneralRuleQueries \
        ContextCalculus.OWLFrontend.RuleReservedRoles \
        ContextCalculus.OWLFrontend.GeneralRuleTypedQueries \
        ContextCalculus.OWLFrontend.GeneralRulePublication \
        ContextCalculus.SROIQ.FiniteEpsilonCompiler \
        ContextCalculus.SROIQ.ListedRoleAutomaton \
        ContextCalculus.SROIQ.RoleEquivalenceNormalize \
        ContextCalculus.SROIQ.RoleGrammarSubstitution \
        ContextCalculus.SROIQ.RoleEquivalenceLanguage \
        ContextCalculus.SROIQ.StrongRoleCompiler \
        ContextCalculus.SROIQ.FiniteRoleCompilerTests \
        ContextCalculus.SRIQD.SharedDataProcedure \
        ContextCalculus.SRIQD.SharedDataABox \
        ContextCalculus.OWLFrontend.GeneralQueryPublication \
        ContextCalculus.OWLFrontend.GeneralQueryBatchPublication \
        ContextCalculus.SROIQ.FiniteAutomatonNumeric \
        ContextCalculus.SROIQ.StrongRoleNumeric \
        ContextCalculus.SROIQ.StrongRoleNominal \
        ContextCalculus.SROIQ.StrongRoleSelf \
        ContextCalculus.OWLFrontend.StrongGeneralReference \
        ContextCalculus.OWLFrontend.StrongGeneralSelfReference \
        ContextCalculus.OWLFrontend.StrongGeneralFallback \
        ContextCalculus.OWLFrontend.StrongGeneralTests \
        ContextCalculus.SRIQN.PrunedTypes \
        ContextCalculus.SRIQN.PrunedTypesTests \
        ContextCalculus.SRIQN.LazyCoreCheck \
        ContextCalculus.SRIQN.LazyCoreCheckTests \
        ContextCalculus.SRIQN.LazyCoreLoopFree \
        ContextCalculus.SRIQN.LazyCoreLoopFreeTests \
        ContextCalculus.SRIQN.GeneralSearchFast \
        ContextCalculus.SRIQN.GeneralLoopFreeSearchFast \
        ContextCalculus.SRIQN.C2aLoopFreeBound \
        ContextCalculus.SRIQN.C2aLoopFreeSearch \
        ContextCalculus.SRIQN.C2aLoopFreeSearchTests \
        ContextCalculus.SROIQ.FiniteEpsilonReverse \
        ContextCalculus.SROIQ.LeftLinearRoleCompiler \
        ContextCalculus.SROIQ.LeftLinearRoleTests \
        ContextCalculus.SROIQ.StrongRoleScope \
        ContextCalculus.SRIQN.SupportedConcepts \
        ContextCalculus.SRIQN.NominalPartition \
        ContextCalculus.SRIQN.NominalCoreTypes \
        ContextCalculus.SRIQN.NominalFamilySearch \
        ContextCalculus.SRIQN.C2aNominalCoreSearch \
        ContextCalculus.SRIQN.C2aLoopFreeNominalCore \
        ContextCalculus.SRIQN.SupportedConceptsTests \
        ContextCalculus.SRIQN.NominalPartitionTests \
        ContextCalculus.SRIQN.NominalCoreTypesTests \
        ContextCalculus.SRIQN.NominalFamilySearchTests \
        ContextCalculus.SRIQN.BidirectionalTypes \
        ContextCalculus.SRIQN.BidirectionalTypesTests \
        ContextCalculus.SRIQN.NominalFactSemantics \
        ContextCalculus.SRIQN.NominalFactClosure \
        ContextCalculus.SRIQN.NominalFactClosureTests \
        ContextCalculus.SRIQN.NominalFactAugment \
        ContextCalculus.SRIQN.NominalFactAugmentTests \
        ContextCalculus.SRIQN.NominalFactPreprocess \
        ContextCalculus.SRIQN.NominalFactPreprocessTests \
        ContextCalculus.OWL.Datatypes.FinitePatternAutomaton \
        ContextCalculus.OWL.Datatypes.FinitePatternSyntax \
        ContextCalculus.OWL.Datatypes.FinitePatternCardinality \
        ContextCalculus.OWL.Datatypes.FinitePatternTests \
        ContextCalculus.OWL.Datatypes.PatternCharacterPartition \
        ContextCalculus.OWL.Datatypes.DescendingDFA \
        ContextCalculus.OWL.Datatypes.FiniteTransitionTable \
        ContextCalculus.OWL.Datatypes.WeightedCountWindow \
        ContextCalculus.OWL.Datatypes.FinitePatternWeighted \
        ContextCalculus.OWL.Datatypes.FinitePatternCountAPI \
        ContextCalculus.OWL.Datatypes.FinitePatternWeightedTests \
        ContextCalculus.OWL.Datatypes.ValueLengthSemantics \
        ContextCalculus.OWL.Datatypes.ValueLengthLiteralBridge \
        ContextCalculus.OWL.Datatypes.ValueLengthLiteralBridgeTests \
        ContextCalculus.OWL.Datatypes.ValueLengthBands \
        ContextCalculus.OWL.Datatypes.ValueFacetCells \
        ContextCalculus.OWL.Datatypes.OracleValueLengthTests \
        ContextCalculus.SROIQ.CFGRoleAlphabet \
        ContextCalculus.SROIQ.CFGRelationalSemantics \
        ContextCalculus.SROIQ.CFGRoleOrder \
        ContextCalculus.SROIQ.CFGRoleEncoding \
        ContextCalculus.SROIQ.CFGConsistencyReduction \
        ContextCalculus.SROIQ.CFGGrammarPair \
        ContextCalculus.SROIQ.CFGOWLSource \
        ContextCalculus.SROIQ.CFGSourceAdmission \
        ContextCalculus.SROIQ.CFGReductionTests \
        ContextCalculus.SROIQ.CFGRegularTransport \
        ContextCalculus.SROIQ.CFGNormalizerProvenance \
        ContextCalculus.SROIQ.CFGNormalizerDecoder \
        ContextCalculus.SROIQ.CFGNormalizerSource \
        ContextCalculus.SROIQ.CFGNormalizerData \
        ContextCalculus.SROIQ.CFGNormalizerTranslation \
        ContextCalculus.SROIQ.CFGNormalizerCoverage \
        ContextCalculus.SROIQ.CFGNormalizerRegularity \
        ContextCalculus.OWL.FreshIndividual \
        ContextCalculus.OWLFrontend.FreshIndividualTop \
        ContextCalculus.OWLFrontend.FreshIndividualTopTests \
        ContextCalculus.OWL.Datatypes.FiniteDFABoolean \
        ContextCalculus.OWL.Datatypes.FiniteDFAStringValues \
        ContextCalculus.OWL.Datatypes.FinitePatternCells \
        ContextCalculus.OWL.Datatypes.FinitePatternMembershipCells \
        ContextCalculus.OWL.Datatypes.FinitePatternMembershipTests \
        ContextCalculus.OWLFrontend.QueryReductions \
        ContextCalculus.OWLFrontend.GeneralQueryDecision \
        ContextCalculus.SRIQD.DataSubjectProjection \
        ContextCalculus.SRIQN.NominalFactShared \
        ContextCalculus.SRIQN.NominalFactRoleClosure \
        ContextCalculus.SRIQN.NominalFactSharedSearch \
        ContextCalculus.SRIQN.ProjectedDataReduction \
        ContextCalculus.SRIQN.ProjectedDataRuntime \
        ContextCalculus.SRIQN.ProjectedDataReductionTests \
        ContextCalculus.OWL.Datatypes.FinitePatternReading \
        ContextCalculus.OWL.Datatypes.FinitePatternFacetAdapter \
        ContextCalculus.OWL.Datatypes.FinitePatternCellRefinement \
        ContextCalculus.OWL.Datatypes.FinitePatternReadingTests \
        ContextCalculus.OWLFrontend.FreshRoleQueries \
        ContextCalculus.OWLFrontend.FreshRoleQueriesTests \
        ContextCalculus.OWL.Datatypes.StringCharacterPartition \
        ContextCalculus.OWL.Datatypes.StringPatternPartition \
        ContextCalculus.OWL.Datatypes.StringKindAutomata \
        ContextCalculus.OWL.Datatypes.FiniteDFABoundedValues \
        ContextCalculus.OWL.Datatypes.FinitePatternLengthBound \
        ContextCalculus.OWL.Datatypes.StringProfilePatternCells \
        ContextCalculus.OWL.Datatypes.StringProfilePatternTests \
        km-owl-general-query-publication \
        km-owl-general-query-batch-publication \
        km-general-rule-query-tests \
        km-owl-general-rule-publication \
        km-owl-general-publication \
        km-general-nominal-tests \
        km-general-loop-free-tests \
        km-automatic-routing-check \
        km-owl-finite-model-check \
        km-owl-finite-cover-reference \
        km-owl-finite-cover-publication \
        km-el-reference \
        km-owl-reference 2>&1 | tee "$surface_log"
)

if grep -q 'sorryAx' "$surface_log"; then
    echo "routing certification surface depends on an admitted theorem" >&2
    exit 1
fi

(
    cd "$lean_root"
    LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" \
        lake env lean -j1 -s65536 AuditProjectAxioms.lean \
        2>&1 | tee "$artifact_root/project-axiom-audit.log"
)

for theorem in \
    SRIQD.Proc.DataProjection.dataSat_projection \
    SRIQD.Proc.DataProjection.models_reduce_eq_old \
    SRIQN.NominalFacts.stepCached_eq \
    SRIQN.NominalFacts.prepareCached_eq \
    SRIQN.NominalFacts.roleEnabled_sound \
    SRIQN.NominalFacts.models_prepareRolesWith \
    SRIQN.NominalFacts.loopFreeConsistent_prepareRoles \
    SRIQN.Proc.consistentGeneralNShared_eq \
    SRIQN.Proc.consistentLoopFreeGeneralNShared_eq \
    SRIQN.Proc.consistentGeneralNWithRoles_eq \
    SRIQN.Proc.consistentLoopFreeGeneralNWithRoles_eq \
    SRIQN.Proc.DataProjection.models_reduce_iff \
    SRIQN.Proc.DataProjection.loopFree_reduce_iff \
    SRIQN.Proc.consistentGeneralDNSProjected_eq \
    SRIQN.Proc.consistentLoopFreeGeneralDProjected_eq \
    SRIQN.consistentPartsGeneralNProjected_eq \
    SRIQN.consistentPartsLoopFreeGeneralNProjected_eq \
    SRIQN.consistentPartsGeneralN_eq_projected \
    SRIQN.consistentPartsLoopFreeGeneralN_eq_projected \
    OWL.Datatypes.XSDPattern.SourceReading.parseBranches_iff \
    OWL.Datatypes.XSDPattern.SourceReading.admitted_iff \
    OWL.Datatypes.XSDPattern.SourceReading.Matches_of_parse \
    OWL.Datatypes.XSDPattern.SourceReading.reading_of_parse \
    OWL.Datatypes.XSDPattern.SourceReading.reading_unsupported \
    OWL.Datatypes.XSDPattern.SourceReading.parseRequirements_admitted \
    OWL.Datatypes.XSDPattern.SourceReading.parseRequirements_meaning \
    OWL.Datatypes.XSDPattern.SourceReading.rejected_requirement \
    OWL.Datatypes.XSDPattern.SourceReading.map_pattern_of_parse \
    OWL.Datatypes.XSDPattern.SourceReading.fiber_cover \
    OWL.Datatypes.XSDPattern.SourceReading.fiber_disjoint \
    OWL.Datatypes.XSDPattern.SourceReading.strRSize_correct \
    OWL.Datatypes.XSDPattern.SourceReading.facet_on_fiber \
    OWL.Datatypes.XSDPattern.SourceReading.strRSize_rejected \
    OWL.Datatypes.XSDPattern.SourceReading.strRSize_result \
    OWLFrontend.GeneralQueryDecision.decide_eq_ok_iff \
    OWLFrontend.GeneralQueryDecision.decide_accepts \
    OWLFrontend.GeneralQueryDecision.decide_sound \
    OWLFrontend.GeneralQueryDecision.decide_exists_iff_admitted \
    OWLFrontend.GeneralQueryDecision.decide_result_iff \
    OWLFrontend.GeneralQueryDecision.decide_parse_refusal \
    OWLFrontend.GeneralQueryDecision.decide_admission_refusal \
    OWLFrontend.FreshRoleQueries.ext_valueClass \
    OWLFrontend.FreshRoleQueries.ext_inclusionClass \
    OWLFrontend.FreshRoleQueries.singleton_role_axiom \
    OWLFrontend.FreshRoleQueries.inclusion_iff_fresh_type \
    OWLFrontend.FreshRoleQueries.checked_inclusion \
    OWLFrontend.FreshRoleQueries.Tests.distinct_names_are_necessary \
    OWL.Datatypes.StringRefinement.CharacterPartition.classify_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.weights_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.letterWeights_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.patternLetter_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.cumulativeMachine_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.profileMachine_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.cumulativeMachine_kindSem \
    OWL.Datatypes.StringRefinement.CharacterPartition.xmlMachine_kindSem \
    OWL.Datatypes.FiniteDFA.Machine.boundedSizeWithout_correct \
    OWL.Datatypes.FiniteDFA.Machine.boundedSizeWithout_eq \
    OWL.Datatypes.FiniteDFA.Machine.boundedValueSize_eq \
    OWL.Datatypes.XSDPattern.CellCompiler.finiteBound_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.compileProfile_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.profileSize_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.profileSize_fixed \
    OWL.Datatypes.StringRefinement.CharacterPartition.parsedProfileSize_correct \
    OWL.Datatypes.StringRefinement.CharacterPartition.profileSize_eq \
    OWL.Datatypes.FiniteDFA.Machine.test_combine \
    OWL.Datatypes.FiniteDFA.Machine.test_lengths \
    OWL.Datatypes.FiniteDFA.Machine.sizeWithout_correct \
    OWL.Datatypes.FiniteDFA.Machine.valueSize_correct \
    OWL.Datatypes.XSDPattern.CellCompiler.pattern_correct \
    OWL.Datatypes.XSDPattern.CellCompiler.compile_correct \
    OWL.Datatypes.XSDPattern.CellCompiler.size_correct \
    OWL.Datatypes.XSDPattern.CellCompiler.membershipCell_correct \
    OWL.Datatypes.XSDPattern.CellCompiler.membershipSize_correct \
    OWL.Datatypes.XSDPattern.CellCompiler.parseRequirements_supported \
    OWL.Datatypes.XSDPattern.CellCompiler.saturated_lengths \
    OWL.Datatypes.XSDPattern.CellCompiler.parsedSize_correct \
    OWLFrontend.QueryReductions.data_assertion_iff \
    OWLFrontend.QueryReductions.negative_data_assertion_iff \
    OWLFrontend.QueryReductions.subclass_iff_top \
    OWLFrontend.QueryReductions.subclass_iff_fresh_type \
    OWLFrontend.QueryReductions.checked_data_assertion \
    OWLFrontend.QueryReductions.checked_negative_data_assertion \
    OWLFrontend.QueryReductions.checked_subclass \
    OWL.FreshIndividual.ext_reassign \
    OWL.FreshIndividual.sat_reassign \
    OWL.FreshIndividual.rule_reassign \
    OWL.FreshIndividual.modelR_reassign \
    OWLFrontend.FreshIndividualTop.entails_type_iff_top \
    OWLFrontend.FreshIndividualTop.entails_named_type_iff_top \
    OWLFrontend.FreshIndividualTop.ordinary_entails_type_iff_top \
    OWLFrontend.FreshIndividualTop.typedQuery_top_sound \
    OWLFrontend.FreshIndividualTop.typedQuery_top_false_iff \
    OWLFrontend.FreshIndividualTop.complete_top_bits \
    OWLFrontend.FreshIndividualTop.checked_classification_top_bits \
    OWLFrontend.FreshIndividualTop.checked_top_claim \
    OWLFrontend.FreshIndividualTop.entails_top_iff_equivalent \
    OWLFrontend.FreshIndividualTop.Tests.source_freshness_is_necessary \
    OWLFrontend.FreshIndividualTop.Tests.expression_freshness_is_necessary \
    OWLFrontend.FreshIndividualTop.Tests.empty_named_rule_does_not_entail_top \
    OWLFrontend.FreshIndividualTop.Tests.declaring_probe_changes_rule_scope \
    IncrementalHornActivation.derives_bounded \
    IncrementalHornActivation.transfer_inactive_removed \
    IncrementalHornActivation.inactive_delta_preserves_closure \
    IncrementalHornActivation.entails_iff_derives \
    IncrementalHornActivation.inactive_delta_preserves_entailment \
    IncrementalDeletionSupport.proof_sound \
    IncrementalDeletionSupport.satisfies_after_deletion \
    IncrementalDeletionSupport.consistency_after_deletion \
    IncrementalDeletionSupport.rederived_deletion_row \
    IncrementalDeletionSupport.query_sat_after_deletion \
    IncrementalDeletionSupport.query_unsat_from_proof \
    IncrementalDeletionSupport.rederived_query_satisfiability \
    IncrementalModuleReuse.module_entails \
    IncrementalModuleReuse.unaffected_query \
    IncrementalModuleReuse.sandwich_query \
    IncrementalModuleReuse.deletion_no_new_consequence \
    IncrementalModuleReuse.inconsistent_superset \
    IncrementalVerifiedSupport.verified_support_publication \
    IncrementalVerifiedSupport.retained_support_publication \
    IncrementalGlobalTold.reflexive_sound \
    IncrementalGlobalTold.global_class_sound \
    IncrementalGlobalTold.told_theory_model \
    IncrementalGlobalTold.told_global_sound \
    IncrementalGlobalTold.deletion_row_exact \
    IncrementalGlobalTold.deletion_consistent \
    IncrementalGlobalTold.deletion_satisfiable \
    IncrementalModuleReuse.module_inconsistent \
    IncrementalModuleReuse.merged_publication_exact \
    IncrementalModuleReuse.common_module_query \
    IncrementalModuleReuse.mixed_publication_exact \
    IncrementalModuleReuse.module_has_model \
    IncrementalModuleReuse.common_module_consistency \
    IncrementalModuleReuse.entailsC_iff_sroiq \
    IncrementalModuleReuse.full_module_entails_iff \
    IncrementalModuleReuse.full_module_outside \
    IncrementalModuleReuse.full_module_named_query \
    IncrementalModuleReuse.common_full_module_named_query \
    IncrementalModuleReuse.full_module_named_sandwich \
    IncrementalModuleReuse.mixed_named_publication_exact \
    IncrementalModuleReuse.locality_sound \
    IncrementalModuleReuse.axiom_local_sound \
    IncrementalModuleReuse.eval_mask_agree \
    IncrementalModuleReuse.sat_mask_agree \
    IncrementalModuleReuse.local_of_nonLocal \
    IncrementalModuleReuse.isModule_of_closed \
    IncrementalModuleReuse.tbox_entails_iff \
    IncrementalModuleReuse.localityN_sound \
    IncrementalModuleReuse.nominal_module_entails_iff \
    IncrementalModuleReuse.nominal_module_outside \
    IncrementalModuleReuse.nominal_unaffected_query \
    IncrementalModuleReuse.nominal_module_from_envelope \
    IncrementalModuleReuse.nominal_module_named_query \
    IncrementalModuleReuse.common_nominal_module_named_query \
    IncrementalDataModuleReuse.joinData_sat \
    IncrementalDataModuleReuse.module_from_envelope \
    IncrementalDataModuleReuse.module_join_models \
    IncrementalDataModuleReuse.module_entails_iff \
    IncrementalDataModuleReuse.module_outside \
    IncrementalDataModuleReuse.module_named_query \
    IncrementalDataModuleReuse.common_named_query \
    IncrementalDataModuleReuse.common_unsat_query \
    IncrementalDataModuleReuse.mixed_named_publication_exact \
    IncrementalDataModuleReuse.mixed_unsat_publication_exact \
    IncrementalUnionConsistency.union_model_of_old_model \
    IncrementalUnionConsistency.object_union_consistent \
    IncrementalUnionConsistency.object_new_consistent \
    IncrementalUnionConsistency.object_affected_module_from_union \
    IncrementalUnionConsistency.object_affected_named_query \
    IncrementalUnionConsistency.object_affected_unsat_query \
    IncrementalDataConsistency.data_insig_of_occurs \
    IncrementalDataConsistency.satData_mask_agree \
    IncrementalDataConsistency.data_locality_sound \
    IncrementalDataConsistency.satAug_mask_agree \
    IncrementalDataConsistency.augmented_locality_sound \
    IncrementalDataConsistency.augmented_isModule_of_closed \
    IncrementalDataConsistency.augmented_union_consistent \
    IncrementalDataConsistency.augmented_new_consistent \
    IncrementalDataConsistency.augmented_affected_module_from_union \
    IncrementalDataConsistency.augmented_affected_named_query \
    IncrementalDataConsistency.augmented_affected_unsat_query \
    IncrementalDataCardinality.satCard_mask_agree \
    IncrementalDataCardinality.card_locality_sound \
    IncrementalDataCardinality.extended_isModule_of_closed \
    IncrementalDataCardinality.extended_union_consistent \
    IncrementalDataCardinality.extended_new_consistent \
    IncrementalDataCardinality.owner_absent_of_omitted \
    IncrementalDataCardinality.joinData_mask_sat \
    IncrementalDataCardinality.equivalentData_iff_subproperties \
    IncrementalDataCardinality.equivalentData_join_sat \
    IncrementalDataCardinality.module_from_envelope \
    IncrementalDataCardinality.module_join_models \
    IncrementalDataCardinality.module_entails_iff \
    IncrementalDataCardinality.module_outside \
    IncrementalDataCardinality.common_named_query \
    IncrementalDataCardinality.common_unsat_query \
    IncrementalDataCardinality.mixed_named_publication_exact \
    IncrementalDataCardinality.mixed_unsat_publication_exact \
    IncrementalDataCardinality.extended_affected_module_from_union \
    IncrementalDataCardinality.extended_affected_named_query \
    IncrementalDataCardinality.extended_affected_unsat_query \
    IncrementalModuleReuse.positiveSingleton_role \
    IncrementalModuleReuse.positiveSingleton_concept \
    IncrementalModuleReuse.positiveSingleton_axiom \
    IncrementalModuleReuse.positive_source_has_model \
    IncrementalModuleReuse.positiveRole_noTop \
    IncrementalModuleReuse.positiveConcept_plain \
    IncrementalModuleReuse.positiveAxiom_split \
    IncrementalModuleReuse.positive_tbox_named_query \
    IncrementalModuleReuse.told_sound \
    IncrementalModuleReuse.told_row_exact \
    IncrementalSourceLocality.eval_mask \
    IncrementalSourceLocality.transfer_model \
    IncrementalSourceLocality.inactive_delta_preserves_subsumptions \
    IncrementalSourceLocality.inactive_delta_preserves_query_satisfiability \
    IncrementalSourceLocality.mask_preserves_domain \
    IncrementalSourceLocality.mask_preserves_range \
    IncrementalSourceLocality.inactive_delta_preserves_subsumptions_with_background \
    ABoxBooleanInclusion.union_operand_included \
    ABoxBooleanInclusion.intersection_operand_included \
    ABoxBooleanInclusion.equivalence_directions \
    ABoxBooleanInclusion.inclusion_transitive \
    ABoxBooleanInclusion.asserted_disjoint_clash \
    ABoxBooleanInclusion.inconsistent_subset \
    EndpointTransitivity.reach_transitive \
    EndpointTransitivity.domain_preserved \
    EndpointTransitivity.range_preserved \
    EndpointTransitivity.transitive_model_extension \
    EndpointTransitivity.reach_inclusion \
    EndpointTransitivity.reach_inverse_inclusion \
    EndpointTransitivity.selective_inclusion \
    EndpointTransitivity.selective_inverse_inclusion \
    EndpointTransitivity.recognition_reaches \
    EndpointTransitivity.guarded_consumer_preserved \
    EndpointTransitivity.recognition_extension \
    EndpointTransitivity.left_reach_absorption \
    EndpointTransitivity.left_absorption_reach_target \
    EndpointTransitivity.left_absorption_both_reach \
    EndpointTransitivity.selective_left_absorption \
    NativeCardinalityNormalization.minimum_definition_extension_iff \
    NativeCardinalityNormalization.maximum_definition_extension_iff \
    DLSafeAtomicTaxonomyExtension.boolean_query_projection_exact \
    DLSafeAtomicTaxonomyExtension.guarded_named_rules_preserved \
    DLSafeAtomicTaxonomyExtension.role_chain_preserved \
    TaxonomyGraphSerialization.reach_trans \
    TaxonomyGraphSerialization.replace_edges \
    TaxonomyGraphSerialization.omit_self_edges \
    TaxonomyGraphSerialization.map_reach \
    TaxonomyGraphSerialization.graph_encoding_same_closure \
    DLSafeRuleJoinOrdering.reject_false_premise \
    DLSafeRuleJoinOrdering.accept_true_head \
    DLSafeRuleJoinOrdering.class_domain_restriction \
    DLSafeGroundRuleNormalization.ground_atom_exact \
    DLSafeGroundRuleNormalization.grounded_rule_exact \
    DLSafeGroundRuleNormalization.ground_family_extension_iff \
    InverseRoleChainNormalization.theory_consequences_preserved \
    InverseRoleChainNormalization.centered_binary_chain \
    InverseRoleChainNormalization.reciprocal_bridges_preserve_transitivity \
    SQWRLClassificationProjection.models_preserved \
    DLSafeEmptyNamedDomain.guarded_rule_vacuous \
    DLSafeEmptyNamedDomain.theory_models_preserved \
    DLSafeEmptyNamedDomain.rule_family_models_preserved \
    SQWRLClassificationProjection.consequences_preserved \
    SQWRLClassificationProjection.mixed_rule_preserved \
    SourceBoundWorker.erase_soundAt \
    SourceBoundWorker.liftTranslation \
    SourceBoundWorker.liftTranslation_completeAt \
    WirePublication.check_sound \
    WireJointNativeABoxClassification.check_sound \
    models_encode_iff \
    models_encodeResidual_iff \
    commonResidualEntails_iff_raw \
    models_encodeNormalOntology_modelOfNormalAndRaw \
    commonCombinedEntails_iff_elcSource \
    commonMappedCombinedEntails_iff_finite \
    finiteELCSourceEntails_iff_publicationSource \
    WireCertificate.check_common_source_sound \
    WireCertificate.check_common_routing_source_sound \
    elcWireEntails_iff \
    elcBit_exact \
    elcAnswer_correct \
    elcCheck_correct \
    elcAccept_sound \
    ELCExecution.worker_soundAt \
    finTaxonomyAnswer_correct \
    finBooleanAnswer_correct \
    directHTAnswer_correct \
    directHTCheck_correct \
    directHTAccept_sound \
    DirectHTExecution.worker_soundAt \
    mixedHTAnswer_correct \
    mixedHTCheck_correct \
    mixedHTAccept_sound \
    MixedHTExecution.worker_soundAt \
    bundleHTAnswer_correct \
    bundleHTCheck_correct \
    bundleHTAccept_sound \
    BundleHTExecution.worker_soundAt \
    exactCardinalityBit_exact \
    directCardinalityHTAnswer_correct \
    directCardinalityHTCheck_correct \
    directCardinalityHTAccept_sound \
    DirectCardinalityHTExecution.worker_soundAt \
    mixedCardinalityHTAnswer_correct \
    mixedCardinalityHTCheck_correct \
    mixedCardinalityHTAccept_sound \
    MixedCardinalityHTExecution.worker_soundAt \
    bundleCardinalityHTAnswer_correct \
    bundleCardinalityHTCheck_correct \
    bundleCardinalityHTAccept_sound \
    BundleCardinalityHTExecution.worker_soundAt \
    htAccept_sound \
    HTExecution.worker_soundAt \
    kmExactAccept_sound \
    KMExactExecution.worker_soundAt \
    requestedExactAccept_sound \
    KMRequestedExecution.worker_soundAt \
    KMRequestedExecution.certifiedProcedure \
    ConcreteSupervisor.certified \
    ConcreteSupervisor.sound_and_complete \
    ConcreteSupervisor.profile_independent_sound \
    IncrementalRevisionPublication.exact \
    CheckedCell.answer_iff_entails \
    CheckedCell.entailed \
    CheckedCell.notEntailed \
    entails_mono \
    CertifiedExplanation.entails \
    CertifiedExplanation.oneDeletionMinimal \
    CertifiedExplanation.subsetMinimal \
    CheckedGlobal.inconsistent \
    CheckedGlobal.satisfiable \
    satisfiable_of_included \
    CertifiedInconsistencyExplanation.inconsistent \
    CertifiedInconsistencyExplanation.subsetMinimal \
    singleClass_of_oneClass \
    conflicting_rows_decline \
    singleClass_map_of_injective \
    atomicSatisfiable_of_singleClass \
    atomicSatisfiable_iff_classes \
    nativeAtomic_models \
    nativeAtomic_fullSatisfiable \
    nativeAtomic_taxonomy_exact \
    publish_frontend_false \
    publish_frontend_clash \
    publish_consistent_iff \
    direct_disjoint_assertions_inconsistent \
    entailsSub_encode_iff \
    WireDirectCommonSource.check_sound \
    WireDirectTaxonomyPublication.check_sound \
    directHTCheck_common_routing_source_sound \
    WireMixedTaxonomyPublication.check_sound \
    mixedHTCheck_common_routing_source_sound \
    WireBundleTaxonomyPublication.check_sound \
    bundleHTCheck_common_routing_source_sound \
    entailsSub_mixed_encode_iff \
    WireMixedCommonSource.check_sound \
    entailsSub_bundles_encode_iff \
    WireBundleCommonSource.check_sound \
    models_minimumClauses_iff \
    valid_maximumClause_iff \
    models_pairClauses_iff \
    models_cardinalityClauses_fixed_iff \
    models_cardinalityClauses_implies_projected \
    projected_implies_exists_cardinalityClauses_model \
    entailsSub_cardinalityClauses_iff \
    modelsProjectedDefs_map_natInterp \
    modelsProjectedDefs_map_finInterp \
    WireDirectCardinalityCommonSource.check_sound \
    directCardinalityHTCheck_common_routing_source_sound \
    valid_shiftClauseFunctions_iff \
    models_shiftOntologyFunctions_iff \
    functionView_mergedModel \
    WireMixedCardinalityCommonSource.check_sound \
    mixedCardinalityHTCheck_common_routing_source_sound \
    WireBundleCardinalityCommonSource.check_sound \
    bundleCardinalityHTCheck_common_routing_source_sound \
    cbCheck_common_routing_source_sound \
    cbAccept_sound \
    CBExecution.worker_soundAt \
    WireHTCommonSource.check_sound \
    Source.entailsSub_iff_target \
    CardinalitySource.entailsSub_iff_target \
    AutomaticRouter.sound_and_complete \
    WireSelection.check_sound \
    automatic_specialist_decline_has_coverage \
    CertifiedSupervisor.sound_and_complete \
    NativeABox.models_of_homomorphism \
    NativeABox.fullSatisfiable_of_homomorphism \
    NativeABox.entailsSubWith_of_homomorphism \
    NativeABox.unsatisfiableConceptWith_of_homomorphism \
    NativeABox.entailsSubWith_iff_of_sandwich \
    NativeABox.unsatisfiableConceptWith_iff_of_sandwich \
    NativeABox.unsatisfiableConceptWith_iff_of_modelAmalgamationFor \
    NativeABox.entailsSubWith_iff_of_quotient \
    NativeABox.unsatisfiableConceptWith_iff_of_quotient \
    KMSupervisorInstance.kmSupervisor_sound \
    KMSupervisorInstance.kmSupervisor_complete_on_EL \
    KMSupervisorInstance.kmSupervisor_sound_and_complete_on_EL \
    KMSupervisorInstance.kmSupervisor_complete_on_ALC \
    KMSupervisorInstance.kmSupervisor_sound_and_complete_on_ALC \
    KMSupervisorInstance.kmSupervisor_complete_on_EL_or_ALC \
    KMConcreteWorkerAdapters.elReferenceExecution_completeAt \
    KMConcreteWorkerAdapters.elReferenceAccept_sound \
    KMConcreteWorkerAdapters.alcReferenceExecution_completeAt \
    KMConcreteWorkerAdapters.alcReferenceAccept_sound \
    SparseTaxonomy.sparseReferenceAnswer_dense \
    SparseTaxonomy.ofMatrix_dense \
    SparseTaxonomy.sparseElReference_agrees \
    SparseTaxonomy.sparseAlcReference_agrees \
    SparseTaxonomy.sparseElReference_correct \
    SparseTaxonomy.sparseAlcReference_correct \
    SparseTaxonomy.sparseElReference_complete \
    ELReference.referenceBit_exact \
    ELCommonSourceRecognizer.recognizeEL_entails_iff \
    ALCReference.alcBit_exact \
    ALCCommonSourceRecognizer.recognizeALC_entails_iff \
    ELCommonSourceRecognizer.parseSource_eq_parseSourceTR \
    ELCommonSourceRecognizer.maxNatList_eq_maxNatListTR \
    ELCommonSourceRecognizer.compileDirect_eq_compileDirectTR \
    ELCommonSourceRecognizer.collectRoleHalves_eq_collectRoleHalvesTR \
    ELCommonSourceRecognizer.collectFillerHalves_eq_collectFillerHalvesTR \
    ELCommonSourceRecognizer.mergeHalvesFuel_eq_mergeHalvesFuelTR \
    ELCommonSourceRecognizer.mergePairs_eq_mergePairsTR \
    ELCommonSourceRecognizer.zipSortedHalves_eq_zipSortedHalvesTR \
    ALCCommonSourceRecognizer.listMax_eq_listMaxTR \
    ALCCommonSourceRecognizer.buildIndexedClauses_eq_buildIndexedClausesTR \
    ALCCommonSourceRecognizer.assignFnNames_eq_assignFnNamesTR \
    OWL.Ontology.mem_classNames \
    OWL.Ontology.classNames_nodup \
    OWL.inconsistent_iff_entailsSub_fresh \
    OWL.unsatisfiable_iff_entailsSub_fresh \
    OWLFrontend.translateEL_correct \
    OWLFrontend.translateEL_isSome \
    OWLFrontend.translateALC_correct \
    OWLFrontend.translateALC_isSome \
    OWLFrontend.owlELReference_sound \
    OWLFrontend.owlALCReference_sound \
    OWLFrontend.owlReference_sound \
    OWLFrontend.owlReference_complete \
    OWLFrontend.owlReadout_exact \
    OWLFrontend.holdsR_of_models \
    OWLFrontend.modelR_of_rulesHintSource \
    OWLFrontend.rulesHintRowAns_sound \
    OWLFrontend.rulesHintRowsB_eq \
    OWLFrontend.rulesHintNonSubC_sound \
    OWLFrontend.rulesHintNonSubsC_sound \
    OWLFrontend.rulesHintNonTypeC_sound \
    OWLFrontend.rulesHintNonTypesC_sound \
    OWLFrontend.FiniteCover.exists_domain_equiv \
    OWLFrontend.FiniteCover.cover_partition_exact \
    OWLFrontend.FiniteCover.model_reduction \
    OWLFrontend.FiniteCover.consistent_iff_finite \
    OWLFrontend.FiniteCover.entailsSubAt_iff_finite \
    OWLFrontend.FiniteCover.entails_iff_finite \
    OWL.Interp.reindex_sat \
    OWL.model_reindex \
    SROIQ.AutomatonClosureObstacle.accepted_regularity \
    SROIQ.AutomatonClosureObstacle.no_closed_list \
    SROIQ.AutomatonClosureObstacle.reachL_not_closed \
    OWLFrontend.model_extension_encRules \
    OWLFrontend.model_extension_rulesOnto \
    OWLFrontend.model_extension_rulesOntoK \
    OWLFrontend.entailsType_rulesOntoK \
    OWLFrontend.owlRulesType_sound \
    OWLFrontend.FiniteCover.FiniteInterpretation.evalAxiom_exact \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkModel_exact \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkModel_sound \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkNonSub_sound \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkNonType_sound \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkNonSub_not_entails \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkNonType_not_entails \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkModel_ofMeaning \
    OWLFrontend.FiniteCover.FiniteInterpretation.checkNonSub_ofMeaning \
    OWLFrontend.FiniteCover.consistent_iff_checked \
    OWLFrontend.FiniteCover.not_entailsSubAt_iff_checked \
    SROIQ.Ranked.Tree.step \
    SROIQ.Ranked.states_spec \
    SROIQ.Ranked.init_total \
    SROIQ.Ranked.closed_total \
    SROIQ.Ranked.rankCheck_iff \
    SROIQ.Ranked.checked_listing \
    SROIQ.Ranked.encode_correct \
    SROIQ.Ranked.Tests.obstacle_no_rank \
    OWLFrontend.FiniteCover.anyFunction_exact \
    OWLFrontend.FiniteCover.anyInterpretation_exact \
    OWLFrontend.FiniteCover.consistentB_exact \
    OWLFrontend.FiniteCover.entailsB_exact \
    OWLFrontend.FiniteCover.decide_consistency_exact \
    OWLFrontend.FiniteCover.decide_entailment_exact \
    OWLFrontend.FiniteCover.signatureB_exact \
    OWLFrontend.FiniteCover.rowB_exact \
    OWLFrontend.FiniteCover.checkPrepared_exact \
    OWLFrontend.FiniteCover.checkPublication_sound \
    OWLFrontend.FiniteCover.checked_inclusion_iff \
    SROIQ.RegularLanguageObstacle.accepted_regularity \
    SROIQ.RegularLanguageObstacle.gen_slice_iff \
    SROIQ.RegularLanguageObstacle.no_finite_dfa \
    SROIQ.RegularLanguageObstacle.language_not_regular \
    SROIQ.RegularLanguageObstacle.accepted_nonregular_language \
    SRIQN.upper_neighbours_bound \
    SRIQN.counted_neighbours_bound \
    SRIQN.counted_promotions_length \
    SRIQN.counted_promotions_card \
    SROIQ.Ranked.synthesis_complete \
    SROIQ.Ranked.synthesisCheck_iff \
    SROIQ.Ranked.synthesized_listing \
    SROIQ.Ranked.synthesized_encode_correct \
    SRIQN.promotionRun_core_bound \
    SRIQN.nominal_promotion_bound \
    SRIQN.promotionRun_nominalIntroduction \
    SRIQN.countedEdge_of_witness \
    SRIQN.ModelGuidedSlots.exists_quiescent \
    SRIQN.ModelGuidedSlots.quiescent_coreLabel_uncounted \
    SRIQN.ModelGuidedSlots.realisation_of_quiescent \
    SRIQN.model_has_bounded_realisation \
    SRIQN.consistentN_iff_bounded_realisation \
    SRIQN.RealisationN.reindex \
    SRIQN.general_nominal_complete \
    OWL.Datatypes.StringRefinement.language_ncname \
    OWL.Datatypes.StringRefinement.signature_profile \
    OWL.Datatypes.StringRefinement.mask_injective \
    OWL.Datatypes.StringRefinement.witness_profile \
    OWL.Datatypes.StringRefinement.witness_xml \
    OWL.Datatypes.StringRefinement.witness_injective \
    OWL.Datatypes.StringRefinement.signature_kindSem \
    OWL.Datatypes.StringRefinement.selected_encard \
    OWL.Datatypes.StringRefinement.selected_list_encard \
    OWL.Datatypes.StringRefinement.fiber_encard \
    SRIQN.geometricAtLeast_iff \
    SRIQN.coreBoundAtLeast_iff \
    SRIQN.Proc.streamSearch_iff \
    SRIQN.Proc.searchGeneralN_iff \
    SRIQN.Proc.consistentGeneralN_iff \
    SRIQN.Proc.cert_complete_general \
    SRIQN.Proc.searchUpTo_c2a \
    SRIQN.GeneralExamples.infiniteChain_no_finite_model \
    SRIQN.GeneralExamples.infiniteChain_accepted \
    SRIQN.GeneralExamples.infiniteChain_has_checked_certificate \
    SRIQN.Proc.consistentGeneralDNS_iffB \
    SRIQN.consistentPartsGeneralN_iff \
    OWLFrontend.sroiqGeneralParts_iff \
    OWLFrontend.owlGeneralNominalCore_sound \
    OWLFrontend.owlGeneralNominalCore_isSome_iff \
    OWLFrontend.owlGeneralNominalConsistent_sound \
    OWLFrontend.owlGeneralNominalConsistent_isSome_iff \
    OWLFrontend.generalNominalAdmittedB_iff \
    OWLFrontend.owlGeneralNominalQuery_sound \
    OWLFrontend.owlGeneralNominalQuery_isSome_iff \
    OWLFrontend.generalNominalQueryAdmittedB_iff \
    SRIQN.loopFree_nominal_complete \
    SRIQN.loopFree_consistent_iff_bounded \
    SRIQN.encSelf_up_loopFree \
    SRIQN.encSelf_down_loopFree \
    SRIQN.consistentDS_iff_encSelf_loopFree \
    SRIQN.Proc.searchLoopFreeGeneralN_iff \
    SRIQN.Proc.checkLoopFreeHint_sound \
    SRIQN.Proc.checkLoopFreeHint_complete \
    SRIQN.Proc.consistentLoopFreeGeneralN_iff \
    SRIQN.GeneralLoopFreeExamples.forcedLoop_constrained_refuses \
    SRIQN.GeneralLoopFreeExamples.infiniteChain_constrained_accepts \
    SRIQN.loopFree_reduceNB \
    SRIQN.Proc.consistentLoopFreeGeneralD_iffB \
    SRIQN.consistentPartsLoopFreeGeneralN_iff \
    OWLFrontend.sroiqGeneralSelfParts_iff \
    OWLFrontend.owlGeneralSelfConsistent_sound \
    OWLFrontend.owlGeneralSelfConsistent_isSome_iff \
    OWLFrontend.generalSelfAdmittedB_iff \
    OWLFrontend.owlGeneralSelfQuery_sound \
    OWLFrontend.owlGeneralSelfQuery_isSome_iff \
    OWLFrontend.generalSelfQueryAdmittedB_iff \
    OWL.Datatypes.StringRefinement.Length.weightedDP_concrete \
    OWL.Datatypes.StringRefinement.Length.unicode_complete \
    OWL.Datatypes.StringRefinement.Length.fixedCell_remove_encard \
    OWL.Datatypes.StringRefinement.Length.fixedCell_remove_card \
    OWL.Datatypes.StringRefinement.Length.fixedCell_layer_card \
    OWL.Datatypes.StringRefinement.Length.Tests.three_letter_even_count \
    OWL.Datatypes.StringRefinement.Length.Token.token_correct \
    OWL.Datatypes.StringRefinement.Length.Token.xml_token_correct \
    OWL.Datatypes.StringRefinement.Length.Language.residual_initial \
    OWL.Datatypes.StringRefinement.Length.Language.language_correct \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.xml_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.normalized_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.start_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.name_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.normalized_nonspace_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.ncstart_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.ncname_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.name_xml \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.alpha_count \
    OWL.Datatypes.StringRefinement.Length.UnicodeCounts.digit_count \
    OWL.Datatypes.StringRefinement.Length.token_weights \
    OWL.Datatypes.StringRefinement.Length.language_weights \
    OWL.Datatypes.StringRefinement.Length.tokenCount_correct \
    OWL.Datatypes.StringRefinement.Length.languageCount_correct \
    OWL.Datatypes.StringRefinement.Length.xml_length_count \
    OWL.Datatypes.StringRefinement.Length.normalized_length_count \
    OWL.Datatypes.StringRefinement.Length.nmtoken_length_count \
    OWL.Datatypes.StringRefinement.Length.name_length_count \
    OWL.Datatypes.StringRefinement.Length.ncname_length_count \
    OWL.Datatypes.StringRefinement.Length.profileCount_correct \
    OWL.Datatypes.StringRefinement.Length.length_one_controls \
    OWL.Datatypes.StringRefinement.Length.tail_encard \
    OWL.Datatypes.StringRefinement.Length.fixed_encard \
    OWL.Datatypes.StringRefinement.Length.Tests.partition_length_two \
    OWL.Datatypes.StringRefinement.Length.Tests.duplicate_literal_points \
    SRIQN.Proc.consistentGeneralDNS_eq_F \
    SRIQN.Proc.consistentLoopFreeGeneralD_eq_F \
    KMOWLReferenceCheck.generalNativeConsSound \
    KMOWLReferenceCheck.generalNativeQuery_sound \
    OWL.Datatypes.length_bound_lt \
    OWL.Datatypes.lengthCellEval_correct \
    OWL.Datatypes.restCell_strR_iff \
    OWL.Datatypes.facet_string_length \
    OWL.Datatypes.cellSpec \
    OWL.Datatypes.evalCell_correct \
    OWL.Datatypes.ext_iff_drEval \
    OWL.Datatypes.oracleSpec_owl \
    SROIQ.Proc.WithListing.consistentN_encChainN \
    SROIQ.Proc.WithListing.entailsSubN_encChainN \
    SROIQ.Proc.WithListing.isALCHOIQ_encChainN \
    SROIQ.Proc.WithListing.consistentDN_encChainDN \
    SROIQ.Proc.WithListing.isSHIQD_encChainDN \
    SROIQ.Proc.WithListing.consistentDS_encChainDN \
    SROIQ.Ranked.admittedB_iff \
    SROIQ.Ranked.encodeN_consistent \
    SROIQ.Ranked.encodeDN_consistent \
    SROIQ.Ranked.encodeDN_self_consistent \
    OWLFrontend.sroiqRankedParts_iff \
    OWLFrontend.owlRankedNominalCore_sound \
    OWLFrontend.owlRankedNominalCore_isSome_iff \
    OWLFrontend.owlRankedNominalConsistent_sound \
    OWLFrontend.owlRankedNominalConsistent_isSome_iff \
    OWLFrontend.rankedNominalAdmittedB_iff \
    OWLFrontend.sroiqRankedSelfParts_iff \
    OWLFrontend.owlRankedSelfConsistent_sound \
    OWLFrontend.owlRankedSelfConsistent_isSome_iff \
    OWLFrontend.rankedSelfAdmittedB_iff \
    OWLFrontend.RankedGeneral.consistent_sound \
    OWLFrontend.RankedGeneral.consistent_preserves_legacy \
    OWLFrontend.RankedGeneral.consistent_isSome_iff \
    OWLFrontend.RankedGeneral.admittedB_iff \
    OWLFrontend.RankedGeneral.query_sound \
    OWLFrontend.RankedGeneral.query_isSome_iff \
    OWLFrontend.RankedGeneral.queryAdmittedB_iff \
    OWLFrontend.GeneralPublication.unsatisfiable_sound \
    OWLFrontend.GeneralPublication.rowCheck_exact \
    OWLFrontend.GeneralPublication.checkPublication_exact \
    OWLFrontend.GeneralPublication.checkPublication_sound \
    OWLFrontend.GeneralPublication.checked_inclusion_iff \
    OWLFrontend.GeneralPublication.checked_unsatisfiable_inclusion \
    OWLFrontend.GeneralPublication.checkPublication_isSome_iff \
    OWLFrontend.GeneralPublication.checkPublication_complete \
    OWLFrontend.GeneralPublication.legacyConsistent_eq \
    OWLFrontend.GeneralPublication.consistent_preserves_legacy \
    KMOWLGeneralPublication.publish_sound \
    KMOWLReferenceCheck.generalNativeAdmitted_iff \
    KMOWLReferenceCheck.generalNativeQueryAdmitted_iff \
    OWL.Datatypes.StringRefinement.Length.weightedDPArray_correct \
    OWL.Datatypes.StringRefinement.Length.weightedDP_eq_array \
    OWL.Datatypes.StringRefinement.Length.tokenArrayRuntime_eq \
    OWL.Datatypes.StringRefinement.Length.languageArrayRuntime_eq \
    OWL.Datatypes.FiniteDFA.finite_encard \
    OWL.Datatypes.FiniteDFA.infiniteB_correct \
    OWL.Datatypes.FiniteDFA.languageSize_correct \
    OWL.Datatypes.FiniteDFA.languageSizeWithout_correct \
    OWL.Datatypes.FiniteDFA.infinite_iff_productiveCycle \
    OWL.Datatypes.FiniteDFA.length_lt_of_no_cycle \
    OWL.Datatypes.FiniteDFA.cycle_iff_bounded_long \
    OWL.Datatypes.FiniteDFA.weightedFixedCount_correct \
    OWL.Datatypes.FiniteDFA.weightedSize_correct \
    OWL.Datatypes.FiniteDFA.weightedSizeWithout_correct \
    OWL.Datatypes.FiniteDFA.Tests.exact_actual_word_cardinality \
    OWL.Datatypes.FiniteDFA.Tests.duplicate_excluded_words \
    OWL.Datatypes.FiniteDFA.Tests.empty_class_weight \
    OWL.Datatypes.ValueLength.bytesOfLength_card \
    OWL.Datatypes.ValueLength.binary_fixed_encard \
    OWL.Datatypes.ValueLength.binary_tail_encard \
    OWL.Datatypes.ValueLength.uri_fixed_encard \
    OWL.Datatypes.ValueLength.uri_tail_encard \
    OWL.Datatypes.ValueLength.Tests.binary_disjoint_dedup \
    OWL.Datatypes.ValueLength.Tests.uri_unicode_points \
    OWL.Datatypes.ValueLength.Tests.decoded_literal_dedup \
    SROIQ.ReflexiveRoleCollapse.models_cycle_iff \
    SROIQ.ReflexiveRoleCollapse.models_replace \
    SROIQ.ReflexiveRoleCollapse.Example.original_not_ranked \
    SROIQ.ReflexiveRoleCollapse.Example.replacement_ranked \
    SROIQ.ReflexiveRoleCollapse.Example.model_equivalence \
    SROIQ.ReflexiveRoleCollapse.models_collapseIf_iff \
    SROIQ.ReflexiveRoleCollapse.entailsSub_collapseIf_iff \
    SROIQ.ReflexiveRoleCollapse.Example.original_no_rank \
    SROIQ.ReflexiveRoleCollapse.Example.rewrite_computes \
    SROIQ.ReflexiveRoleCollapse.Example.rewritten_ranked \
    SROIQ.ReflexiveRoleCollapse.Example.gen_iff_forward \
    SROIQ.ReflexiveRoleCollapse.Example.automaton_exact \
    SROIQ.ReflexiveRoleCollapse.Example.language_regular \
    SROIQ.FiniteAutomaton.encode_isALCHIQ \
    SROIQ.FiniteAutomaton.models_up \
    SROIQ.FiniteAutomaton.down_rt_simple \
    SROIQ.FiniteAutomaton.models_down \
    SROIQ.FiniteAutomaton.model_exists_iff \
    SROIQ.FiniteAutomaton.encode_correct \
    SROIQ.FiniteAutomaton.finite_names \
    SROIQ.FiniteAutomaton.counting_preserved \
    SROIQ.gen_of_chains \
    SROIQ.gen_iff_of_chains \
    SROIQ.ReflexiveAutomatonEncoding.exact_source \
    SROIQ.ReflexiveAutomatonEncoding.encoded_size \
    SROIQ.ReflexiveAutomatonEncoding.encoded_shape \
    SROIQ.ReflexiveAutomatonEncoding.model_exists_iff \
    SROIQ.ReflexiveAutomatonEncoding.subsumption_iff \
    SROIQ.ReflexiveAutomatonEncoding.encoded_entails \
    SROIQ.ReflexiveAutomatonEncoding.encoded_has_model \
    OWLFrontend.GeneralRules.consistent_sound \
    OWLFrontend.GeneralRules.consistent_isSome_iff \
    OWLFrontend.GeneralRules.entails_rulesOntoK \
    OWLFrontend.GeneralRules.query_sound \
    OWLFrontend.GeneralRules.query_isSome_iff \
    OWLFrontend.RuleReservedRoles.reserve_named \
    OWLFrontend.RuleReservedRoles.modelR_reserve \
    OWLFrontend.RuleReservedRoles.extension_encode \
    OWLFrontend.RuleReservedRoles.entails_encode \
    OWLFrontend.GeneralRules.typedSource_entails \
    OWLFrontend.GeneralRules.typedQuery_sound \
    OWLFrontend.GeneralRules.typedQuery_isSome_iff \
    OWLFrontend.GeneralRules.typedQuery_result_iff \
    OWLFrontend.GeneralRulePublication.signatureB_exact \
    OWLFrontend.GeneralRulePublication.unsatisfiable_transport \
    OWLFrontend.GeneralRulePublication.unsatisfiable_sound \
    OWLFrontend.GeneralRulePublication.rowCheck_exact \
    OWLFrontend.GeneralRulePublication.checkPublication_exact \
    OWLFrontend.GeneralRulePublication.checkPublication_sound \
    OWLFrontend.GeneralRulePublication.checked_inclusion_iff \
    OWLFrontend.GeneralRulePublication.checked_unsatisfiable_inclusion \
    OWLFrontend.GeneralRulePublication.checkPublication_isSome_iff \
    OWLFrontend.GeneralRulePublication.checkPublication_complete \
    KMOWLGeneralRulePublication.publish_sound \
    SROIQ.FiniteAutomaton.EpsilonFamily.close_correct \
    SROIQ.FiniteAutomaton.EpsilonFamily.subsets_complete \
    SROIQ.FiniteAutomaton.EpsilonFamily.compile_exact \
    SROIQ.FiniteAutomaton.EpsilonFamily.exact_of_language \
    SROIQ.ListedRoleAutomaton.family_exact \
    SROIQ.ListedRoleAutomaton.synthesized_closed \
    SROIQ.ListedRoleAutomaton.compiled_exact \
    SROIQ.ListedRoleAutomaton.compiled_certificate \
    SROIQ.RoleEquivalenceNormalize.representative_eqv \
    SROIQ.RoleEquivalenceNormalize.representative_eq \
    SROIQ.RoleEquivalenceNormalize.models_normalize_iff \
    SROIQ.RoleEquivalenceNormalize.roleLe_normalize_iff \
    SROIQ.gen_substitute \
    SROIQ.gen_of_derived_chains \
    SROIQ.RoleEquivalenceNormalize.gen_normalize_iff \
    SROIQ.RoleEquivalenceNormalize.simple_normalize_iff \
    SROIQ.RoleEquivalenceNormalize.simpleCounts_normalize \
    SROIQ.StrongRoleCompiler.synthesis_of_strong \
    SROIQ.StrongRoleCompiler.compiled_exact \
    SROIQ.StrongRoleCompiler.compiled_from_strong \
    SROIQ.StrongRoleCompiler.model_exists_iff \
    SROIQ.StrongRoleCompiler.encode_correct \
    SROIQ.StrongRoleCompiler.Tests.mixed_strong \
    SROIQ.StrongRoleCompiler.Tests.mixed_raw_rank_rejected \
    SROIQ.StrongRoleCompiler.Tests.mixed_compiler_accepted \
    SROIQ.StrongRoleCompiler.Tests.mixed_language_exact \
    SROIQ.StrongRoleCompiler.admitted_languages_regular \
    SROIQ.StrongRoleCompiler.Tests.nonregular_rejected \
    SROIQ.FiniteRoleCompilerTests.epsilon_cycle_closed \
    SROIQ.FiniteRoleCompilerTests.epsilon_cycle_accepts_empty \
    SROIQ.FiniteRoleCompilerTests.epsilon_cycle_accepts_letters \
    SROIQ.FiniteRoleCompilerTests.epsilon_cycle_rejects_inverse \
    SROIQ.FiniteRoleCompilerTests.source_compiler_accepts_letter \
    SROIQ.FiniteRoleCompilerTests.source_compiler_rejects_empty \
    SROIQ.FiniteRoleCompilerTests.source_compiler_rejects_inverse \
    SRIQD.Proc.makeCardTable_read \
    SRIQD.Proc.aliveDShared_correct \
    SRIQD.Proc.aliveD_eq_shared \
    SRIQD.Proc.consistentKBDShared_correct \
    SRIQD.Proc.consistentKBD_eq_shared \
    OWLFrontend.GeneralQueryPublication.prepare_sound \
    OWLFrontend.GeneralQueryPublication.checkClaim_true_iff \
    OWLFrontend.GeneralQueryPublication.checkPublication_sound \
    OWLFrontend.GeneralQueryPublication.checkPublication_complete \
    OWLFrontend.GeneralQueryPublication.decodeQuery_sound \
    OWLFrontend.GeneralQueryPublication.parseQuery_sound \
    OWLFrontend.GeneralQueryPublication.checkPublication_parsed_sound \
    OWLFrontend.GeneralQueryBatchPublication.checkAnswers_true_iff \
    OWLFrontend.GeneralQueryBatchPublication.checkPublication_true_iff \
    OWLFrontend.GeneralQueryBatchPublication.checkPublication_sound \
    OWLFrontend.GeneralQueryBatchPublication.checkPublication_length \
    OWLFrontend.GeneralQueryBatchPublication.checkPublication_at \
    OWLFrontend.GeneralQueryBatchPublication.checkPublication_complete \
    KMOWLGeneralPublication.publishRules_sound \
    SROIQ.FiniteAutomaton.EpsilonFamily.reverseFlip_path \
    SROIQ.FiniteAutomaton.EpsilonFamily.reverseFlip_exact \
    SROIQ.LeftLinear.chain_shape \
    SROIQ.LeftLinear.hierarchy_forward \
    SROIQ.LeftLinear.base_sound \
    SROIQ.LeftLinear.gen_path \
    SROIQ.LeftLinear.base_exact \
    SROIQ.LeftLinear.family_exact \
    SROIQ.LeftLinear.compiled_exact \
    SROIQ.LeftLinear.compiled_certificate \
    SROIQ.LeftLinear.languages_regular \
    SROIQ.LeftLinear.encode_correct \
    SROIQ.LeftLinear.model_exists_iff \
    SROIQ.LeftLinear.Tests.omitted_admitted \
    SROIQ.LeftLinear.Tests.omitted_exact \
    SROIQ.LeftLinear.Tests.reflexive_admitted \
    SROIQ.LeftLinear.Tests.aliases_admitted \
    SROIQ.StrongRoleScope.printed_order_exists \
    SROIQ.StrongRoleScope.compiler_declines \
    SROIQ.StrongRoleScope.no_strong_ranking \
    SROIQ.StrongRoleScope.gen_accepted \
    SROIQ.StrongRoleScope.automaton_exact \
    SROIQ.StrongRoleScope.language_regular \
    SROIQ.StrongRoleScope.regular_language_omitted \
    SROIQ.StrongRoleScope.alias_printed_order_declines \
    SROIQ.StrongRoleScope.alias_compiler_accepts \
    SROIQ.StrongRoleScope.alias_languages_regular \
    SROIQ.StrongRoleScope.boundaries_incomparable \
    SROIQ.StrongRoleScope.printed_order_witness \
    SRIQN.Support.consistent_restrictSupport \
    SRIQN.Support.loopFreeConsistent_restrictSupport \
    SRIQN.Support.isC2a_restrictSupport \
    SRIQN.Support.closed_restrictSupport \
    SRIQN.Proc.nominalPartition_nil \
    SRIQN.Proc.nominalPartition_cons \
    SRIQN.Proc.nominalPartition_root \
    SRIQN.Proc.closed_nominalCoreB \
    SRIQN.Proc.funsNominalClosedAny_iff \
    SRIQN.Proc.typesBetweenAny_iff \
    SRIQN.Proc.nominalFamilyAny_iff \
    SRIQN.Proc.funsOwnedNominalAny_iff \
    SRIQN.Proc.searchC2aNominalCore_iff \
    SRIQN.c2a_loopFree_nominal_complete \
    SRIQN.Proc.searchC2aLoopFreeNominalCore_iff \
    SRIQN.Support.isALCHOIQ_restrictSupport \
    SRIQN.Support.noms_restrictSupport \
    SRIQN.Proc.forcePositiveB_sound \
    SRIQN.Proc.forceNegativeB_sound \
    SRIQN.Proc.mem_typeWalkBoth \
    SRIQN.Proc.typeWalkBothAny_eq \
    SRIQN.Proc.typeWalkUnitsAny_eq_both \
    SRIQN.NominalFacts.pos_gci \
    SRIQN.NominalFacts.neg_gci \
    SRIQN.NominalFacts.ex_edge \
    SRIQN.NominalFacts.atLeast_edge \
    SRIQN.NominalFacts.all_transfer \
    SRIQN.NominalFacts.nominal_reverse \
    SRIQN.NominalFacts.factGCI_sound \
    SRIQN.NominalFacts.enabled_sound \
    SRIQN.NominalFacts.closure_sound \
    SRIQN.NominalFacts.models_augmentFacts \
    SRIQN.NominalFacts.models_of_augmentFacts \
    SRIQN.NominalFacts.noms_augmentFacts \
    SRIQN.NominalFacts.isC2a_augmentFacts \
    SRIQN.NominalFacts.isALCHOIQ_augmentFacts \
    SRIQN.NominalFacts.models_prepareWith \
    SRIQN.NominalFacts.consistent_prepare \
    SRIQN.NominalFacts.loopFreeConsistent_prepare \
    SRIQN.NominalFacts.noms_prepare \
    SRIQN.NominalFacts.isC2a_prepare \
    OWL.Datatypes.XSDPattern.compile_correct \
    OWL.Datatypes.XSDPattern.compile_length_le \
    OWL.Datatypes.XSDPattern.Expr.compile_correct \
    OWL.Datatypes.XSDPattern.parseBranches_sound \
    OWL.Datatypes.XSDPattern.parseBranches_complete \
    OWL.Datatypes.XSDPattern.parse_compile_correct \
    OWL.Datatypes.XSDPattern.parseMatch_iff \
    OWL.Datatypes.XSDPattern.referenceSizeWithout_correct \
    OWL.Datatypes.XSDPattern.compile_no_productive_cycle \
    OWL.Datatypes.XSDPattern.referenceSizeWithout_isSome \
    OWL.Datatypes.XSDPattern.matchB_correct \
    OWL.Datatypes.XSDPattern.weights_correct \
    OWL.Datatypes.XSDPattern.CharClass.bucketTest_correct \
    OWL.Datatypes.DescendingDFA.Machine.step_mem \
    OWL.Datatypes.DescendingDFA.Machine.accepts_correct \
    OWL.Datatypes.FiniteTransitionTable.lookup_tabulate \
    OWL.Datatypes.FiniteTransitionTable.accept_tabulate \
    OWL.Datatypes.FiniteDFA.countWindow_correct \
    OWL.Datatypes.FiniteDFA.weightedSizeWithoutWindow_eq \
    OWL.Datatypes.XSDPattern.unicode_accepts \
    OWL.Datatypes.XSDPattern.sizeWithout_correct \
    OWL.Datatypes.XSDPattern.sizeWithout_eq_reference \
    OWL.Datatypes.XSDPattern.parse_supported \
    OWL.Datatypes.XSDPattern.parseSizeWithout_correct \
    OWL.Datatypes.XSDPattern.parseSizeWithout_finite \
    OWL.Datatypes.valueLength_exists \
    OWL.Datatypes.lengthValueSem_all_iff \
    OWL.Datatypes.facetSem_length_value \
    OWL.Datatypes.ValueLength.uri_literal_value \
    OWL.Datatypes.ValueLength.binary_literal_fixed_encard \
    OWL.Datatypes.ValueLength.uri_literal_fixed_encard \
    OWL.Datatypes.ValueLength.Tests.uri_identity_and_scalar_length \
    OWL.Datatypes.ValueLength.Tests.binary_decoding_before_length \
    OWL.Datatypes.ValueLength.Tests.interpreted_exclusions_are_distinct \
    OWL.Datatypes.ValueLength.binary_band_encard \
    OWL.Datatypes.ValueLength.uri_band_encard \
    OWL.Datatypes.restCell_uriR_iff \
    OWL.Datatypes.restCell_binary_iff \
    OWL.Datatypes.binary_allPts_iff \
    OWL.Datatypes.string_length_atom_preserved \
    OWL.Datatypes.facet_value_length \
    OWL.Datatypes.encard_uriRest \
    OWL.Datatypes.encard_binaryRest \
    SROIQ.CFG.code_injective \
    SROIQ.CFG.role_injective \
    SROIQ.CFG.derivation_sound \
    SROIQ.CFG.generated_sound \
    SROIQ.CFG.word_model \
    SROIQ.CFG.high_successors \
    SROIQ.CFG.shaped_order \
    SROIQ.CFG.shaped_regularB \
    SROIQ.CFG.roleOntology_regular \
    SROIQ.CFG.encoded_grammar_model \
    SROIQ.CFG.wordInterp_models \
    SROIQ.CFG.reduction_regular \
    SROIQ.CFG.consistency_iff_disjoint \
    SROIQ.CFG.pair_left_language \
    SROIQ.CFG.pair_right_language \
    SROIQ.CFG.pair_consistency_iff \
    SROIQ.CFG.Source.name_injective \
    SROIQ.CFG.Source.source_consistency_iff \
    SROIQ.CFG.Source.cfg_source_iff \
    SROIQ.CFG.Source.ontology_allowed \
    SROIQ.CFG.Source.pair_source_iff \
    SROIQ.CFG.Source.disjointViaSource_correct \
    SROIQ.CFG.Source.pair_declared_source_iff \
    SROIQ.CFG.Tests.same_unsatisfiable \
    SROIQ.CFG.Tests.separate_satisfiable \
    SROIQ.CFG.Tests.epsilonUnit_generates \
    SROIQ.CFG.regularB_decode \
    SROIQ.CFG.Normalizer.run_provenance \
    SROIQ.CFG.Normalizer.shape_nominal \
    SROIQ.CFG.Normalizer.shape_data \
    SROIQ.CFG.Normalizer.shape_kb \
    SROIQ.CFG.Normalizer.translated_chain_decode \
    SROIQ.CFG.Normalizer.source_off_shape \
    SROIQ.CFG.Normalizer.objectTBox_shape \
    SROIQ.CFG.Normalizer.data_translation_chain_origin \
    SROIQ.CFG.Normalizer.nominal_decode \
    SROIQ.CFG.Normalizer.roleOfL_decode \
    SROIQ.CFG.Normalizer.extracted_roles_decode \
    SROIQ.CFG.Normalizer.nominal_coverage \
    SROIQ.CFG.Normalizer.roleCls_exists \
    SROIQ.CFG.Normalizer.source_normalized_regular \
    SROIQ.CFG.Normalizer.grammar_pair_normalized_regular \
    SROIQ.CFG.Normalizer.grammar_pair_source_boundary \
    KMOWLGeneralQueryPublication.publish_sound \
    KMOWLGeneralQueryPublication.publishDecision_sound \
    KMOWLGeneralQueryBatchPublication.publish_sound \
    SROIQ.FiniteAutomaton.Numeric.models_upNames \
    SROIQ.FiniteAutomaton.Numeric.models_downNames \
    SROIQ.FiniteAutomaton.Numeric.models_up \
    SROIQ.FiniteAutomaton.Numeric.models_down \
    SROIQ.FiniteAutomaton.Numeric.encode_shape \
    SROIQ.FiniteAutomaton.Numeric.encode_correct \
    SROIQ.StrongRoleCompiler.Numeric.encChain_isALCHIQ \
    SROIQ.StrongRoleCompiler.Numeric.models_upC \
    SROIQ.StrongRoleCompiler.Numeric.models_downC \
    SROIQ.StrongRoleCompiler.Numeric.downC_rt_simple \
    SROIQ.StrongRoleCompiler.Numeric.consistentN_encChainN \
    SROIQ.StrongRoleCompiler.Numeric.entailsSubN_encChainN \
    SROIQ.StrongRoleCompiler.Numeric.isALCHOIQ_encChainN \
    SROIQ.StrongRoleCompiler.Numeric.consistentDN_encChainDN \
    SROIQ.StrongRoleCompiler.Numeric.isSHIQD_encChainDN \
    SROIQ.StrongRoleCompiler.Numeric.consistentDS_encChainDN \
    OWLFrontend.sroiqStrongParts_iff \
    OWLFrontend.owlStrongNominalCore_sound \
    OWLFrontend.owlStrongNominalCore_isSome_iff \
    OWLFrontend.owlStrongNominalConsistent_sound \
    OWLFrontend.owlStrongNominalConsistent_isSome_iff \
    OWLFrontend.strongNominalAdmittedB_iff \
    OWLFrontend.sroiqStrongSelfParts_iff \
    OWLFrontend.owlStrongSelfConsistent_sound \
    OWLFrontend.owlStrongSelfConsistent_isSome_iff \
    OWLFrontend.strongSelfAdmittedB_iff \
    OWLFrontend.StrongGeneral.consistent_sound \
    OWLFrontend.StrongGeneral.consistent_preserves_ranked \
    OWLFrontend.StrongGeneral.consistent_isSome_iff \
    OWLFrontend.StrongGeneral.admittedB_iff \
    OWLFrontend.StrongGeneral.query_sound \
    OWLFrontend.StrongGeneral.query_isSome_iff \
    OWLFrontend.StrongGeneral.queryAdmittedB_iff \
    OWLFrontend.StrongGeneral.consistent_true_iff \
    OWLFrontend.StrongGeneral.query_true_iff \
    OWLFrontend.StrongGeneral.Tests.source_consistent \
    OWLFrontend.StrongGeneral.Tests.source_entails \
    OWLFrontend.StrongGeneral.Tests.source_answer \
    OWLFrontend.StrongGeneral.Tests.source_query_answer \
    SRIQN.Proc.partialTypeOK_self \
    SRIQN.Proc.mem_typeWalk \
    SRIQN.Proc.closedTypes_exact \
    SRIQN.Proc.funsAny_closedTypes \
    SRIQN.Proc.typeWalkUnitsAny_eq \
    SRIQN.Proc.funsClosedAny_eq \
    SRIQN.Proc.supBlkN_core_iff \
    SRIQN.Proc.tyCheckLazy_eq \
    SRIQN.Proc.tyCheckLoopFreeLazy_eq \
    SRIQN.Proc.coreSizePruned_eq \
    SRIQN.Proc.searchGeneralNFast_eq \
    SRIQN.Proc.consistentGeneralN_eq_fast \
    SRIQN.Proc.coreSizeLoopFreePruned_eq \
    SRIQN.Proc.searchLoopFreeGeneralNFast_eq \
    SRIQN.Proc.consistentLoopFreeGeneralN_eq_fast \
    SRIQN.c2a_loopFree_complete \
    SRIQN.loopFree_consistent_iff_c2a_bounded \
    SRIQN.Proc.smallLoopFreeCoreSize_eq \
    SRIQN.Proc.searchLoopFreeSmall_iff
do
    grep -q "$theorem" "$surface_log" || {
        echo "missing routing certification-surface axiom audit: $theorem" >&2
        exit 1
    }
done

"$bin_path" "$lean_root/testdata/km-routing-large-horn-valid.json"
if "$bin_path" "$lean_root/testdata/km-routing-large-horn-forged.json"; then
    echo "forged automatic routing decision was accepted" >&2
    exit 1
fi

"$ref_bin_path" --procedure el-then-alc "$lean_root/testdata/el-reference-valid.json"
"$ref_bin_path" --procedure alc "$lean_root/testdata/alc-reference-valid.json"
if "$ref_bin_path" "$lean_root/testdata/el-reference-malformed.json"; then
    echo "malformed EL reference input was accepted" >&2
    exit 1
fi
# Exit codes of km-el-reference (v1.6.1 Q3): an unreadable input is
# `failed to read` with exit 2; a failed stdout write is `io error` with exit 4.
ref_status=0
ref_err=$("$ref_bin_path" "$lean_root/testdata/__missing__.json" 2>&1 >/dev/null) || ref_status=$?
if [ "$ref_status" -ne 2 ] || ! grep -q '^failed to read' <<<"$ref_err"; then
    echo "missing input: expected 'failed to read' with exit 2, got exit $ref_status: $ref_err" >&2
    exit 1
fi
ref_status=0
ref_err=$("$ref_bin_path" "$lean_root/testdata/el-reference-valid.json" 2>&1 >/dev/full) || ref_status=$?
if [ "$ref_status" -ne 4 ] || ! grep -q '^io error' <<<"$ref_err"; then
    echo "failed stdout write: expected 'io error' with exit 4, got exit $ref_status: $ref_err" >&2
    exit 1
fi

# Explicit satisfiable and unsatisfiable Self counterexamples.
python3 "$lean_root/testdata/general-query-self/check.py" \
    --binary "$general_query_bin_path" --workdir "$artifact_root/general-query-self-tests"

# Exact source/query bindings for single and ordered batch requests.
python3 "$lean_root/testdata/general-query-publication/check.py" \
    --binary "$general_query_bin_path" --workdir "$artifact_root/general-query-publication-tests"
python3 "$lean_root/testdata/general-query-batch-publication/check.py" \
    --binary "$general_query_batch_bin_path" --workdir "$artifact_root/general-query-batch-tests"
(
    cd "$lean_root"
    for suite in general-query-publication general-query-batch-publication; do
        for check in Binding Wire; do
            LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" \
                lake env lean -j1 -s65536 "testdata/$suite/$check.lean"
        done
    done
)

# Original-rule-domain preservation and full source classification candidates.
python3 "$lean_root/testdata/general-rules/check.py" \
    --binary "$general_rule_bin_path" --workdir "$artifact_root/general-rule-query-tests"
python3 "$lean_root/testdata/general-rules/publication_check.py" \
    --binary "$general_rule_publication_bin_path" --workdir "$artifact_root/general-rule-publication-tests"
python3 "$lean_root/testdata/general-rules/publication_check.py" \
    --binary "$general_publication_bin_path" --workdir "$artifact_root/general-primary-rule-publication-tests" \
    --acceptance-format owl-general-publication-v1
(
    cd "$lean_root"
    for admission in Admission Publication; do
        LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" \
            lake env lean -j1 -s65536 "testdata/general-rules/$admission.lean"
    done
)

# General source publication includes every positive and negative row bit.
python3 "$lean_root/testdata/general-publication/check.py" \
    --binary "$general_publication_bin_path" --workdir "$artifact_root/general-publication-tests"
python3 "$lean_root/testdata/string-lengths/check.py" "$owl_bin_path" \
    | tee "$artifact_root/string-length-tests.jsonl"
# URI character lengths and decoded binary octet lengths, including exclusions.
python3 "$lean_root/testdata/value-lengths/check.py" "$owl_bin_path" \
    --cpu "$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')" \
    | tee "$artifact_root/value-length-tests.jsonl"
(
    cd "$lean_root"
    for admission in Admission RankedAdmission; do
        LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" \
            lake env lean -j1 -s65536 "testdata/general-publication/$admission.lean"
    done
)

# Original-source general nominal/Self native decisions and refusal bindings.
python3 "$lean_root/testdata/general-nominal/check.py" \
    --binary "$owl_bin_path" --workdir "$artifact_root/general-native-tests"

# General nominal search includes infinite models and explicit Self exclusions.
python3 "$lean_root/testdata/general-nominals/check.py" "$general_nominal_bin_path"
python3 "$lean_root/testdata/general-nominals/check.py" "$general_loop_free_bin_path" --checks 6
(
    cd "$lean_root"
    for admission in Admission SelfAdmission; do
        LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" \
            lake env lean -j1 -s65536 "testdata/general-nominal/$admission.lean"
    done
)

# Rule-source negative rows must preserve the original DL-safe named domain.
python3 "$lean_root/testdata/rule-hint-rows/check.py" "$owl_bin_path"
python3 "$lean_root/testdata/rule-type-rows/check.py" "$owl_bin_path"
python3 "$lean_root/testdata/refined-strings/check.py" \
    "$owl_bin_path" | tee "$artifact_root/refined-string-tests.jsonl"
python3 "$lean_root/testdata/finite-cover-reference/check.py" \
    --reference "$finite_reference_bin_path" \
    --work-dir "$artifact_root/finite-cover-reference-tests"
(
    cd "$lean_root"
    LEAN_NUM_THREADS="$lean_threads" taskset -c "$lean_cpuset" \
        lake env lean -j1 -s65536 testdata/finite-cover-reference/Probe.lean
)

# km-owl-reference: an EL answer and an SHI answer (the v1.6.3 default
# el-then-sri) in owl-sparse-v1, the ALC route on request, a decline
# outside the fragment (exit 3), and the exit codes 2 and 4.
grep -q '"format":"owl-sparse-v1","procedure":"el"' <("$owl_bin_path" "$owl_fixtures/el_existentials.ofn")
grep -q '"format":"owl-sparse-v1","procedure":"sri"' <("$owl_bin_path" "$owl_fixtures/alc_disjunction.ofn")
grep -q '"format":"owl-sparse-v1","procedure":"alc"' <("$owl_bin_path" --procedure el-then-alc "$owl_fixtures/alc_disjunction.ofn")
owl_status=0
"$owl_bin_path" "$owl_fixtures/rules_taxonomy.ofn" >/dev/null 2>&1 || owl_status=$?
if [ "$owl_status" -ne 3 ]; then
    echo "km-owl-reference outside the fragment: expected a decline (exit 3), got exit $owl_status" >&2
    exit 1
fi
owl_status=0
owl_err=$("$owl_bin_path" "$owl_fixtures/__missing__.ofn" 2>&1 >/dev/null) || owl_status=$?
if [ "$owl_status" -ne 2 ] || ! grep -q '^failed to read' <<<"$owl_err"; then
    echo "km-owl-reference missing input: expected 'failed to read' with exit 2, got exit $owl_status: $owl_err" >&2
    exit 1
fi
owl_status=0
owl_err=$("$owl_bin_path" "$owl_fixtures/el_existentials.ofn" 2>&1 >/dev/full) || owl_status=$?
if [ "$owl_status" -ne 4 ] || ! grep -q '^io error' <<<"$owl_err"; then
    echo "km-owl-reference failed stdout write: expected 'io error' with exit 4, got exit $owl_status: $owl_err" >&2
    exit 1
fi

(
    cd "$engine_root"
    KM_OWL_TEST_REFERENCE_CHECKER="$owl_bin_path" KM_REQUIRE_LEAN_CHECKERS=1 \
        CARGO_TARGET_DIR="$target_root" cargo test --release --test frontend_check
    KM_EL_TEST_REFERENCE_CHECKER="$ref_bin_path" CARGO_TARGET_DIR="$target_root" \
        cargo test --release --test reference_stage
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        routing::tests::large_horn_functional_terminology_retains_exact_fallback
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        routing::tests::automatic_atomic_declines_retain_source_appropriate_fallbacks
    CARGO_TARGET_DIR="$target_root" cargo test --release --test elc_certificate \
        automatic_el_decline_retries_exactly_but_forced_el_remains_atomic
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        source_incremental::tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        source_locality::tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        incr_session::tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        source_reuse_grammar::tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        named_subclass_validation::
    CARGO_TARGET_DIR="$target_root" cargo test --release --test source_module_reuse
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        incremental_activation::tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        frontend::separable_abox_elision_tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib \
        orchestrate::abox_quotient::tests::
    CARGO_TARGET_DIR="$target_root" cargo test --release --test incremental_reasoning
    CARGO_TARGET_DIR="$target_root" cargo test --release --test incremental_cb_reasoning
    CARGO_TARGET_DIR="$target_root" cargo test --release --test incremental_ht_reasoning
    CARGO_TARGET_DIR="$target_root" cargo test --release --test source_incremental_nominals
    CARGO_TARGET_DIR="$target_root" cargo test --release --test source_incremental_rules
    CARGO_TARGET_DIR="$target_root" cargo test --release --test finite_rule_taxonomy
    CARGO_TARGET_DIR="$target_root" cargo test --release --test finite_data_rule_normalization
    CARGO_TARGET_DIR="$target_root" cargo test --release --test constant_data_rule_normalization
    CARGO_TARGET_DIR="$target_root" cargo test --release --test inverse_role_chains
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib endpoint_transitivity_tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --test endpoint_transitivity
    CARGO_TARGET_DIR="$target_root" cargo test --release --test ground_rule_source
    CARGO_TARGET_DIR="$target_root" cargo test --release --test rule_independent_abox_clash
    CARGO_TARGET_DIR="$target_root" cargo test --release --test symbolic_source_classification
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib initialized_queue_less_node_does_not_starve_other_completion_work
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib orchestrate::symbolic_source::tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib full_symbolic_source_bounds_execute_with_float_data
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib finite_rule_model_tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib empty_grounding_model_tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --test explain_cli
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib orchestrate::tests::graph_json
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib orchestrate::tests::reachability_graph_json
    CARGO_TARGET_DIR="$target_root" cargo test --release --test graph_json_cli
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib finite_cover
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib frontend::builtin_aliases::tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib orchestrate::classification_check::tests
    # Direct API guards and exact typed-query bindings complement CLI controls.
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib strict_publication_api
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib orchestrate::query_check::tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib orchestrate::config::strict_worker_tests
    CARGO_TARGET_DIR="$target_root" cargo test --release --lib lean_checkers::checker_start_tests
    # Standalone workers must be rebuilt from the same source as the supervisor.
    CARGO_TARGET_DIR="$target_root" cargo build --release \
        --bin km --bin elc --bin kobayashi-marust --bin tableau_cli
    python3 "$engine_root/tests/typed_query_publication.py" \
        --km "$target_root/release/km" --checker "$general_query_bin_path" \
        --workdir "$artifact_root/typed-query-publication-tests"
    python3 "$engine_root/tests/typed_query_decision.py" \
        --km "$target_root/release/km" --checker "$general_query_bin_path" \
        --workdir "$artifact_root/typed-query-decision-tests"
    python3 "$engine_root/tests/strict_worker_boundary.py" \
        --km "$target_root/release/km" --checker "$general_publication_bin_path" \
        --workdir "$artifact_root/strict-worker-boundary-tests"
    python3 "$engine_root/tests/checker_deadline.py" \
        --km "$target_root/release/km" \
        --workdir "$artifact_root/checker-deadline-tests"
    python3 "$lean_root/testdata/finite-model/check.py" \
        --km "$target_root/release/km" --checker "$finite_model_bin_path" \
        --work-dir "$artifact_root/finite-model-integration"
    python3 "$lean_root/testdata/finite-cover-publication/check.py" \
        --km "$target_root/release/km" --checker "$finite_publication_bin_path" \
        --work-dir "$artifact_root/finite-cover-publication-tests"
    python3 "$lean_root/testdata/general-publication/production.py" \
        --km "$target_root/release/km" --checker "$general_publication_bin_path" \
        --workdir "$artifact_root/general-publication-production"
    python3 "$lean_root/testdata/general-publication/rendering.py" \
        --km "$target_root/release/km" --checker "$general_publication_bin_path" \
        --workdir "$artifact_root/general-publication-rendering"
    python3 "$lean_root/testdata/general-publication/incremental.py" \
        --km "$target_root/release/km" --checker "$general_publication_bin_path" \
        --workdir "$artifact_root/general-publication-incremental"

)

echo "routing certification gate passed"
