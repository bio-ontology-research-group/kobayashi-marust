#!/bin/bash
#SBATCH --job-name=bc-analysis
#SBATCH --partition=batch
#SBATCH --account=pi-hohndor
#SBATCH --cpus-per-task=2
#SBATCH --mem=32G
#SBATCH --time=04:00:00
#SBATCH --array=0-7
#SBATCH --output=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201/logs/analysis-%A_%a.log
# Untimed checks of disputed answers (justifications with an OWL API reasoner, then re-checked).
R=/ibex/scratch/projects/c2014/hohndor/km/competitors-20261201; A=$R/analysis; mkdir -p $A
J="/usr/bin/java -Xmx24g -cp $R/harness/java/tools/target/tools.jar"
F=/ibex/project/c2014/hohndor/km/corpus/pool_sample/files
HF=org.semanticweb.HermiT.ReasonerFactory; OF=openllet.owlapi.OpenlletReasonerFactory; JF=uk.ac.manchester.cs.jfact.JFactFactory
ent() { # ontology sub super tag
  for f in $HF $OF; do
    timeout 3000 $J org.kmbenchmark.EntailmentExplanation $f $F/$1.owl "$2" "$3" $A/$4.module.ofn $A/$4.$(basename $f).tsv && grep -q 'entailed.true' $A/$4.$(basename $f).tsv && break
  done; cat $A/$4.*.tsv
}
case $SLURM_ARRAY_TASK_ID in
0) for f in $OF $JF; do timeout 7000 $J org.kmbenchmark.JustifyInconsistency $f $F/ore_ont_3545.owl $A/3545.$(basename $f).ofn; done ;;
1) ent ore_ont_14551 http://purl.obolibrary.org/obo/OBI_0000023 http://purl.obolibrary.org/obo/IAO_0000027 14551 ;;
2) ent ore_ont_9540 http://krono.act.uji.es/people/Ernesto/qimage-ontology/QimageUJIDescriptions.owl#Image_with_uji_fire_extinguisher http://krono.act.uji.es/people/Ernesto/qimage-ontology/QimageUJIDescriptions.owl#Image_with_uji_office_door 9540 ;;
3) ent ore_ont_3794 'file:/I:/ore2015/pool/full/OpenGALEN7_FULL_WithPropertyChains.owl#DividedRightHeartAtrium' 'file:/I:/ore2015/pool/full/OpenGALEN7_FULL_WithPropertyChains.owl#HollowPathologicalBodyPart' 3794 ;;
5) ent ore_ont_4669 http://phenoscape.org/not_has_part/http://purl.obolibrary.org/obo/BFO_0000001 http://phenoscape.org/not_has_part/http://purl.obolibrary.org/obo/BFO_0000002 4669 ;;
6) timeout 13000 $J org.kmbenchmark.JustifyInconsistency $OF $F/ore_ont_1123.owl $A/1123.openllet.ofn ;;
7) ent ore_ont_15682 http://www.w3.org/TR/2003/PR-owl-guide-20031209/wine#HighPriceWine http://www.w3.org/TR/2003/PR-owl-guide-20031209/wine#LowPriceWine 15682 ;;
4) ent ore_ont_9429 http://purl.obolibrary.org/obo/OBI_0000023 http://purl.obolibrary.org/obo/IAO_0000027 9429 ;;
esac
echo ANALYSIS-DONE
