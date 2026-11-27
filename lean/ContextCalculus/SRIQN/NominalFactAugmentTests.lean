import ContextCalculus.SRIQN.NominalFactAugment
import ContextCalculus.SRIQN.NominalFactSemanticsTests

namespace ContextCalculus.SRIQN.NominalFacts.Tests

def namedSource : Ontology (Fin 3) (Fin 1) := [.nom 0]

-- Positive facts about nonnominal subjects do not become new constraints;
-- edge facts are internal, and no nominal is introduced by the augmentation.
example : augmentFacts namedSource [.pos 0 1, .pos 2 1, .edge 0 0 (.pos 0), .neg 0 2] =
    [.nom 0, .base (.gci [0] [1]), .base (.gci [0,2] [])] := by decide +kernel

example : noms (augmentFacts namedSource [.pos 0 1, .pos 2 1, .neg 2 2]) = [0] := by
  decide +kernel

example : IsC2a (augmentFacts namedSource [.pos 0 1, .pos 2 1, .neg 2 2]) := by
  apply isC2a_augmentFacts
  intro q hq
  simp [namedSource,basePart,SRIQ.lowerL] at hq

end ContextCalculus.SRIQN.NominalFacts.Tests
