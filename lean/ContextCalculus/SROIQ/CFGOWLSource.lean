import ContextCalculus.SROIQ.CFGConsistencyReduction
import ContextCalculus.OWL.Semantics

/-! Direct source-OWL model bridge for the grammar reduction. This bridge uses
arbitrary datatype maps and actual source semantics; it is independent of any
finite automaton construction and does not invoke the production reasoner. -/
namespace ContextCalculus.SROIQ.CFG.Source
open SRI (RoleT)
variable {n m : Nat}

/-- Computable fresh names, with injectivity witnessed by character length. -/
def name (stem : String) (i : Fin n) : String :=
  stem ++ String.ofList (List.replicate i.val 'x')

theorem name_injective (stem : String) : Function.Injective (name (n := n) stem) := by
  intro a b h
  have hl := congrArg String.length h
  simp [name] at hl
  exact Fin.ext hl

def clsName (i : Fin n) : OWL.IRI := name "urn:cfg:class:" i

def roleName (i : Fin m) : OWL.IRI := name "urn:cfg:role:" i

def prop : RoleT (Fin m) → OWL.ObjProp
  | .pos R => .named (roleName R)
  | .inv R => .inv (roleName R)

def conjunction : List (Fin n) → OWL.ClassExpr
  | [] => .thing
  | [a] => .cls (clsName a)
  | as => .and (as.map fun a => .cls (clsName a))

def disjunction : List (Fin n) → OWL.ClassExpr
  | [] => .nothing
  | [a] => .cls (clsName a)
  | as => .or (as.map fun a => .cls (clsName a))

def sourceAx : SRIQ.Clause (Fin n) (Fin m) → OWL.Axiom
  | .gci body head => .subClassOf (conjunction body) (disjunction head)
  | .exRight A R B => .subClassOf (.cls (clsName A)) (.some (prop R) (.cls (clsName B)))
  | .allRight A R B => .subClassOf (.cls (clsName A)) (.all (prop R) (.cls (clsName B)))
  | .atLeast A k R B => .subClassOf (.cls (clsName A)) (.min k (prop R) (.cls (clsName B)))
  | .atMost A k R B => .subClassOf (.cls (clsName A)) (.max k (prop R) (.cls (clsName B)))
  | .chain [] R => .reflexive (prop R)
  | .chain body R => .subObjectPropertyOf (body.map prop) (prop R)

def ontology (O : SRIQ.Ontology (Fin n) (Fin m)) : OWL.Ontology := ⟨O.map sourceAx⟩

variable {DM : OWL.DatatypeMap} {D : Type}

def down (I : OWL.Interp DM D) : SRI.Interp D (Fin n) (Fin m) where
  c A := I.cls (clsName A)
  r R := I.role (roleName R)

@[simp] theorem down_rt (I : OWL.Interp DM D) (R : RoleT (Fin m)) (x y : D) :
    (down (n := n) I).rt R x y ↔ I.prop (prop R) x y := by cases R <;> rfl

theorem down_path (I : OWL.Interp DM D) (body : List (RoleT (Fin m))) (x y : D) :
    (down (n := n) I).path body x y ↔ I.chain (body.map prop) x y := by
  induction body generalizing x with
  | nil => rfl
  | cons R body ih => simp only [SRI.Interp.path,List.map_cons,OWL.Interp.chain,down_rt,ih]

theorem conjunction_ext (I : OWL.Interp DM D) (body : List (Fin n)) (x : D) :
    I.ext (conjunction body) x ↔ ∀ a ∈ body, I.cls (clsName a) x := by
  cases body with
  | nil => simp [conjunction,OWL.Interp.ext]
  | cons a body =>
    cases body with
    | nil => simp [conjunction,OWL.Interp.ext]
    | cons b rest => simp [conjunction,OWL.Interp.ext]

theorem disjunction_ext (I : OWL.Interp DM D) (head : List (Fin n)) (x : D) :
    I.ext (disjunction head) x ↔ ∃ a ∈ head, I.cls (clsName a) x := by
  cases head with
  | nil => simp [disjunction,OWL.Interp.ext]
  | cons a head =>
    cases head with
    | nil => simp [disjunction,OWL.Interp.ext]
    | cons b rest => simp [disjunction,OWL.Interp.ext]

theorem axiom_sat (I : OWL.Interp DM D) (N : List OWL.IRI)
    (cl : SRIQ.Clause (Fin n) (Fin m)) :
    I.sat N (sourceAx cl) ↔ SRIQ.satClause (down I) cl := by
  cases cl with
  | gci body head => simp only [sourceAx,OWL.Interp.sat,conjunction_ext,disjunction_ext,SRIQ.satClause,down]
  | exRight A R B => cases R <;> simp only [sourceAx,OWL.Interp.sat,OWL.Interp.ext,SRIQ.satClause,SRI.Interp.rt,prop,OWL.Interp.prop,down]
  | allRight A R B => cases R <;> simp only [sourceAx,OWL.Interp.sat,OWL.Interp.ext,SRIQ.satClause,SRI.Interp.rt,prop,OWL.Interp.prop,down]
  | atLeast A k R B => cases R <;> simp only [sourceAx,OWL.Interp.sat,OWL.Interp.ext,SRIQ.satClause,SRI.Interp.rt,prop,OWL.Interp.prop,down,OWL.AtLeast]
  | atMost A k R B => cases R <;> simp only [sourceAx,OWL.Interp.sat,OWL.Interp.ext,SRIQ.satClause,SRI.Interp.rt,prop,OWL.Interp.prop,down,OWL.AtMost]
  | chain body R =>
    cases body with
    | nil => simp [sourceAx,OWL.Interp.sat,SRIQ.satClause,SRI.Interp.path,down_rt]
    | cons S body => simp only [sourceAx,OWL.Interp.sat,SRIQ.satClause,down_path,down_rt]

theorem model_down (I : OWL.Interp DM D) (O : SRIQ.Ontology (Fin n) (Fin m)) :
    OWL.Model (ontology O) I ↔ SRIQ.models (down I) O := by
  simp only [OWL.Model,ontology,List.mem_map,SRIQ.models]
  constructor
  · intro h cl hc
    exact (axiom_sat I _ cl).1 (h _ ⟨cl,hc,rfl⟩)
  · rintro h _ ⟨cl,hc,rfl⟩
    exact (axiom_sat I _ cl).2 (h cl hc)

/-- Every unrelated source name is interpreted freely as empty; datatype and
individual fields are irrelevant to these translated clauses. -/
def up (DM : OWL.DatatypeMap) (I : SRI.Interp D (Fin n) (Fin m)) (point : D) : OWL.Interp DM D where
  cls A x := ∃ a, clsName a = A ∧ I.c a x
  role R x y := ∃ r, roleName r = R ∧ I.r r x y
  ind _ := point
  dprop _ _ _ := False
  dtype _ _ := False

theorem down_up (DM : OWL.DatatypeMap) (I : SRI.Interp D (Fin n) (Fin m)) (point : D) :
    down (up DM I point) = I := by
  cases I with
  | mk c r =>
    dsimp [down,up]
    congr 1
    · funext a x
      apply propext
      simp [down,up,clsName,(name_injective "urn:cfg:class:").eq_iff]
    · funext a x y
      apply propext
      simp [down,up,roleName,(name_injective "urn:cfg:role:").eq_iff]

/-- Fixed-datatype-map source consistency is exactly normalized consistency. -/
theorem source_consistency_iff (DM : OWL.DatatypeMap)
    (O : SRIQ.Ontology (Fin n) (Fin m)) :
    (∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D, OWL.Model (ontology O) I) ↔
      Satisfiable O := by
  constructor
  · rintro ⟨D,hn,I,hI⟩
    exact ⟨D,hn,down I,(model_down I O).1 hI⟩
  · rintro ⟨D,⟨point⟩,I,hI⟩
    refine ⟨D,⟨point⟩,up DM I point,(model_down _ O).2 ?_⟩
    simpa only [down_up] using hI

/-- The reduction holds for every fixed datatype map, including the production
OWL 2 datatype map; no datatype interpretation is chosen to force the result. -/
theorem cfg_source_iff (DM : OWL.DatatypeMap) {t k : Nat}
    (rs : List (Rule t k)) (a b : Fin k) :
    (∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D,
      OWL.Model (ontology (reduction rs a b)) I) ↔ LanguagesDisjoint rs a b :=
  (source_consistency_iff DM _).trans (consistency_iff_disjoint rs a b)

end ContextCalculus.SROIQ.CFG.Source
#print axioms ContextCalculus.SROIQ.CFG.Source.name_injective
#print axioms ContextCalculus.SROIQ.CFG.Source.source_consistency_iff
#print axioms ContextCalculus.SROIQ.CFG.Source.cfg_source_iff
