import ContextCalculus.ELKMClausify

/-!
# The recognizer accepts every output of KM's clausification

`kmClassify_exact` (in `ELKMClausify`) says the EL pipeline is exact whenever it
answers. This file proves that it always answers on OWL EL input:

* `kmClausify_isSome`: the clausification is defined on every OWL EL ontology;
* `recognizeEL_kmClausify`: every clause `kmClausify` emits is in the
  recognizer's table (`cls_*`, `cls_conj`), and the Skolem halves pair up
  (each definer `∃r.c` has its own function, keyed by its index, with exactly
  one role half and one filler half). The pairing goes through the
  recognizer's merge sort, so this file also proves that the sort sorts
  (`sortHalves_sorted`);
* `kmClassify_total_exact`: for every OWL EL ontology the pipeline publishes,
  and every published bit is OWL 2 direct-semantics subsumption.
-/

namespace ContextCalculus.ELKMClausifyTotal

open ContextCalculus
open ContextCalculus.OWL
open ContextCalculus.CheckerTerm
open ContextCalculus.KMCommonRoutingSource
open ContextCalculus.ELKMClausify
open ContextCalculus.ELCommonSourceRecognizer
open ContextCalculus.ELFlatDirect (pairsOf)

theorem cls_sub (a b : Nat) : classifyClause ⟨[C a vx], [C b vx]⟩ = some (.nf1 a b) := by
  simp [classifyClause, classifyClauseWithProof, C, vx]
theorem cls_top (a : Nat) : classifyClause ⟨[], [C a vx]⟩ = some (.topCand a) := by
  simp [classifyClause, classifyClauseWithProof, C, vx]
theorem cls_bot (a : Nat) : classifyClause ⟨[C a vx], []⟩ = some (.nf5 a) := by
  simp [classifyClause, classifyClauseWithProof, C, vx]
theorem cls_roleHalf (a r f : Nat) :
    classifyClause ⟨[C a vx], [R r vx (.app f vx)]⟩ = some (.nf3Role a r f) := by
  simp [classifyClause, classifyClauseWithProof, C, R, vx]
theorem cls_fillerHalf (a b f : Nat) :
    classifyClause ⟨[C a vx], [C b (.app f vx)]⟩ = some (.nf3Filler a b f) := by
  simp [classifyClause, classifyClauseWithProof, C, vx]
theorem cls_exLeft (r b a : Nat) :
    classifyClause ⟨[R r vx vy, C b vy], [C a vx]⟩ = some (.nf4 r b a) := by
  simp [classifyClause, classifyClauseWithProof, C, R, vx, vy]
theorem cls_roleSub (r s : Nat) :
    classifyClause ⟨[R r vx vy], [R s vx vy]⟩ = some (.nf6 r s) := by
  simp [classifyClause, classifyClauseWithProof, R, vx, vy]
theorem cls_chain (r t s : Nat) :
    classifyClause ⟨[R r vx vy, R t vy vz], [R s vx vz]⟩ = some (.nf7 r t s) := by
  simp [classifyClause, classifyClauseWithProof, R, vx, vy, vz]
theorem cls_refl (s : Nat) : classifyClause ⟨[], [R s vx vx]⟩ = some (.reflexive s) := by
  simp [classifyClause, classifyClauseWithProof, R, vx]


/-- The item a conjunction clause `a1(x),…,an(x) ⇒ b(x)` is read as. -/
def conjItem : List Nat → Nat → ParsedItem
  | [], b => .topCand b
  | [a], b => .nf1 a b
  | [a, a'], b => .nf2 a a' b
  | a1 :: a2 :: a3 :: rest, b => .naryConj a1 a2 a3 rest b

theorem extract_map : ∀ (rest : List Nat),
    (extractConceptVarLits 0 (rest.map (C · vx))).map Subtype.val = some rest
  | [] => rfl
  | a :: rest => by
      have ih := extract_map rest
      simp only [List.map_cons, C, vx, extractConceptVarLits, dite_true]
      cases h : extractConceptVarLits 0 (rest.map (C · vx)) with
      | none => simp [h] at ih
      | some v =>
          simp only [h, Option.map_some, Option.some.injEq] at ih
          simp only [C, vx] at h
          simp [h, ih]

theorem cls_conj : ∀ (as : List Nat) (b : Nat),
    classifyClause ⟨as.map (C · vx), [C b vx]⟩ = some (conjItem as b)
  | [], b => cls_top b
  | [a], b => cls_sub a b
  | [a, a'], b => by simp [classifyClause, classifyClauseWithProof, C, vx, conjItem]
  | a1 :: a2 :: a3 :: rest, b => by
      have he := extract_map rest
      simp only [List.map_cons, classifyClause, classifyClauseWithProof, C, vx, conjItem]
      cases h : extractConceptVarLits 0 (rest.map (C · vx)) with
      | none => simp [h] at he
      | some v =>
          simp only [h, Option.map_some, Option.some.injEq] at he
          simp only [C, vx] at h
          simp [h, he]


/-! ## The recognizer's merge sort sorts -/

abbrev H := Nat × Nat × Nat

def keyLe (x y : H) : Prop := x.1 ≤ y.1

theorem mergeHalvesFuel_sorted : ∀ (fuel : Nat) (xs ys : List H),
    xs.length + ys.length ≤ fuel → xs.Pairwise keyLe → ys.Pairwise keyLe →
    (mergeHalvesFuel fuel xs ys).Pairwise keyLe
  | _, [], ys, _, _, hy => by simpa [mergeHalvesFuel] using hy
  | _, x :: xs, [], _, hx, _ => by simpa [mergeHalvesFuel] using hx
  | 0, x :: xs, y :: ys, hl, _, _ => by simp at hl
  | fuel + 1, x :: xs, y :: ys, hl, hx, hy => by
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      unfold mergeHalvesFuel
      split
      · rename_i hxy
        simp only [halfLe, decide_eq_true_eq] at hxy
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_,
          mergeHalvesFuel_sorted fuel xs (y :: ys) (by simp at hl ⊢; omega) hx'.2 hy⟩
        rcases List.mem_append.mp ((mergeHalvesFuel_perm fuel xs (y :: ys)).mem_iff.mp hz)
          with hz | hz
        · exact hx'.1 z hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact hxy
          · exact Nat.le_trans hxy (hy'.1 z hz)
      · rename_i hxy
        simp only [halfLe, decide_eq_true_eq] at hxy
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_,
          mergeHalvesFuel_sorted fuel (x :: xs) ys (by simp at hl ⊢; omega) hx hy'.2⟩
        rcases List.mem_append.mp ((mergeHalvesFuel_perm fuel (x :: xs) ys).mem_iff.mp hz)
          with hz | hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · show y.1 ≤ z.1; omega
          · exact Nat.le_trans (by omega : y.1 ≤ x.1) (hx'.1 z hz)
        · exact hy'.1 z hz

theorem mergePairs_length : ∀ runs : List (List H),
    (mergePairs runs).length = (runs.length + 1) / 2
  | [] => rfl
  | [_] => by simp [mergePairs]
  | xs :: ys :: rest => by simp [mergePairs, mergePairs_length rest]; omega

theorem mergePairs_sorted : ∀ runs : List (List H), (∀ r ∈ runs, r.Pairwise keyLe) →
    ∀ r ∈ mergePairs runs, r.Pairwise keyLe
  | [], _, r, hr => by simp [mergePairs] at hr
  | [xs], h, r, hr => by
      simp only [mergePairs, List.mem_singleton] at hr; subst hr; exact h _ (by simp)
  | xs :: ys :: rest, h, r, hr => by
      simp only [mergePairs, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact mergeHalvesFuel_sorted _ xs ys (le_refl _) (h xs (by simp)) (h ys (by simp))
      · exact mergePairs_sorted rest (fun r hr => h r (by simp [hr])) r hr

theorem mergeAllRuns_sorted : ∀ (fuel : Nat) (runs : List (List H)),
    runs.length ≤ fuel + 1 → (∀ r ∈ runs, r.Pairwise keyLe) →
    (mergeAllRuns fuel runs).Pairwise keyLe
  | _, [], _, _ => by simp [mergeAllRuns]
  | _, [xs], _, h => by simpa [mergeAllRuns] using h xs (by simp)
  | 0, _ :: _ :: _, hl, _ => by simp at hl
  | fuel + 1, xs :: ys :: rest, hl, h => by
      simp only [mergeAllRuns]
      apply mergeAllRuns_sorted fuel
      · rw [mergePairs_length]; simp at hl ⊢; omega
      · exact mergePairs_sorted _ h

theorem sortHalves_sorted (xs : List H) : (sortHalves xs).Pairwise keyLe :=
  mergeAllRuns_sorted _ _ (by simp) (by
    simp only [List.mem_map]
    rintro r ⟨x, _, rfl⟩
    exact List.pairwise_singleton _ _)

theorem validSortedHalves_of : ∀ (prev : Option Nat) (rs fs : List H),
    rs.map (·.1) = fs.map (·.1) → (rs.map (·.1)).Pairwise (· < ·) →
    (∀ p, prev = some p → ∀ k ∈ rs.map (·.1), p < k) →
    (∀ t ∈ rs, t.2.1 = t.1) → (∀ t ∈ fs, t.2.1 = t.1) →
    validSortedHalves prev rs fs = true
  | _, [], [], _, _, _, _, _ => by simp [validSortedHalves]
  | _, [], _ :: _, h, _, _, _, _ => by simp at h
  | _, _ :: _, [], h, _, _, _, _ => by simp at h
  | prev, (f, a, r) :: rs, (f', a', b) :: fs, hk, hs, hp, hr, hf => by
      simp only [List.map_cons, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      have ha : a = f := hr _ List.mem_cons_self
      have ha' : a' = f := hf _ List.mem_cons_self
      have hs' := List.pairwise_cons.mp hs
      have hprev : prev.all (fun p => decide (p < f)) = true := by
        cases prev with
        | none => rfl
        | some p => simpa using hp p rfl f List.mem_cons_self
      unfold validSortedHalves
      rw [if_pos (by simp [hprev, ha, ha'])]
      apply validSortedHalves_of (some f) rs fs hk hs'.2
      · intro p hp' k hk'; cases hp'; exact hs'.1 k hk'
      · exact fun t ht => hr t (List.mem_cons_of_mem _ ht)
      · exact fun t ht => hf t (List.mem_cons_of_mem _ ht)

/-- The recognizer pairs the Skolem halves whenever every function has one
role half and one filler half, keyed by the function itself. -/
theorem buildNF3Clauses_isSome {rs fs : List H}
    (hk : rs.map (·.1) = fs.map (·.1)) (hnd : (rs.map (·.1)).Nodup)
    (hr : ∀ t ∈ rs, t.2.1 = t.1) (hf : ∀ t ∈ fs, t.2.1 = t.1) :
    (buildNF3Clauses rs fs).isSome = true := by
  have pr := sortHalves_perm rs
  have pf := sortHalves_perm fs
  have keysR : ((sortHalves rs).map (·.1)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortHalves_sorted rs)
  have keysF : ((sortHalves fs).map (·.1)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortHalves_sorted fs)
  have hperm : ((sortHalves rs).map (·.1)).Perm ((sortHalves fs).map (·.1)) := by
    have := (pr.map (·.1)).trans ((List.Perm.of_eq hk).trans (pf.map (·.1)).symm)
    exact this
  have heq := hperm.eq_of_pairwise (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2) keysR keysF
  have hnd' : ((sortHalves rs).map (·.1)).Nodup := ((pr.map _).nodup_iff).mpr hnd
  have hlt : ((sortHalves rs).map (·.1)).Pairwise (· < ·) :=
    (keysR.and hnd').imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  unfold buildNF3Clauses
  rw [if_pos (validSortedHalves_of none _ _ heq hlt (by simp)
    (fun t ht => hr t (pr.mem_iff.mp ht)) (fun t ht => hf t (pf.mem_iff.mp ht)))]
  rfl


/-! ## Every clause of the clausification is in the recognized table -/

theorem parseSource_of_all : ∀ (src : List FCL), (∀ cl ∈ src, (classifyClause cl).isSome) →
    parseSource src = some (src.filterMap classifyClause)
  | [], _ => rfl
  | cl :: rest, h => by
      obtain ⟨item, hi⟩ := Option.isSome_iff_exists.mp (h cl List.mem_cons_self)
      simp [parseSource, hi,
        parseSource_of_all rest (fun c hc => h c (List.mem_cons_of_mem _ hc))]

section Source

variable (U : List ELExpr) (RU : List (List IRI))

theorem def_classify (e : ELExpr) : ∀ cl ∈ defClauses U RU e, (classifyClause cl).isSome := by
  intro cl hcl
  cases e with
  | cls a => simp [defClauses] at hcl
  | thing => simp only [defClauses, List.mem_singleton] at hcl; subst hcl; simp [cls_top]
  | nothing => simp only [defClauses, List.mem_singleton] at hcl; subst hcl; simp [cls_bot]
  | and cs =>
      simp only [defClauses, List.mem_append, List.mem_map, List.mem_singleton] at hcl
      rcases hcl with ⟨c, _, rfl⟩ | rfl
      · simp [cls_sub]
      · rw [cls_conj]; rfl
  | some r c =>
      simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl
      · simp [cls_roleHalf]
      · simp [cls_fillerHalf]
      · simp [cls_exLeft]

theorem core_classify (k : ECore) : ∀ cl ∈ coreClauses U RU k, (classifyClause cl).isSome := by
  intro cl hcl
  match k with
  | .sub c d => simp only [coreClauses, List.mem_singleton] at hcl; subst hcl; simp [cls_sub]
  | .role [] s => simp only [coreClauses, List.mem_singleton] at hcl; subst hcl; simp [cls_refl]
  | .role [r] s =>
      simp only [coreClauses, List.mem_singleton] at hcl; subst hcl; simp [cls_roleSub]
  | .role (r :: b :: t) s =>
      simp only [coreClauses, List.mem_singleton] at hcl; subst hcl; simp [cls_chain]

theorem chain_classify (L : List IRI) : ∀ cl ∈ chainDef RU L, (classifyClause cl).isSome := by
  intro cl hcl
  match L with
  | a :: b :: t => simp only [chainDef, List.mem_singleton] at hcl; subst hcl; simp [cls_chain]
  | [] | [_] => simp [chainDef] at hcl

/-- The role half of the definer of `e` (only for `e = ∃r.c`). -/
def roleHalfE : ELExpr → List H
  | .some r c => [(U.idxOf (.some r c), U.idxOf (.some r c), RU.idxOf [r])]
  | _ => []

/-- The filler half of the definer of `e` (only for `e = ∃r.c`). -/
def fillerHalfE : ELExpr → List H
  | .some r c => [(U.idxOf (.some r c), U.idxOf (.some r c), U.idxOf c)]
  | _ => []

theorem conjItem_role (as : List Nat) (b : Nat) : roleHalfOf (conjItem as b) = none := by
  match as with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl

theorem conjItem_filler (as : List Nat) (b : Nat) : fillerHalfOf (conjItem as b) = none := by
  match as with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl

theorem def_roleHalves (e : ELExpr) :
    (defClauses U RU e).filterMap (fun cl => (classifyClause cl).bind roleHalfOf) =
      roleHalfE U RU e := by
  cases e with
  | cls a => simp [defClauses, roleHalfE]
  | thing => simp [defClauses, roleHalfE, cls_top, roleHalfOf]
  | nothing => simp [defClauses, roleHalfE, cls_bot, roleHalfOf]
  | and cs =>
      simp only [defClauses, List.filterMap_append, List.filterMap_map, Function.comp_def,
        cls_sub, Option.bind_some, List.filterMap_cons, cls_conj, conjItem_role,
        List.filterMap_nil, roleHalfE]
      simp [roleHalfOf]
  | some r c => simp [defClauses, roleHalfE, cls_roleHalf, cls_fillerHalf, cls_exLeft, roleHalfOf]

theorem def_fillerHalves (e : ELExpr) :
    (defClauses U RU e).filterMap (fun cl => (classifyClause cl).bind fillerHalfOf) =
      fillerHalfE U e := by
  cases e with
  | cls a => simp [defClauses, fillerHalfE]
  | thing => simp [defClauses, fillerHalfE, cls_top, fillerHalfOf]
  | nothing => simp [defClauses, fillerHalfE, cls_bot, fillerHalfOf]
  | and cs =>
      simp only [defClauses, List.filterMap_append, List.filterMap_map, Function.comp_def,
        cls_sub, Option.bind_some, List.filterMap_cons, cls_conj, conjItem_filler,
        List.filterMap_nil, fillerHalfE]
      simp [fillerHalfOf]
  | some r c =>
      simp [defClauses, fillerHalfE, cls_roleHalf, cls_fillerHalf, cls_exLeft, fillerHalfOf]

theorem core_halves (k : ECore) :
    (coreClauses U RU k).filterMap (fun cl => (classifyClause cl).bind roleHalfOf) = [] ∧
    (coreClauses U RU k).filterMap (fun cl => (classifyClause cl).bind fillerHalfOf) = [] := by
  match k with
  | .sub c d => simp [coreClauses, cls_sub, roleHalfOf, fillerHalfOf]
  | .role [] s => simp [coreClauses, cls_refl, roleHalfOf, fillerHalfOf]
  | .role [r] s => simp [coreClauses, cls_roleSub, roleHalfOf, fillerHalfOf]
  | .role (r :: b :: t) s => simp [coreClauses, cls_chain, roleHalfOf, fillerHalfOf]

theorem chain_halves (L : List IRI) :
    (chainDef RU L).filterMap (fun cl => (classifyClause cl).bind roleHalfOf) = [] ∧
    (chainDef RU L).filterMap (fun cl => (classifyClause cl).bind fillerHalfOf) = [] := by
  match L with
  | a :: b :: t => simp [chainDef, cls_chain, roleHalfOf, fillerHalfOf]
  | [] | [_] => simp [chainDef]

theorem core_roleHalves (k : ECore) :
    (coreClauses U RU k).filterMap (fun cl => (classifyClause cl).bind roleHalfOf) = [] :=
  (core_halves U RU k).1
theorem core_fillerHalves (k : ECore) :
    (coreClauses U RU k).filterMap (fun cl => (classifyClause cl).bind fillerHalfOf) = [] :=
  (core_halves U RU k).2
theorem chain_roleHalves (L : List IRI) :
    (chainDef RU L).filterMap (fun cl => (classifyClause cl).bind roleHalfOf) = [] :=
  (chain_halves RU L).1
theorem chain_fillerHalves (L : List IRI) :
    (chainDef RU L).filterMap (fun cl => (classifyClause cl).bind fillerHalfOf) = [] :=
  (chain_halves RU L).2

theorem roleHalfE_key {e : ELExpr} {x : Nat} (hx : x ∈ (roleHalfE U RU e).map (·.1)) :
    x = U.idxOf e := by
  cases e <;> simp [roleHalfE] at hx; exact hx

theorem roleHalfE_keys (e : ELExpr) :
    (roleHalfE U RU e).map (·.1) = (fillerHalfE U e).map (·.1) := by
  cases e <;> rfl

theorem roleHalfE_diag {e : ELExpr} {t : H} (ht : t ∈ roleHalfE U RU e) : t.2.1 = t.1 := by
  cases e <;> simp [roleHalfE] at ht; subst ht; rfl

theorem fillerHalfE_diag {e : ELExpr} {t : H} (ht : t ∈ fillerHalfE U e) : t.2.1 = t.1 := by
  cases e <;> simp [fillerHalfE] at ht; subst ht; rfl

end Source

/-- **Recognizer totality on KM's clausification.** Every clause set that
`kmClausify` produces is accepted by the recognizer: every clause is in the
table, and every Skolem function has exactly one role half and one filler half
with the same body concept. -/
theorem recognizeEL_kmClausify {O : Ontology} {requested : List IRI} {K : KMClauses}
    (h : kmClausify O requested = some K) (named : List Nat) :
    (recognizeEL named K.clauses).isSome = true := by
  unfold kmClausify at h
  rcases hd : desugarAll O.axioms with _ | es
  · simp [hd] at h
  simp only [hd, Option.map_some, Option.some.injEq] at h
  subst h
  simp only
  set U := univ requested es
  set RU := runiv U es
  set src := U.flatMap (defClauses U RU) ++ es.flatMap (coreClauses U RU) ++
    RU.flatMap (chainDef RU) with hsrc
  have hall : ∀ cl ∈ src, (classifyClause cl).isSome := by
    intro cl hcl
    simp only [src, List.mem_append, List.mem_flatMap] at hcl
    rcases hcl with (⟨e, _, hcl⟩ | ⟨k, _, hcl⟩) | ⟨L, _, hcl⟩
    · exact def_classify U RU e cl hcl
    · exact core_classify U RU k cl hcl
    · exact chain_classify RU L cl hcl
  have hroles : collectRoleHalves (src.filterMap classifyClause) =
      U.flatMap (roleHalfE U RU) := by
    rw [collectRoleHalves_eq_collectRoleHalvesTR, collectRoleHalvesTR, List.filterMap_filterMap]
    simp [src, List.filterMap_append, List.filterMap_flatMap, def_roleHalves, core_roleHalves,
      chain_roleHalves]
  have hfillers : collectFillerHalves (src.filterMap classifyClause) =
      U.flatMap (fillerHalfE U) := by
    rw [collectFillerHalves_eq_collectFillerHalvesTR, collectFillerHalvesTR,
      List.filterMap_filterMap]
    simp [src, List.filterMap_append, List.filterMap_flatMap, def_fillerHalves,
      core_fillerHalves, chain_fillerHalves]
  have hk : (U.flatMap (roleHalfE U RU)).map (·.1) = (U.flatMap (fillerHalfE U)).map (·.1) := by
    rw [List.map_flatMap, List.map_flatMap]
    congr 1
    funext e
    exact roleHalfE_keys U RU e
  have hnd : ((U.flatMap (roleHalfE U RU)).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun e _ => by cases e <;> simp [roleHalfE], ?_⟩
    refine (univ_nodup (req := requested) (es := es)).imp_of_mem ?_
    intro a b ha _ hab x hxa hxb
    rw [roleHalfE_key U RU hxa] at hxb
    exact hab ((List.idxOf_inj ha).mp (roleHalfE_key U RU hxb))
  have hr : ∀ t ∈ U.flatMap (roleHalfE U RU), t.2.1 = t.1 := by
    intro t ht
    obtain ⟨e, _, ht⟩ := List.mem_flatMap.mp ht
    exact roleHalfE_diag U RU ht
  have hf : ∀ t ∈ U.flatMap (fillerHalfE U), t.2.1 = t.1 := by
    intro t ht
    obtain ⟨e, _, ht⟩ := List.mem_flatMap.mp ht
    exact fillerHalfE_diag U ht
  obtain ⟨cls, hcls⟩ := Option.isSome_iff_exists.mp (buildNF3Clauses_isSome hk hnd hr hf)
  unfold recognizeEL
  rw [parseSource_of_all src hall]
  simp only [recognizeItems, hroles, hfillers, hcls, Option.isSome_some]

#print axioms recognizeEL_kmClausify

/-! ## The clausification answers on every OWL EL ontology -/

theorem ofCEList_isSome : ∀ {cs : List ClassExpr}, (∀ c ∈ cs, (ofCE c).isSome) →
    (ofCEList cs).isSome
  | [], _ => rfl
  | c :: cs, h => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h c List.mem_cons_self)
      obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp
        (ofCEList_isSome (fun d hd => h d (List.mem_cons_of_mem _ hd)))
      simp [ofCEList, he, hes]

theorem ofCE_isSome : ∀ (c : ClassExpr), c.isEL = true → (ofCE c).isSome
  | .cls _, _ => rfl
  | .thing, _ => rfl
  | .nothing, _ => rfl
  | .and cs, h => by
      have hall : ∀ c ∈ cs, c.isEL = true := by
        rw [ClassExpr.isEL] at h
        simpa using h
      obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp
        (ofCEList_isSome (fun c hc => ofCE_isSome c (hall c hc)))
      simp [ofCE, hes]
  | .some r c, h => by
      cases r with
      | named r =>
          rw [ClassExpr.isEL] at h
          simp only [ObjProp.isNamed, Bool.true_and] at h
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (ofCE_isSome c h)
          simp [ofCE, he]
      | inv _ | top | bot => simp [ClassExpr.isEL, ObjProp.isNamed] at h
  | .or _, h | .not _, h | .all _ _, h | .oneOf _, h | .hasValue _ _, h
  | .hasSelf _, h | .min _ _ _, h | .max _ _ _, h | .exact _ _ _, h
  | .dataSome _ _, h | .dataAll _ _, h | .dataHasValue _ _, h
  | .dataMin _ _ _, h | .dataMax _ _ _, h | .dataExact _ _ _, h => by
      simp [ClassExpr.isEL] at h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)

theorem eCore_sub_isSome {c d : ClassExpr} (hc : (ofCE c).isSome) (hd : (ofCE d).isSome) :
    (eCore (.sub c d)).isSome := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hd
  simp [eCore, he, hf]

theorem eCores_isSome : ∀ {ks : List Core}, (∀ k ∈ ks, (eCore k).isSome) → (eCores ks).isSome
  | [], _ => rfl
  | k :: ks, h => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (h k List.mem_cons_self)
      obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp
        (eCores_isSome (fun j hj => h j (List.mem_cons_of_mem _ hj)))
      simp [eCores, he, hes]

theorem namedIRIs_isSome : ∀ {rs : List ObjProp}, rs.all ObjProp.isNamed = true →
    (namedIRIs rs).isSome
  | [], _ => rfl
  | .named r :: rs, h => by
      simp only [List.all_cons, ObjProp.isNamed, Bool.true_and] at h
      obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp (namedIRIs_isSome h)
      simp [namedIRIs, hns]
  | .inv _ :: _, h | .top :: _, h | .bot :: _, h => by simp [ObjProp.isNamed] at h

theorem mem_pairsOf {α : Type} : ∀ {l : List α} {p : α × α}, p ∈ pairsOf l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [pairsOf] at h
  | a :: t, p, h => by
      simp only [pairsOf, List.mem_append, List.mem_map] at h
      rcases h with ⟨b, hb, rfl⟩ | h
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
      · obtain ⟨h1, h2⟩ := mem_pairsOf h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem ofCE_pair_isSome {c d : ClassExpr} (hc : c.isEL = true) (hd : d.isEL = true) :
    (ofCE (.and [c, d])).isSome := by
  obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp (ofCEList_isSome (cs := [c, d]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ofCE_isSome _ hc
    · exact ofCE_isSome _ hd))
  simp [ofCE, hes]

theorem desugar_ok (ax : Axiom) (h : ax.isEL = true) :
    ∃ ks, desugar ax = some ks ∧ (eCores ks).isSome := by
  cases ax
  case subClassOf c d =>
    simp only [Axiom.isEL, Bool.and_eq_true] at h
    refine ⟨_, rfl, eCores_isSome ?_⟩
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    exact eCore_sub_isSome (ofCE_isSome c h.1) (ofCE_isSome d h.2)
  case equivalentClasses cs =>
    simp only [Axiom.isEL, List.all_eq_true] at h
    refine ⟨_, rfl, eCores_isSome ?_⟩
    intro k hk
    simp only [List.mem_flatMap, List.mem_map] at hk
    obtain ⟨c, hc, d, hd, rfl⟩ := hk
    exact eCore_sub_isSome (ofCE_isSome c (h c hc)) (ofCE_isSome d (h d hd))
  case disjointClasses cs =>
    simp only [Axiom.isEL, List.all_eq_true] at h
    refine ⟨_, rfl, eCores_isSome ?_⟩
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h1, h2⟩ := mem_pairsOf hp
    exact eCore_sub_isSome (ofCE_pair_isSome (h _ h1) (h _ h2)) rfl
  case domain r c =>
    cases r with
    | named r =>
        simp only [Axiom.isEL, ObjProp.isNamed, Bool.true_and] at h
        refine ⟨_, rfl, eCores_isSome ?_⟩
        intro k hk
        simp only [List.mem_singleton] at hk
        subst hk
        exact eCore_sub_isSome rfl (ofCE_isSome c h)
    | inv _ | top | bot => simp [Axiom.isEL, ObjProp.isNamed] at h
  case subObjectPropertyOf rs r =>
    cases r with
    | named s =>
        simp only [Axiom.isEL, ObjProp.isNamed, Bool.and_true, Bool.and_eq_true] at h
        obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp (namedIRIs_isSome h.2)
        exact ⟨[.role ns s], by simp [desugar, hns], rfl⟩
    | inv _ | top | bot => simp [Axiom.isEL, ObjProp.isNamed] at h
  case equivalentObjectProperties rs =>
    simp only [Axiom.isEL] at h
    obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp (namedIRIs_isSome h)
    refine ⟨ns.flatMap fun r => ns.map fun s => .role [r] s, by simp [desugar, hns],
      eCores_isSome ?_⟩
    intro k hk
    simp only [List.mem_flatMap, List.mem_map] at hk
    obtain ⟨_, _, _, _, rfl⟩ := hk
    rfl
  case transitive r =>
    cases r with
    | named r => exact ⟨_, rfl, rfl⟩
    | inv _ | top | bot => simp [Axiom.isEL, ObjProp.isNamed] at h
  case reflexive r =>
    cases r with
    | named r => exact ⟨_, rfl, rfl⟩
    | inv _ | top | bot => simp [Axiom.isEL, ObjProp.isNamed] at h
  case declareClass => exact ⟨_, rfl, rfl⟩
  case declareObjectProperty => exact ⟨_, rfl, rfl⟩
  case declareDataProperty => exact ⟨_, rfl, rfl⟩
  case declareNamedIndividual => exact ⟨_, rfl, rfl⟩
  case declareDatatype => exact ⟨_, rfl, rfl⟩
  case declareAnnotationProperty => exact ⟨_, rfl, rfl⟩
  all_goals simp [Axiom.isEL] at h

theorem desugarAll_isSome : ∀ {axs : List Axiom}, (∀ ax ∈ axs, ax.isEL = true) →
    (desugarAll axs).isSome
  | [], _ => rfl
  | ax :: axs, h => by
      obtain ⟨ks, hks, hes⟩ := desugar_ok ax (h ax List.mem_cons_self)
      obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp hes
      obtain ⟨rest, hrest⟩ := Option.isSome_iff_exists.mp
        (desugarAll_isSome (fun b hb => h b (List.mem_cons_of_mem _ hb)))
      simp [desugarAll, hks, hrest, hes]

/-- KM's clausification answers on every OWL EL ontology. -/
theorem kmClausify_isSome {O : Ontology} (hEL : O.isEL = true) (requested : List IRI) :
    (kmClausify O requested).isSome := by
  have h : ∀ ax ∈ O.axioms, ax.isEL = true := by
    simpa [Ontology.isEL, List.all_eq_true] using hEL
  obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp (desugarAll_isSome h)
  simp [kmClausify, hes]

open ContextCalculus.ELAlgorithm (clauseELClassify clauseELBit)
open ContextCalculus.ELWorklist (WS)

/-- **The EL pipeline through KM's translation answers on every OWL EL
ontology**, and (by `kmClassify_exact`) every published bit between requested
classes is OWL 2 direct-semantics subsumption. -/
theorem kmClassify_total_exact {O : Ontology} (hEL : O.isEL = true) (requested : List IRI) :
    ∃ K R ws, kmClassify O requested = some (K, R, ws) ∧
      ∀ a ∈ requested, ∀ b ∈ requested,
        (clauseELBit (requested.map fun a => K.U.idxOf (.cls a)) R
          (K.U.idxOf (.cls a)) (K.U.idxOf (.cls b)) = true ↔ OWL.EntailsSub O a b) := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (kmClausify_isSome hEL requested)
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (recognizeEL_kmClausify hK (requested.map fun a => K.U.idxOf (.cls a)))
  have h : kmClassify O requested =
      some (K, R, ELWorklist.classify R.top R.bottom (requested.map fun a => K.U.idxOf (.cls a))
        R.ontology) := by
    simp [kmClassify, hK, clauseELClassify, hR]
  exact ⟨K, R, _, h, fun a ha b hb => kmClassify_exact h ha hb⟩

#print axioms kmClausify_isSome
#print axioms kmClassify_total_exact

end ContextCalculus.ELKMClausifyTotal
