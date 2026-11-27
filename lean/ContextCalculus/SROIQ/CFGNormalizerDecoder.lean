import ContextCalculus.SROIQ.CFGNormalizerProvenance
import ContextCalculus.SROIQ.CFGRegularTransport

/-! Decode actual structural-normalizer role indices through their proved
meaning table, not through an assumed equality of source and target indices. -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend
open SRI (RoleT)
variable {m : Nat} [NeZero m]

noncomputable def decodeIRI (s : IRI) : Fin m :=
  if h : ∃ i : Fin m, Source.roleName i = s then Classical.choose h else 0

theorem decodeIRI_name (i : Fin m) : decodeIRI (Source.roleName i) = i := by
  unfold decodeIRI
  rw [dif_pos ⟨i,rfl⟩]
  exact (Source.name_injective "urn:cfg:role:") (Classical.choose_spec (show ∃ j, Source.roleName j = Source.roleName i from ⟨i,rfl⟩))

def iriAt (b : EL.St) (k : Nat) : IRI := (b.rdefs[k]?.getD []).headD ""

noncomputable def decodeNat (b : EL.St) : RoleT Nat → RoleT (Fin m)
  | .pos k => .pos (decodeIRI (iriAt b k))
  | .inv k => .inv (decodeIRI (iriAt b k))

def raw {q : Nat} : RoleT (Fin q) → RoleT Nat
  | .pos k => .pos k.val
  | .inv k => .inv k.val

noncomputable def decodeFin (b : EL.St) {q : Nat} (R : RoleT (Fin q)) : RoleT (Fin m) :=
  decodeNat b (raw R)

theorem decodeFin_flip (b : EL.St) {q : Nat} (R : RoleT (Fin q)) :
    decodeFin (m := m) b R.flip = (decodeFin b R).flip := by cases R <;> rfl

theorem decode_roleOK {b : EL.St} (hb : EL.WF b) (R : RoleT (Fin m)) {S : RoleT Nat}
    (h : SRIT.RoleOK b (Source.prop R) S) : decodeNat b S = R := by
  obtain ⟨k,hk,rfl⟩ := h
  have hd := hb.rmap _ _ hk
  cases R <;> simp only [Source.prop,EL.propIRI,SRIT.mkRT] at hd ⊢
  all_goals simp [decodeNat,iriAt,hd,decodeIRI_name]

theorem roleOK_unique {b : EL.St} {p : ObjProp} {R S : RoleT Nat}
    (hR : SRIT.RoleOK b p R) (hS : SRIT.RoleOK b p S) : R = S := by
  obtain ⟨r,hr,rfl⟩ := hR
  obtain ⟨s,hs,rfl⟩ := hS
  have he := Option.some.inj (hr.symm.trans hs)
  subst s
  rfl

theorem finRT_raw {q : Nat} {R : RoleT Nat} {S : RoleT (Fin q)}
    (h : SRIT.finRT q R = some S) : raw S = R := by
  cases R <;> simp only [SRIT.finRT] at h
  all_goals split at h
  all_goals first | (cases h; rfl) | (simp at h)

theorem finRTs_raw {q : Nat} {rs : List (RoleT Nat)} {ss : List (RoleT (Fin q))}
    (h : SRIT.finRTs q rs [] = some ss) : ss.map raw = rs := by
  obtain ⟨l,he,hp⟩ := SRIT.finRTs_spec q rs [] ss h
  simp only [List.reverse_nil,List.nil_append] at he
  subst ss
  clear h
  induction hp with
  | nil => rfl
  | cons hr hp ih => simp only [List.map_cons,finRT_raw hr,ih]

def SourceChain (O : SRIQ.Ontology (Fin 4) (Fin m)) (ps : List ObjProp) (p : ObjProp) : Prop :=
  ps = [p] ∨ ∃ body S, SRIQ.Clause.chain body S ∈ O ∧ ps = body.map Source.prop ∧ p = Source.prop S

private theorem decode_pairs {b : EL.St} (hb : EL.WF b)
    {rs : List (RoleT (Fin m))} {ss : List (RoleT Nat)}
    (h : List.Forall₂ (SRIT.RoleOK b) (rs.map Source.prop) ss) : ss.map (decodeNat b) = rs := by
  induction rs generalizing ss with
  | nil => cases h; rfl
  | cons R rs ih =>
    cases h with
    | cons hr ht => simp only [List.map_cons,decode_roleOK hb R hr,ih ht]

theorem translated_chain_decode {axs : List Axiom} {s : SRIQT.St}
    {O : SRIQ.Ontology (Fin 4) (Fin m)} (hs : SRIQT.WF s)
    (hp : Provenance axs s) (ha : AxiomsShape (SourceChain O) axs)
    {n q : Nat} {cl : SRIQT.QC} {body : List (RoleT (Fin q))} {S : RoleT (Fin q)}
    (hcl : cl ∈ s.out) (hf : SRIQT.toFin n q cl = some (.chain body S)) :
    body = [S] ∨ SRIQ.Clause.chain (body.map (decodeFin s.b)) (decodeFin s.b S) ∈ O := by
  cases cl with
  | gci xs ys => simp only [SRIQT.toFin] at hf; split at hf <;> simp at hf
  | exRight A R B | allRight A R B | atLeast A k R B | atMost A k R B =>
    simp only [SRIQT.toFin] at hf
    split at hf
    · split at hf
      · cases hR : SRIT.finRT q R <;> simp [hR] at hf
      · simp at hf
    · simp at hf
  | chain rs R =>
    simp only [SRIQT.toFin] at hf
    cases hrs : SRIT.finRTs q rs [] with
    | none => simp [hrs] at hf
    | some bs =>
      cases hR : SRIT.finRT q R with
      | none => simp [hR] at hf
      | some G =>
        simp only [hrs,hR,Option.some.injEq,SRIQ.Clause.chain.injEq] at hf
        obtain ⟨rfl,rfl⟩ := hf
        obtain ⟨ps,p,hm,hps,hp⟩ := hp _ _ hcl
        rcases (ha _ hm).2 ps p rfl with he | ⟨old,head,ho,rfl,rfl⟩
        · subst ps
          cases hps with
          | cons hfirst htail =>
            cases htail
            have he := roleOK_unique hfirst hp
            subst R
            simp only [SRIT.finRTs,hR,SRIT.finRTs,List.reverse_cons,List.reverse_nil,List.nil_append] at hrs
            simp only [Option.some.injEq] at hrs
            exact Or.inl hrs.symm
        · right
          have hb := decode_pairs hs.b hps
          have hr := decode_roleOK hs.b head hp
          have hb' := finRTs_raw hrs
          have hr' := finRT_raw hR
          have hm : bs.map (decodeFin (m := m) s.b) = old := by
            simpa only [List.map_map,Function.comp_def,decodeFin] using
              (congrArg (List.map (decodeNat (m := m) s.b)) hb').trans hb
          rw [hm]
          simpa only [decodeFin,hr',hr] using ho

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.translated_chain_decode
