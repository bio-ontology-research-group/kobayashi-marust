import ContextCalculus.CBAlg.RedirectEq

/-!
# Non-vacuity of `RedirectEq.redirectE_model`

The clauses of `C ⊑ ∃ev.B1`, `C ⊑ ∃ev.B2`, `C ⊑ ≤ 1 ev`, `C ⊑ ∃man.{s}`
(KM's form: `C(x) → ev(x, f₁)`, `C(x) → B1(f₁)`, `C(x) → ev(x, f₂)`,
`C(x) → B2(f₂)`, `C(x) → man(x, f_m)`, `C(x) → N(f_m)` with `N = {s}`, and
the at-most clause `C(x) ∧ ev(x, z₀) ∧ ev(x, z₁) → z₀ ≈ z₁`), and a
realisation with the query element `c` (anonymous, in `C`), its child `k`
(the merged successor: `f₂ ↦ f₁` in the context of `c`), and the individual
`s` (`f_m ↦ s`: the anonymous `c` carries the ground role atom
`man(x, s)`, the edge into a nominal that `RealEOK.nn` is about).

* `hok`: every field of `RealEOK`; `hshape`: every clause has `EShape`.
* **`nv_model`**: `redirectE_model` applies: a model of the clauses with
  equality and the exact nominal semantics, in which `f₁(c)` and `f₂(c)`
  are one element carrying `B1` and `B2`, and `c` has the individual `s` as
  its `man`-successor.
-/

namespace ContextCalculus.CBAlg.NVRedirectEq

open ContextCalculus.CBAlg ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect
  ContextCalculus.CBAlg.RedirectEq

inductive Fk | f1 | f2 | fm
  deriving DecidableEq, Fintype
inductive Cn | C | B1 | B2 | N
  deriving DecidableEq, Fintype
inductive Rl | ev | man
  deriving DecidableEq, Fintype
inductive El | c | k | s
  deriving DecidableEq, Fintype

/-- The valuations as a `Bool` function. -/
def Vb : El → XA Fk Cn Rl Unit → Bool
  | _, .g B _ => decide (B = .N)
  | .c, .l (.cx .C) => true
  | .c, .l (.out .ev (.f .f1)) => true
  | .c, .l (.cn .B1 (.f .f1)) => true
  | .c, .l (.cn .B2 (.f .f1)) => true
  | .c, .ro .man _ => true
  | .k, .l (.cx .B1) => true
  | .k, .l (.cx .B2) => true
  | .k, .l (.cn .C .y) => true
  | .k, .l (.inn .ev .y) => true
  | .s, .l (.cx .N) => true
  | _, _ => false

def nxr : El → Fk → NX Fk Unit
  | .c, .f2 => .f .f1
  | .c, .fm => .o ()
  | _, i => .f i

def rr : RealE Fk Cn Rl Unit El where
  V e a := Vb e a = true
  nx := nxr
  next _ _ := .k
  par
    | .k => .c
    | e => e
  ind _ := .s
  gc B _ := B = .N
  gr _ _ _ := False

def cl1 : OClauseE Fk Cn Rl := ⟨[.cx .C], [.out .ev (.f .f1)], [], []⟩
def cl2 : OClauseE Fk Cn Rl := ⟨[.cx .C], [.cn .B1 (.f .f1)], [], []⟩
def cl3 : OClauseE Fk Cn Rl := ⟨[.cx .C], [.out .ev (.f .f2)], [], []⟩
def cl4 : OClauseE Fk Cn Rl := ⟨[.cx .C], [.cn .B2 (.f .f2)], [], []⟩
def cl5 : OClauseE Fk Cn Rl := ⟨[.cx .C], [.out .man (.f .fm)], [], []⟩
def cl6 : OClauseE Fk Cn Rl := ⟨[.cx .C], [.cn .N (.f .fm)], [], []⟩
/-- `C ⊑ ≤ 1 ev`. -/
def cl7 : OClauseE Fk Cn Rl := ⟨[.cx .C, .out .ev (.z 0), .out .ev (.z 1)], [], [(.z 0, .z 1)], []⟩

def Ob : List (OClauseE Fk Cn Rl) := [cl1, cl2, cl3, cl4, cl5, cl6, cl7]

theorem one_unit {B : Cn} {a : OA Fk Cn Rl} (ha : ∀ j, a.term? ≠ some (.z j)) :
    One (⟨[.cx B], [a], [], []⟩ : OClauseE Fk Cn Rl) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro x hx j hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [OA.term?] at hj
    · exact absurd hj (ha j)
  · rintro ⟨g, hg, hg0⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact hg0.elim

theorem one_16 : ∀ oc ∈ [cl1, cl2, cl3, cl4, cl5, cl6], One oc := by
  intro oc hoc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact one_unit (fun j h => by simp [OA.term?] at h)

theorem not_one7 : ¬ One cl7 := fun h => by simpa [cl7] using h.heq

theorem eshape_unit {B : Cn} {a : OA Fk Cn Rl} (ha : ∀ j, a.term? ≠ some (.z j)) :
    EShape (⟨[.cx B], [a], [], []⟩ : OClauseE Fk Cn Rl) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; rfl
  · intro x hx j hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [OA.term?] at hj
    · exact absurd hj (ha j)
  · intro q hq; simp at hq
  · intro x hx y hy j hxj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hxj.elim

theorem hshape : ∀ oc ∈ Ob, EShape oc := by
  intro oc hoc
  simp only [Ob, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals exact eshape_unit (fun j h => by simp [OA.term?] at h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [cl7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  · intro x hx j hj
    simp only [cl7, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp [OA.term?] at hj
    · simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj
      subst hj; exact ⟨.out .ev (.z 0), by simp [cl7], rfl⟩
    · simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj
      subst hj; exact ⟨.out .ev (.z 1), by simp [cl7], rfl⟩
  · intro q hq j hj
    simp only [cl7, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rcases hj with hj | hj <;> simp only [OT.z.injEq] at hj <;> subst hj
    · exact ⟨.out .ev (.z 0), by simp [cl7], rfl⟩
    · exact ⟨.out .ev (.z 1), by simp [cl7], rfl⟩
  · intro x hx y hy j hxj hyj
    simp only [cl7, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [OA.guards]

/-- The nominal `{s}` is the class `N`. -/
def nomr : Unit → Cn := fun _ => .N

theorem hasF_k (i : Fk) : ¬ HasF (rr.V .k) i := by
  rintro ⟨a, ha, hv⟩
  rcases a with B | ⟨B, _ | j⟩ | ⟨R, _ | j⟩ | ⟨R, _ | j⟩
  all_goals first
    | (simp [LA.isF] at ha; done)
    | (cases B <;> simp [rr, Vb] at hv; done)
    | (cases R <;> cases j <;> simp [rr, Vb] at hv; done)

theorem hasF_s (i : Fk) : ¬ HasF (rr.V .s) i := by
  rintro ⟨a, ha, hv⟩
  rcases a with B | ⟨B, _ | j⟩ | ⟨R, _ | j⟩ | ⟨R, _ | j⟩
  all_goals first
    | (simp [LA.isF] at ha; done)
    | (cases B <;> simp [rr, Vb] at hv; done)
    | (cases R <;> cases j <;> simp [rr, Vb] at hv; done)

theorem body_c {oc : OClauseE Fk Cn Rl} (hoc : oc ∈ Ob) : OA.cx .C ∈ oc.body := by
  simp only [Ob, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cl1, cl2, cl3, cl4, cl5, cl6, cl7]

theorem at_c {e : El} (h : rr.V e (.l (.cx .C))) : e = .c := by
  cases e <;> simp_all [rr, Vb]

/-- The local atom `ev(x, t)` at `c` holds only for `t = f₁`. -/
theorem ev_c {t : NX Fk Unit} (h : rr.V .c (atO .ev t)) : t = .f .f1 := by
  rcases t with _ | j | o
  · simp [rr, Vb, atO] at h
  · cases j <;> simp_all [rr, Vb, atO]
  · simp [rr, Vb, atO] at h

theorem hok : RealEOK Ob nomr rr where
  gnd := by intro e B o; cases e <;> cases B <;> simp [rr, Vb]
  rootC := by intro o B; cases B <;> simp [rr, Vb]
  rootRo := by intro o R o'; cases R <;> simp [rr, Vb]
  rootRi := by intro o R o'; cases R <;> simp [rr, Vb]
  childNR := by intro e i o _; simp [rr]
  rep := by intro e i j h; cases e <;> cases i <;> simp_all [rr, nxr] <;> subst h <;> rfl
  parOK := by
    intro e i hi hf
    cases e
    · cases i
      · rfl
      · simp [rr, nxr] at hi
      · simp [rr, nxr] at hi
    · exact absurd hf (hasF_k i)
    · exact absurd hf (hasF_s i)
  yOK := by intro e i h; cases e <;> cases i <;> simp [rr, nxr] at h
  ifc := by
    intro e i hi hf
    cases e
    · cases i
      · refine ⟨fun B => ?_, fun B => ?_, fun R => ?_, fun R => ?_⟩ <;>
          first | (cases B <;> simp [rr, Vb]) | (cases R <;> simp [rr, Vb])
      · simp [rr, nxr] at hi
      · simp [rr, nxr] at hi
    · exact absurd hf (hasF_k i)
    · exact absurd hf (hasF_s i)
  nomExact := by intro o o'; simp [rr, nomr]
  nonRoot := by
    intro e he o
    cases e
    · simp [rr, Vb, nomr]
    · simp [rr, Vb, nomr]
    · exact absurd rfl (he ())
  loc := by
    intro e oc hoc σ _ hb
    have hc := at_c (hb _ (body_c hoc))
    subst hc
    simp only [Ob, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact Or.inl ⟨_, List.mem_singleton_self _,
      by simp [RealE.inst, RealE.tgt, rr, nxr, atO, atC, Vb]⟩)
    have h0 := ev_c (hb (.out .ev (.z 0)) (by simp [cl7]))
    have h1 := ev_c (hb (.out .ev (.z 1)) (by simp [cl7]))
    refine Or.inr (Or.inl ⟨(.z 0, .z 1), by simp [cl7], ?_⟩)
    simp only [RealE.tgt] at h0 h1 ⊢
    rw [h0, h1]
  inv := by
    intro e oc hoc _ o hb
    have := hb _ (body_c hoc)
    simp [invX, rr, Vb] at this
  nn := by
    intro oc hoc hno g hg n o _
    refine ⟨fun R j _ hv => by simp [rr, Vb] at hv, fun R j hgR _ => ?_⟩
    subst hgR
    simp only [Ob, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cl1, cl2, cl3, cl4, cl5, cl6, cl7] at hg

/-- **Non-vacuity of `redirectE_model`.**  The model satisfies the clauses
with equality and the nominal semantics; `f₁(c)` and `f₂(c)` are one element
carrying `B1` and `B2` (the merge), and `c`'s `man`-successor is the
individual `s` (an anonymous element pointing into a nominal). -/
theorem nv_model :
    ModelE rr.interp Ob ∧ (∀ o e, rr.interp.conc (nomr o) e ↔ e = rr.ind o) ∧
      rr.interp.fn .f1 .c = rr.interp.fn .f2 .c ∧ rr.interp.conc .B1 (rr.interp.fn .f2 .c) ∧
      rr.interp.conc .B2 (rr.interp.fn .f2 .c) ∧ rr.interp.role .man .c (rr.ind ()) := by
  obtain ⟨hm, hn, -, -⟩ := redirectE_model hshape hok
  refine ⟨hm, hn, rfl, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨(), rfl, ?_⟩))⟩ <;> simp [RealE.interp, RealE.den, rr, nxr, Vb]

/-- The anonymous `c` does carry a ground role atom into the individual:
`RealEOK.nn` is not vacuous here. -/
theorem nv_anon_edge : Anon rr .c ∧ rr.V .c (.ro .man ()) :=
  ⟨fun _ h => by simp [rr] at h, by simp [rr, Vb]⟩

end ContextCalculus.CBAlg.NVRedirectEq
