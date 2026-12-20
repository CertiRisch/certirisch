import Risch.GCRoute.Bridge

/-!
# ADR 0065 C7a: `toXY`'s source is defined where `e` is (helper for C7a-S0 `bridge3`)

`gc_bridge` evaluates `fracGC`'s fraction with the independence of `1, …, wⁿ⁻¹` (from Eisenstein's witness): an element
`≢ 0` modulo `wⁿ − T` is then nonzero at `w`. C7a's form 3 has no such witness (the curve may be reducible; the runs
refuse it), so `bridge3` evaluates through definedness instead: every inverse in `toXY`'s source has a nonzero
argument at the routed `(X, y, θ)` (`XYDef`), from `e.Defined` (`tr_def`, `assemble_def`, `toXY_g0_def`), and
`fracGC`'s denominator is then nonzero at `w` (`fracGC_eval_def`).

`toXY_g0_def` restates `toXY_sound`'s conclusion on the `g0` route for the same `y`, `θ`, adding `XYDef` (known debt
2026-12-19-c7a-toxy-def: `toXY_sound` is pinned, so the conjunction is restated rather than extended).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial
open scoped Differential

namespace Risch.C7a

open Risch Risch.Build Risch.Route Risch.G0 Risch.GCRoute

/-- Every inverse in `f` has a nonzero argument at `(x, y, θ)`. -/
def XYDef {L : Type u} [Field L] (x y : L) (θ : ℕ → L) : XYExpr → Prop
  | .x | .y | .gen _ | .rat _ => True
  | .add a b | .mul a b => XYDef x y θ a ∧ XYDef x y θ b
  | .neg a | .pow a _ => XYDef x y θ a
  | .inv a => XYDef x y θ a ∧ a.eval x y θ ≠ 0

section Tr

variable {L : Type u} [Field L] [Differential L]

lemma zpowXY_def {x y : L} {θ : ℕ → L} {v : XYExpr} (hv : XYDef x y θ v) (k : ℤ)
    (h0 : k < 0 → v.eval x y θ ≠ 0) : XYDef x y θ (zpowXY v k) := by
  unfold zpowXY
  split_ifs with hk
  · exact hv
  · exact ⟨hv, by simp only [XYExpr.eval]; exact pow_ne_zero _ (h0 (by omega))⟩

/-- **`tr` keeps definedness:** with a value-preserving table of defined entries, `tr env e` is defined where `e` is
(as `tr_eval`). -/
theorem tr_def (S : ExpLog L) (X y : L) (θ : ℕ → L) (env : List (Expr × XYExpr))
    (henv : ∀ p ∈ env, p.2.eval X y θ = p.1.eval S X) (hd : ∀ p ∈ env, XYDef X y θ p.2) :
    ∀ (e : Expr), e.Defined S X → ∀ v : XYExpr, tr env e = some v → XYDef X y θ v := by
  intro e
  induction e with
  | x => intro _ v h; unfold tr at h; split at h
         · next w hw => cases h; exact hd _ (lookup_mem hw)
         · cases h; trivial
  | rat q => intro _ v h; unfold tr at h; split at h
             · next w hw => cases h; exact hd _ (lookup_mem hw)
             · cases h; trivial
  | add a b iha ihb =>
    intro hde v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      exact ⟨iha hde.1 va ha, ihb hde.2 vb hb⟩
  | mul a b iha ihb =>
    intro hde v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, vb, hb, rfl⟩ := h
      exact ⟨iha hde.1 va ha, ihb hde.2 vb hb⟩
  | neg a iha =>
    intro hde v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact iha hde va ha
  | inv a iha =>
    intro hde v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact ⟨iha hde.1 va ha, by rw [tr_eval S X y θ env henv a va ha]; exact hde.2⟩
  | zpow a k iha =>
    intro hde v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨va, ha, rfl⟩ := h
      exact zpowXY_def (iha hde.1 va ha) k fun hk => by
        rw [tr_eval S X y θ env henv a va ha]; exact hde.2 hk
  | exp a _ =>
    intro _ v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · cases h
  | log a _ =>
    intro _ v h; unfold tr at h; split at h
    · next w hw => cases h; exact hd _ (lookup_mem hw)
    · cases h

end Tr

section Assemble

variable {L : Type u} [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L)

/-- `assemble` keeps the route kind. -/
lemma assemble_kind {e : Expr} {kind : RouteKind} {n : ℕ} {a : Lvl 0} {atoms : List (Expr × XYExpr)}
    {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms θ₀ extra = some p) : p.kind = kind := by
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨_, _, _, _, rfl⟩ := hp
  rfl

lemma assemble_n {e : Expr} {kind : RouteKind} {n : ℕ} {a : Lvl 0} {atoms : List (Expr × XYExpr)}
    {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms θ₀ extra = some p) : p.n = n := by
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨_, _, _, _, rfl⟩ := hp
  rfl

/-- **The assembled source is defined** at `assemble_spec`'s `(X, y, θ)`, given defined atoms (as `assemble_spec`'s
value statement; the step nodes are generators, always defined). -/
theorem assemble_def {e : Expr} (hdef : e.Defined S X) {kind : RouteKind} {n : ℕ} {a : Lvl 0}
    {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem}
    (hp : assemble e kind n a atoms θ₀ extra = some p) (y t0 : L)
    (hatoms : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = q.1.eval S X)
    (hdatoms : ∀ q ∈ atoms,
      XYDef X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) q.2) :
    XYDef X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) p.src.f := by
  set nodes := stepNodes e atoms extra with hnodes
  set off := if θ₀.isSome then 1 else 0 with hoff
  set θ := thetaOf S X nodes off t0 with hθ
  set env := atoms ++ nodes.zipIdx.map fun p => (p.1, XYExpr.gen (p.2 + off)) with henv_def
  unfold assemble at hp
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨steps, hsteps, f, hf, rfl⟩ := hp
  have hnode : ∀ i (s : Expr), nodes[i]? = some s → θ (i + off) = s.eval S X := by
    intro i s hs
    simp [hθ, thetaOf, hs]
  have henv : ∀ q ∈ env, q.2.eval X y θ = q.1.eval S X := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hatoms q hq
    · obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hq
      have := List.mem_zipIdx_iff_getElem?.mp hi
      simp only [XYExpr.eval]
      exact hnode i s this
  have hdenv : ∀ q ∈ env, XYDef X y θ q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hdatoms q hq
    · obtain ⟨⟨s, i⟩, -, rfl⟩ := List.mem_map.mp hq
      trivial
  exact tr_def S X y θ env henv hdenv e hdef f hf

/-- **`k1_of_assemble` with definedness** (its conclusion for the same `y`, `θ`, and `XYDef` of the source). The body
restates `k1_of_assemble`'s (known debt 2026-12-19-c7a-toxy-def). -/
theorem k1_def {e : Expr} (hdef : e.Defined S X) {kind : RouteKind} {n : ℕ}
    {a : Lvl 0} {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr}
    {p : XYProblem} (hp : assemble e kind n a atoms θ₀ extra = some p) (y t0 : L)
    (hext : ∀ l, extra = some l → l ∈ e.subterms)
    (hatoms : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = q.1.eval S X)
    (hdatoms : ∀ q ∈ atoms,
      XYDef X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) q.2)
    (hθ0 : ∀ st, θ₀ = some st →
      StepLawK1 X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) 0 st)
    (hrad : ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = kind.uVal X
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) → y ^ n = ev a)
    (hy : y ≠ 0)
    (hatomK : ∀ q ∈ atoms, ∀ K : Subfield L, X ∈ K → y ∈ K → (θ₀.isSome → t0 ∈ K) →
      q.2.eval X y
        (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) ∈ K)
    (hinside : ∀ t ∈ e.subterms, (atoms.lookup t).isSome = true → ∀ c ∈ t.children,
      ∀ s ∈ c.subterms, isExpLog s = true → (atoms.lookup s).isSome = true ∨ extra = some s)
    (ht0F : θ₀.isSome → t0 ∈ subField S X e) (hyF : y ∈ subField S X e) :
    ∃ (y' : L) (θ : ℕ → L), y' = y ∧
      ((∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y' ^ p.n = ev p.a) ∧ y' ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st → StepLawK1 X y' θ i st) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y' θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y' (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y' (θ '' Set.Iio p.src.steps.length) ⊆ subField S X e)) ∧
      XYDef X y' θ p.src.f := by
  have hD := assemble_def S X hdef hp y t0 hatoms hdatoms
  obtain ⟨hk, hn, ha, hlaw, hbeyond, hf, hlen⟩ := assemble_spec S X hdef hp y t0 hext hatoms hθ0
  set nodes := stepNodes e atoms extra
  set off := if θ₀.isSome then 1 else 0
  set θ := thetaOf S X nodes off t0
  refine ⟨y, θ, rfl, ⟨?_, hy, hlaw, hbeyond, hf, ?_, ?_⟩, hD⟩
  · rw [hk, hn, ha]; exact hrad
  · set K := Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))
    refine subterm_mem_closure S X hdef hp y t0 hext hatoms hθ0 ?_ hinside
    intro q hq
    refine hatomK q hq K (Subfield.subset_closure (Set.mem_insert _ _))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) ?_
    intro hs
    have h0 : θ 0 = t0 := by simp [θ, thetaOf, off, hs]
    rw [← h0]
    apply Subfield.subset_closure
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨0, ?_, rfl⟩)
    show 0 < p.src.steps.length
    rw [hlen]; have : off = 1 := by simp [off, hs]
    omega
  · intro z hz
    rcases hz with rfl | ⟨j, hj, rfl⟩
    · exact hyF
    · by_cases hjo : j < off
      · have hs : θ₀.isSome = true := by
          by_contra h; simp [off, h] at hjo
        have : θ j = t0 := by simp [θ, thetaOf, hjo]
        rw [this]; exact ht0F hs
      · have hj' : j - off < nodes.length := by
          have : j < p.src.steps.length := hj
          rw [hlen] at this; change j < off + nodes.length at this; omega
        have : θ j = nodes[j - off].eval S X := by
          simp [θ, thetaOf, hjo, List.getElem?_eq_getElem hj']
        rw [this]
        have hm : nodes[j - off] ∈ nodes := List.getElem_mem hj'
        rcases stepNodes_mem hm with h | h
        · exact subterm_mem_subField S X h
        · exact subterm_mem_subField S X (hext _ h)

end Assemble

section K1

variable {L : Type u} [Field L] [Differential L]

/-- **`toXY_sound` on the `g0` route, with definedness and the root named** (C7a's form 3; AC4's addition (1)):
`toXY_sound`'s conclusion for `y = exp((1/n)·log A)` (`A` the radicand node) and a `θ`, and every inverse in the
source has a nonzero argument there. -/
theorem toXY_g0_root_u [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ A : Expr, radicand e = some (some (A, p.n)) ∧ A ∈ e.subterms ∧
    ∃ (y : L) (θ : ℕ → L), y = S.E ((((p.n : ℚ)⁻¹ : ℚ) : L) * S.Lg (A.eval S X)) ∧
      ((∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X}))) ∧
      XYDef X y θ p.src.f := by
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    rw [assemble_kind hp] at hk; cases hk
  · simp only [hr, bind, Option.bind_some] at hp
    obtain ⟨hy0, hyn, hyF, ha⟩ := y_facts S X hdef hr
    obtain ⟨hn, hlog, haP, hinv, -⟩ := radAtoms_eval S X hdef hr (fun _ => 0)
    have hradA := fun θ => (radAtoms_eval S X hdef hr θ).2.2.2.2
    set y := S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) with hy
    have hradK : ∀ (θ : ℕ → L), ∀ q ∈ radAtoms e a n, ∀ K : Subfield L, y ∈ K →
        q.2.eval X y θ ∈ K := by
      intro θ q hq K hK
      obtain ⟨t, -, c, -, rfl⟩ := mem_radAtoms hq
      simp only [zpowXY_eval, XYExpr.eval]
      exact K.zpow_mem hK _
    split_ifs at hp with h1 h2 h3
    · -- route `g0`
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      have hpn : p.n = n := assemble_n hp
      have hdat : ∀ q ∈ radAtoms e a n, XYDef X y
          (thetaOf S X (stepNodes e (radAtoms e a n) (some (.log a))) (if (none : Option SrcStep).isSome then 1 else 0)
            0) q.2 := by
        intro q hq
        obtain ⟨t, -, c, -, rfl⟩ := mem_radAtoms hq
        exact zpowXY_def (v := XYExpr.y) (by simp [XYDef]) _ fun _ => hy0
      have hrad' : ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = RouteKind.g0.uVal X
          (thetaOf S X (stepNodes e (radAtoms e a n) (some (.log a))) (if (none : Option SrcStep).isSome then 1 else 0)
            0) → y ^ n = ev av := by
        intro ev hev
        simp only [RouteKind.uVal] at hev
        have := toLvl0_eval S X ev (some (Lvl.x 0)) (fun _ => none)
          (by rintro w ⟨⟩; exact hev) a av (by intro s _ w h; cases h) hav
        rw [this, hyn]
      have hin : ∀ t ∈ e.subterms, ((radAtoms e a n).lookup t).isSome = true → ∀ c ∈ t.children,
          ∀ s ∈ c.subterms, isExpLog s = true → ((radAtoms e a n).lookup s).isSome = true ∨
            some (Expr.log a) = some s := by
        intro t ht htA c hc s' hs' hel
        obtain ⟨v, hv⟩ := mem_of_lookup_isSome htA
        obtain ⟨t', -, c', hr', hq⟩ := mem_radAtoms hv
        cases hq
        rcases inside_rad hr' c hc s' hs' hel with h | h
        · exact Or.inr (by rw [h])
        · rw [List.isEmpty_iff] at h1; rw [h1] at h; cases h
      obtain ⟨y', θ, hyy, hrest⟩ := k1_def S X hdef hp y 0 (by rintro l ⟨⟩; exact hlog) (hradA _) hdat
        (by rintro st ⟨⟩) hrad' hy0 (fun q hq K _ hyK _ => hradK _ q hq K hyK) hin (by simp) hyF
      refine ⟨a, by rw [hpn], ha, y', θ, by rw [hyy, hy, hpn], ?_⟩
      exact hrest
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      rw [assemble_kind hp] at hk; cases hk
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      rw [assemble_kind hp] at hk; cases hk

/-- **`toXY_sound` on the `g0` route, with definedness** (C7a's form 3): `toXY_sound`'s conclusion for the same `y`,
`θ`, and every inverse in the source has a nonzero argument there (`toXY_g0_root_u` without the root's name). -/
theorem toXY_g0_def [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y : L) (θ : ℕ → L),
      ((∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X}))) ∧
      XYDef X y θ p.src.f := by
  obtain ⟨-, -, -, y, θ, -, h⟩ := toXY_g0_root_u e p hp hk S X hdef
  exact ⟨y, θ, h⟩

end K1

/-! ### `fracGC`'s fraction through definedness (no independence of `1, …, wⁿ⁻¹`) -/

section Frac

variable {L : Type*} [Field L] (φ : Lvl 0 →+* L) {n : ℕ} {T Q : Lvl 0} {t : L}

/-- **`fracGC`'s fraction is the source's value, with a nonzero denominator**, where the source is defined (as
`fracGC_eval`, with `XYDef` in place of the independence of `1, …, tⁿ⁻¹`; `t` need not have degree `n`). -/
theorem fracGC_eval_def (hQ : φ Q ≠ 0) (x : L) (hx : φ (Lvl.x 0) = x) (θ : ℕ → L) :
    ∀ (f : XYExpr) (N M : WP), XYDef x (t / φ Q) θ f → fracGC n T Q f = some (N, M) →
      (wP φ M).eval t ≠ 0 ∧ f.eval x (t / φ Q) θ = (wP φ N).eval t / (wP φ M).eval t := by
  intro f
  induction f with
  | x =>
    intro N M _ h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_wP_single, eval_wP_single, map_one, div_one, hx]
    exact ⟨one_ne_zero, rfl⟩
  | y =>
    intro N M _ h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_wP_w, eval_wP_single]
    exact ⟨hQ, rfl⟩
  | gen i => intro N M _ h; simp [fracGC] at h
  | rat q =>
    intro N M _ h
    simp only [fracGC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eval_wP_single, eval_wP_single, map_one, div_one, map_ratCast]
    exact ⟨one_ne_zero, rfl⟩
  | add a b iha ihb =>
    intro N M hd h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;>
      rcases hb : fracGC n T Q b with _ | ⟨nb, mb⟩ <;> simp [fracGC, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma hd.1 ha
    obtain ⟨hmb, eb⟩ := ihb nb mb hd.2 hb
    rw [wP_wMul, eval_mul]
    refine ⟨mul_ne_zero hma hmb, ?_⟩
    rw [XYExpr.eval, ea, eb, wP_wAdd, wP_wMul, wP_wMul, eval_add, eval_mul, eval_mul]
    field_simp
  | neg a iha =>
    intro N M hd h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;> simp [fracGC, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma hd ha
    refine ⟨hma, ?_⟩
    rw [XYExpr.eval, ea, wP_wNeg, eval_neg, neg_div]
  | mul a b iha ihb =>
    intro N M hd h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;>
      rcases hb : fracGC n T Q b with _ | ⟨nb, mb⟩ <;> simp [fracGC, ha, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma hd.1 ha
    obtain ⟨hmb, eb⟩ := ihb nb mb hd.2 hb
    rw [wP_wMul, eval_mul]
    refine ⟨mul_ne_zero hma hmb, ?_⟩
    rw [XYExpr.eval, ea, eb, wP_wMul, eval_mul]
    field_simp
  | inv a iha =>
    intro N M hd h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩
    · simp [fracGC, ha] at h
    cases hz : wZero n T na
    · simp [fracGC, ha, hz] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hma, ea⟩ := iha na ma hd.1 ha
      have hna : (wP φ na).eval t ≠ 0 := by
        intro h0
        apply hd.2
        rw [ea, h0, zero_div]
      refine ⟨hna, ?_⟩
      rw [XYExpr.eval, ea, inv_div]
    · simp [fracGC, ha, hz] at h
  | pow a k iha =>
    intro N M hd h
    rcases ha : fracGC n T Q a with _ | ⟨na, ma⟩ <;> simp [fracGC, ha] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hma, ea⟩ := iha na ma hd ha
    rw [wP_wPow, wP_wPow, eval_pow, eval_pow]
    exact ⟨pow_ne_zero _ hma, by rw [XYExpr.eval, ea, div_pow]⟩

end Frac

end Risch.C7a
