import Risch.Route.Bridge

/-!
# ADR 0069 §24 (A6e-2-X): `toXY_sound` and `g0_bridge` with the generators and `y` named

For the `.g0` kind, the realization `g0_bridge` builds has generators equal to the values of `e`'s own step nodes (or
`0`) and `y = E((1/n)·Lg(a))` with `log a` a subterm of `e`. These siblings state it (proof-internal, not headlines;
signed off with §24, 2026-12-16), so that read in the germ field every generator is the germ of a global function.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

theorem assemble_kind {e : Expr} {kind : RouteKind} {n : ℕ} {a : Lvl 0} {atoms : List (Expr × XYExpr)}
    {θ₀ : Option SrcStep} {extra : Option Expr} {p : XYProblem} (hp : assemble e kind n a atoms θ₀ extra = some p) :
    p.kind = kind := by
  simp only [assemble, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
  obtain ⟨_, _, _, _, rfl⟩ := hp
  rfl

section Gen

variable {L : Type u} [Field L] [Differential L] (S : ExpLog L) (X : L)

theorem thetaOf_pin (nodes : List Expr) (off : ℕ) (t0 : L) (i : ℕ) :
    thetaOf S X nodes off t0 i = 0 ∨ thetaOf S X nodes off t0 i = t0 ∨
      ∃ s ∈ nodes, thetaOf S X nodes off t0 i = s.eval S X := by
  unfold thetaOf
  split_ifs
  · exact .inr (.inl rfl)
  · rcases h : nodes[i - off]? with _ | s
    · exact .inl (by simp)
    · exact .inr (.inr ⟨s, List.mem_of_getElem? h, by simp⟩)

/-- `k1_of_assemble` with `y` and `θ = thetaOf …` named (A6e-2-X). -/
theorem k1_pin {e : Expr} (hdef : e.Defined S X) {kind : RouteKind} {n : ℕ}
    {a : Lvl 0} {atoms : List (Expr × XYExpr)} {θ₀ : Option SrcStep} {extra : Option Expr}
    {p : XYProblem} (hp : assemble e kind n a atoms θ₀ extra = some p) (y t0 : L)
    (hext : ∀ l, extra = some l → l ∈ e.subterms)
    (hatoms : ∀ q ∈ atoms, q.2.eval X y
      (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = q.1.eval S X)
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
    (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X
        (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) → y ^ p.n = ev p.a) ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        StepLawK1 X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) i st) ∧
      (∀ i, p.src.steps.length ≤ i →
        thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0 i = 0) ∧
      p.src.f.eval X y (thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈ Subfield.closure (insert X (insert y
        ((thetaOf S X (stepNodes e atoms extra) (if θ₀.isSome then 1 else 0) t0) '' Set.Iio p.src.steps.length)))) ∧
      p.kind = kind ∧ p.n = n := by
  obtain ⟨hk, hn, ha, hlaw, hbeyond, hf, hlen⟩ := assemble_spec S X hdef hp y t0 hext hatoms hθ0
  set nodes := stepNodes e atoms extra
  set off := if θ₀.isSome then 1 else 0
  set θ := thetaOf S X nodes off t0
  refine ⟨?_, hlaw, hbeyond, hf, ?_, hk, hn⟩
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
end Gen

section K1

variable {L : Type u} [Field L] [Differential L]

/-- **A6e-2-X (`toXY_sound`'s sibling for the `.g0` kind).** As `toXY_sound`, and: `y = E((1/n)·Lg(a))` with `log a`
a subterm of `e`, and every generator is `0` or the value of a subterm of `e`. -/
theorem toXY_sound_g0 [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y : L) (θ : ℕ → L),
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st → StepLawK1 X y θ i st) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (∃ a, Expr.log a ∈ e.subterms ∧ y = S.E ((((p.n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X))) ∧
      (∀ i, θ i = 0 ∨ ∃ s ∈ e.subterms, θ i = s.eval S X) := by
  unfold toXY at hp
  rcases hr : radicand e with _ | _ | ⟨a, n⟩
  · simp [hr] at hp
  · simp only [hr, bind, Option.bind_some] at hp
    split_ifs at hp
    have := assemble_kind hp; rw [hk] at this; cases this
  · simp only [hr, bind, Option.bind_some] at hp
    obtain ⟨hy0, hyn, hyF, -⟩ := y_facts S X hdef hr
    obtain ⟨-, hlog, -, -, -⟩ := radAtoms_eval S X hdef hr (fun _ => 0)
    have hradA := fun θ => (radAtoms_eval S X hdef hr θ).2.2.2.2
    set y := S.E ((((n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X)) with hy
    have hradK : ∀ (θ : ℕ → L), ∀ q ∈ radAtoms e a n, ∀ K : Subfield L, y ∈ K →
        q.2.eval X y θ ∈ K := by
      intro θ q hq K hK
      obtain ⟨t, -, c, -, rfl⟩ := mem_radAtoms hq
      simp only [zpowXY_eval, XYExpr.eval]
      exact K.zpow_mem hK _
    split_ifs at hp with h1 h2 h3
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨av, hav, hp⟩ := hp
      obtain ⟨hrad, hlaw, hbeyond, hf, hcl, -, hpn⟩ := k1_pin S X hdef hp y 0 (by rintro l ⟨⟩; exact hlog)
        (hradA _) (by rintro st ⟨⟩) (fun ev hev => by
          simp only [RouteKind.uVal] at hev
          have := toLvl0_eval S X ev (some (Lvl.x 0)) (fun _ => none)
            (by rintro w ⟨⟩; exact hev) a av (by intro s _ w h; cases h) hav
          rw [this, hyn]) hy0 (fun q hq K _ hyK _ => hradK _ q hq K hyK) (by
          intro t ht htA c hc s' hs' hel
          obtain ⟨v, hv⟩ := mem_of_lookup_isSome htA
          obtain ⟨t', -, c', hr', hq⟩ := mem_radAtoms hv
          cases hq
          rcases inside_rad hr' c hc s' hs' hel with h | h
          · exact Or.inr (by rw [h])
          · rw [List.isEmpty_iff] at h1; rw [h1] at h; cases h) (by simp) hyF
      refine ⟨y, _, fun ev hev => hrad ev (by rw [hk]; exact hev), hy0, hlaw, hbeyond, hf, hcl,
        ⟨a, hlog, by rw [hpn]⟩, fun i => ?_⟩
      rcases thetaOf_pin S X (stepNodes e (radAtoms e a n) (some a.log)) _ 0 i with h | h | ⟨s, hs, h⟩
      · exact .inl h
      · exact .inl h
      · rcases stepNodes_mem hs with h' | h'
        · exact .inr ⟨s, h', h⟩
        · cases h'; exact .inr ⟨_, hlog, h⟩
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨_, _, hp⟩ := hp
      have := assemble_kind hp; rw [hk] at this; cases this
    · simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨_, _, hp⟩ := hp
      have := assemble_kind hp; rw [hk] at this; cases this

end K1

section K2

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

set_option linter.unusedSectionVars false in
/-- **A6e-2-X (`g0_bridge`'s sibling).** As `g0_bridge`, and the realization reads `x` as `X`, `y` as
`E((1/n)·Lg(a))` with `log a` a subterm of `e`, and every generator as `0` or a subterm's value. -/
theorem g0_bridge_pin {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (s : G0Stored) {c : ParamCert} (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true) (hreg : IsRegularTower s.T)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X ∧ R.ev (Lvl.x 0) = X ∧
      (∃ a, Expr.log a ∈ e.subterms ∧ R.y = S.E ((((p.n : ℚ)⁻¹ : ℚ) : L) * S.Lg (a.eval S X))) ∧
      ∀ i, genVal R.ρ i = 0 ∨ ∃ t ∈ e.subterms, genVal R.ρ i = t.eval S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, θ, hradK, hy0, hlawK, hbeyond, hf, hgen1, hypin, hθpin⟩ := toXY_sound_g0 e p hp hk S X hdef
  obtain ⟨ev, -, hevx⟩ := exists_base X hX
  have hrad' : y ^ p.n = ev p.a := hradK ev hevx
  set inp := p.toG0 s with hinp
  obtain ⟨g, hgX, hgY, hgt⟩ := exists_param_hom (inp := inp) hc ev y hrad'
  -- the scale `w = g(X′(t))`, `w · (g t)′ = 1`
  set w := g (Tower.base.D c.X) with hw
  have hchain : ∀ a, (g a)′ = g (Tower.base.D a) * (g (Lvl.x 0))′ := chain_rule0 g
  have hw1 : w * (g (Lvl.x 0))′ = 1 := by
    have := hchain c.X; rw [hgX, hevx, hX] at this; exact this.symm
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw1
  -- the base in the scaled field
  let φ0 : Lvl 0 →+* Scaled L w := (Scaled.toS w).comp g
  have hφ0 : ∀ a, φ0 ((Tower.base : Tower 0).D a) = (φ0 a)′ := by
    intro a
    apply Scaled.val_injective
    change g (Tower.base.D a) = w * (g a)′
    rw [hchain a, ← mul_assoc, mul_comm w, mul_assoc, hw1, mul_one]
  let val : ℕ → Scaled L w := fun i => Scaled.of (θ i)
  have hφX : φ0 c.X = Scaled.of X := by simp [φ0, hgX, hevx]
  have hφY : φ0 c.Y = Scaled.of y := by simp [φ0, hgY]
  have hevalS : ∀ v : XYExpr, v.eval (φ0 c.X) (φ0 c.Y) val = Scaled.of (v.eval X y θ) := by
    intro v; rw [hφX, hφY]; exact eval_map (Scaled.toS w) X y θ v
  -- the laws along the stored tower
  have hlenm : p.src.steps.length = s.m := by
    have := hs; simp only [checkSrc, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have hsrc : SrcAt c p.src.steps s.T := by
    intro i hi
    obtain ⟨st, hst⟩ : ∃ st, p.src.steps[i]? = some st :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlenm]; exact hi)⟩
    obtain ⟨q, hq, hk', hv⟩ := checkSrc_steps hs i st hst
    exact ⟨st, q, hst, hq, hk', hv⟩
  have hlaws : LawsAlong φ0 val s.T := by
    refine lawsAlong_of_src c p.src.steps φ0 val (toXY_mentions hp) ?_ s.T hsrc
    intro i st hst
    have hL := hlawK i st hst
    unfold SrcLaw
    rw [hevalS]
    cases hkd : st.kind with
    | log =>
      simp only [StepLawK1, hkd] at hL
      apply Scaled.val_injective
      rw [Scaled.logDeriv_of]
      simp [val, Scaled.val_deriv, hL.2]
    | exp =>
      simp only [StepLawK1, hkd] at hL
      refine ⟨fun h => hL.1 (by simpa [val] using congrArg Scaled.val h), ?_⟩
      apply Scaled.val_injective
      simp [val, Scaled.val_deriv, hL.2]; ring
  obtain ⟨ψ, hψD, hψ0, hψg⟩ := embed_tower φ0 hφ0 val s.T hreg hlaws
  let ρ : Lvl s.m →+* L := (Scaled.ringEquiv w).toRingHom.comp ψ
  have hρ0 : ∀ a, ρ (from0 s.m a) = g a := by
    intro a; simp [ρ, hψ0, φ0]
  have hgenv : genVal ρ = θ := by
    funext i
    rw [show ρ = (Scaled.ringEquiv w).toRingHom.comp ψ from rfl, genVal_comp]
    by_cases hi : i < s.m
    · rw [hψg i hi]; rfl
    · have h1 : genVal ψ i = 0 := by
        have hi' : ¬ (i + 1 < s.m + 1) := by omega
        unfold genVal; simp only [hi', ↓reduceDIte]
      rw [h1, map_zero, hbeyond i (by omega)]
  have hcoord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun q => ev q.1 * y ^ q.2).sum := by
    change ρ (from0 s.m (Lvl.x 0)) = _
    rw [hρ0, hgt]
  have hsteps : ∀ (i : ℕ) (st : SrcStep), inp.src.steps[i]? = some st →
      match st.kind with
      | .log => (genVal ρ i)′ = Differential.logDeriv (st.arg.eval (ev (Lvl.x 0)) y (genVal ρ))
      | .exp => (genVal ρ i)′ = (st.arg.eval (ev (Lvl.x 0)) y (genVal ρ))′ * genVal ρ i := by
    intro i st hst
    have hL := hlawK i st hst
    rw [hgenv, hevx]
    cases hkd : st.kind with
    | log => simp only [StepLawK1, hkd] at hL ⊢; exact hL.2
    | exp => simp only [StepLawK1, hkd] at hL ⊢; exact hL.2
  have hgenR : IntermediateField.adjoin C (Set.range ρ) = ⊤ := by
    apply top_le_iff.mp
    rw [← hgen, IntermediateField.adjoin_le_iff]
    have hX' : X ∈ IntermediateField.adjoin C (Set.range ρ) :=
      IntermediateField.subset_adjoin C _ ⟨from0 s.m c.X, by rw [hρ0, hgX, hevx]⟩
    have hy' : y ∈ IntermediateField.adjoin C (Set.range ρ) :=
      IntermediateField.subset_adjoin C _ ⟨from0 s.m c.Y, by rw [hρ0, hgY]⟩
    have hθ' : ∀ i < p.src.steps.length, θ i ∈ IntermediateField.adjoin C (Set.range ρ) := by
      intro i hi
      rw [← hgenv]
      have hi' : i + 1 < s.m + 1 := by omega
      unfold genVal; simp only [hi', ↓reduceDIte]
      exact IntermediateField.subset_adjoin C _ ⟨_, rfl⟩
    have hK : Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length))) ≤
        (IntermediateField.adjoin C (Set.range ρ)).toSubfield := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact hX'
      · exact hy'
      · exact hθ' i hi
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact hX'
    · exact hK (hgen1 t ht)
  refine ⟨⟨ρ, ev, y, by rw [hevx]; exact hX, hrad', hcoord, hsteps, hconst, hC, hgenR⟩, ?_, hevx, hypin,
    fun i => ?_⟩
  · show p.src.f.eval (ev (Lvl.x 0)) y (genVal ρ) = e.eval S X
    rw [hgenv, hevx]; exact hf
  · show genVal ρ i = 0 ∨ ∃ t ∈ e.subterms, genVal ρ i = t.eval S X
    rw [hgenv]; exact hθpin i

end K2

end Risch.Route
