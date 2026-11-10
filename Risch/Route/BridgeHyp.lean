import Risch.Route.BridgeSub
import Risch.Monomial.ElemExtend

/-!
# ADR 0014, R2: the Hyp bridge (K4)

`K = C⟮X, y⟯ ⊆ L` is `D`-stable and carries a Hyp realization whose source integrand is `e`'s
value. `L` is an elementary tower over `K` (the routed steps' values, by K1 and (W)), so an
elementary integral over `L` is one over `K` (prepend `L`'s tower: `anyConstants_of_tower`).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

section Transport

/-- **Elementary towers compose:** an elementary integral over `L`, for an elementary tower
`K ⊆ L`, is one over `K`. -/
theorem anyConstants_of_tower {K L : Type u} [Field K] [Field L] [Differential K]
    [Differential L] [Algebra K L] [DifferentialAlgebra K L] (TL : ElementaryTower K L) {f : K}
    (h : HasElementaryIntegralAnyConstants L (algebraMap K L f)) :
    HasElementaryIntegralAnyConstants K f := by
  obtain ⟨E, _, _, _, _, ⟨TE⟩, g, hg⟩ := h
  let _ : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : DifferentialAlgebra K E := ⟨fun a => by
    change (algebraMap L E (algebraMap K L a))′ = algebraMap L E (algebraMap K L a′)
    rw [DifferentialAlgebra.deriv_algebraMap, DifferentialAlgebra.deriv_algebraMap]⟩
  let ι : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  have hι : ∀ x, ι (x′) = (ι x)′ := fun x => (DifferentialAlgebra.deriv_algebraMap x).symm
  -- `L`'s image lies in `K⟮ι gens⟯`
  have hLsub : ∀ x : L, ι x ∈ IntermediateField.adjoin K (ι '' Set.range TL.gen) := by
    intro x
    rw [← IntermediateField.adjoin_map]
    exact ⟨x, by rw [TL.top]; trivial, rfl⟩
  let gen : Fin (TL.n + TE.n) → E := Fin.append (fun i => ι (TL.gen i)) TE.gen
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨TL.n + TE.n, gen, ?_, ?_⟩⟩,
    g, by rw [hg]; rfl⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · -- a generator of `L`'s tower, mapped
      have hel := IsElementaryOver.map ι hι (TL.elementary i)
      rw [IntermediateField.adjoin_map] at hel
      have hset : ι '' (TL.gen '' Set.Iio i) = gen '' Set.Iio (Fin.castAdd TE.n i) := by
        ext z; constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨Fin.castAdd TE.n j, hj, by simp [gen]⟩
        · rintro ⟨j, hj, rfl⟩
          refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j hj
          · exact ⟨_, ⟨j, hj, rfl⟩, by simp [gen]⟩
          · exfalso; simp [Fin.lt_def] at hj; omega
      rw [hset] at hel
      simpa [gen] using hel
    · -- a generator of `E`'s tower over `L`
      have hel := TE.elementary j
      refine IsElementaryOver.mono (K₁ := IntermediateField.adjoin L (TE.gen '' Set.Iio j)) ?_
        (by simpa [gen] using hel)
      intro z hz
      have hle : (IntermediateField.adjoin L (TE.gen '' Set.Iio j)).toSubfield ≤
          (IntermediateField.adjoin K (gen '' Set.Iio (Fin.natAdd TL.n j))).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨x, rfl⟩ | ⟨k, hk, rfl⟩)
        · have := hLsub x
          refine IntermediateField.adjoin.mono K _ _ ?_ this
          rintro _ ⟨_, ⟨i', rfl⟩, rfl⟩
          refine ⟨Fin.castAdd TE.n i', ?_, by simp [gen]⟩
          show Fin.castAdd TE.n i' < Fin.natAdd TL.n j
          rw [Fin.lt_def]
          exact Nat.lt_of_lt_of_le i'.2 (Nat.le_add_right _ _)
        · refine IntermediateField.subset_adjoin K _ ⟨Fin.natAdd TL.n k, ?_, by simp [gen]⟩
          show Fin.natAdd TL.n k < Fin.natAdd TL.n j
          rw [Fin.lt_def]
          exact Nat.add_lt_add_left hk _
      exact hle hz
  · -- the top
    apply top_le_iff.mp
    intro z _
    have hz : z ∈ IntermediateField.adjoin L (Set.range TE.gen) := by rw [TE.top]; trivial
    have hle : (IntermediateField.adjoin L (Set.range TE.gen)).toSubfield ≤
        (IntermediateField.adjoin K (Set.range gen)).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨x, rfl⟩ | ⟨k, rfl⟩)
      · refine IntermediateField.adjoin.mono K _ _ ?_ (hLsub x)
        rintro _ ⟨_, ⟨i', rfl⟩, rfl⟩
        exact ⟨Fin.castAdd TE.n i', by simp [gen]⟩
      · exact IntermediateField.subset_adjoin K _ ⟨Fin.natAdd TL.n k, by simp [gen]⟩
    exact hle hz

end Transport

/-! ## K4 -/

section K4

theorem hasGen_false_mentions : ∀ (v : XYExpr), v.hasGen = false → ∀ g, ¬ v.Mentions g := by
  intro v
  induction v with
  | gen i => intro h; simp [XYExpr.hasGen] at h
  | x | y | rat _ => intro _ g hg; exact hg
  | add a b iha ihb =>
    intro h g hg; simp only [XYExpr.hasGen, Bool.or_eq_false_iff] at h
    rcases hg with hg | hg
    · exact iha h.1 g hg
    · exact ihb h.2 g hg
  | mul a b iha ihb =>
    intro h g hg; simp only [XYExpr.hasGen, Bool.or_eq_false_iff] at h
    rcases hg with hg | hg
    · exact iha h.1 g hg
    · exact ihb h.2 g hg
  | neg a iha => intro h g hg; exact iha h g hg
  | inv a iha => intro h g hg; exact iha h g hg
  | pow a n iha => intro h g hg; exact iha h g hg

theorem eval_mem_closure {L : Type u} [Field L] (x y : L) (θ : ℕ → L) (i : ℕ) :
    ∀ v : XYExpr, (∀ g, v.Mentions g → g < i) →
      v.eval x y θ ∈ Subfield.closure (insert x (insert y (θ '' Set.Iio i))) := by
  intro v
  induction v with
  | x => intro _; exact Subfield.subset_closure (Set.mem_insert _ _)
  | y => intro _; exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  | gen j =>
    intro hv
    exact Subfield.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, hv j rfl, rfl⟩))
  | rat q => intro _; exact SubfieldClass.ratCast_mem _ q
  | add a b iha ihb =>
    intro hv
    exact Subfield.add_mem _ (iha fun g hg => hv g (Or.inl hg)) (ihb fun g hg => hv g (Or.inr hg))
  | mul a b iha ihb =>
    intro hv
    exact Subfield.mul_mem _ (iha fun g hg => hv g (Or.inl hg)) (ihb fun g hg => hv g (Or.inr hg))
  | neg a iha => intro hv; exact Subfield.neg_mem _ (iha hv)
  | inv a iha => intro hv; exact Subfield.inv_mem _ (iha hv)
  | pow a n iha => intro hv; exact Subfield.pow_mem _ (iha hv) n

/-- A ring hom out of `ℚ(x)` lands in every subfield containing the image of `x`. -/
theorem ev_mem {L : Type u} [Field L] (ev : Lvl 0 →+* L) (F : Subfield L)
    (hx : ev (Lvl.x 0) ∈ F) (a : Lvl 0) : ev a ∈ F := by
  have htop : (IntermediateField.adjoin ℚ (Set.range (Lvl.gens 0))).toSubfield ≤ F.comap ev := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro w (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · show ev (algebraMap ℚ (Lvl 0) q) ∈ F
      rw [eq_ratCast, map_ratCast]; exact SubfieldClass.ratCast_mem F q
    · have : Lvl.gens 0 i = Lvl.x 0 := by simp [Lvl.gens, LvlK.gens]
      show ev (Lvl.gens 0 i) ∈ F
      rw [this]; exact hx
  exact htop (by rw [Lvl.adjoin_gens 0]; trivial)

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- **K4 (the Hyp bridge).** With Hyp's curve check on the routed input (`n = 2`), E2E's
hypotheses give a `D`-stable `K = C(x, y) ⊆ L`, a realization of the routed problem in `K`
whose source integrand is `e`'s value, and the transport of non-elementarity from `K` to `L`
(`L = K(log a)`, one log step over `K`). -/
theorem hyp_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) {c : HypCert} (hc : checkCurve (p.toHyp s) c = true)
    (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨y, θ, hradK, hy0, hlawK, -, hf, hgen1, -⟩ := toXY_sound e p hp S X hdef
  obtain ⟨ev, hevD, hevx⟩ := exists_base X hX
  have hrad' : y ^ 2 = ev p.a := hn ▸ hradK ev (by rw [hk]; exact hevx)
  let _ : Differential C := ⟨0⟩
  have : DifferentialAlgebra C L := ⟨fun c => by
    change (algebraMap C L c)′ = algebraMap C L ((0 : Derivation ℤ C C) c)
    rw [hconst, Derivation.zero_apply, map_zero]⟩
  set K := IntermediateField.adjoin C ({X, y} : Set L) with hKdef
  have hXK : X ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hyK : y ∈ K := IntermediateField.subset_adjoin C _ (by simp)
  have hevK : ∀ a, ev a ∈ K := ev_mem ev K.toSubfield (by rw [hevx]; exact hXK)
  have hy' : y′ = ev (Tower.base.D p.a) / (2 * y) := by
    have hd := congrArg (fun z => z′) hrad'
    rw [pow_two, Derivation.leibniz, smul_eq_mul, ← hevD] at hd
    have h2 : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy0
    field_simp
    linear_combination hd
  have hK : ∀ z ∈ K, z′ ∈ K := adjoin_deriv_mem _ (by
    rintro z (rfl | hz)
    · rw [hX]; exact K.one_mem
    · simp only [Set.mem_singleton_iff] at hz
      subst hz
      rw [hy']
      exact K.div_mem (hevK _) (K.mul_mem (by simp) hyK))
  let _ : Differential K := restrictDifferential K hK
  have : DifferentialAlgebra K L := differentialAlgebra_restrict_top K hK
  -- `L` is an elementary tower over `K`: the routed steps' values
  have hW := toXY_mentions hp
  have hcl : ∀ i, Subfield.closure (insert X (insert y (θ '' Set.Iio i))) ≤
      (IntermediateField.adjoin K (θ '' Set.Iio i)).toSubfield := by
    intro i
    rw [Subfield.closure_le]
    rintro z (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
    · exact IntermediateField.algebraMap_mem _ (⟨_, hyK⟩ : K)
    · exact IntermediateField.subset_adjoin K _ ⟨j, hj, rfl⟩
  have himg : ∀ i : Fin p.src.steps.length, (fun j : Fin p.src.steps.length => θ j) '' Set.Iio i =
      θ '' Set.Iio (i : ℕ) := by
    intro i; ext z; constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, lt_trans hj i.2⟩, hj, rfl⟩
  let TL : ElementaryTower K L :=
    { n := p.src.steps.length
      gen := fun i => θ i
      elementary := by
        intro i
        rw [himg]
        obtain ⟨st, hst⟩ : ∃ st, p.src.steps[(i : ℕ)]? = some st :=
          ⟨_, List.getElem?_eq_getElem i.2⟩
        have hL := hlawK i st hst
        have hmem : st.arg.eval X y θ ∈ IntermediateField.adjoin K (θ '' Set.Iio (i : ℕ)) :=
          hcl i (eval_mem_closure X y θ i st.arg (hW i st hst))
        cases hkd : st.kind with
        | log =>
          simp only [hkd] at hL
          exact Or.inr (Or.inl ⟨⟨_, hmem⟩, fun h => hL.1 (congrArg Subtype.val h), hL.2⟩)
        | exp =>
          simp only [hkd] at hL
          refine Or.inr (Or.inr ⟨hL.1, ⟨_, hmem⟩, ?_⟩)
          show Differential.logDeriv (θ i) = (st.arg.eval X y θ)′
          rw [Differential.logDeriv, hL.2, mul_div_cancel_right₀ _ hL.1]
      top := by
        apply top_le_iff.mp
        have hle : (IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X})).toSubfield
            ≤ (IntermediateField.adjoin K (Set.range fun i : Fin p.src.steps.length => θ i)).toSubfield := by
          rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          have hθall : θ '' Set.Iio p.src.steps.length ⊆
              Set.range fun i : Fin p.src.steps.length => θ i := by
            rintro _ ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
          have hcl' := hcl p.src.steps.length
          rintro w (⟨c', rfl⟩ | rfl | ⟨t, ht, rfl⟩)
          · rw [IsScalarTower.algebraMap_apply C K L]
            exact IntermediateField.algebraMap_mem _ _
          · exact IntermediateField.algebraMap_mem _ (⟨_, hXK⟩ : K)
          · exact IntermediateField.adjoin.mono K _ _ hθall (hcl' (hgen1 t ht))
        intro z _
        exact hle (by rw [hgen]; trivial) }
  -- the realization in `K`
  let evK : Lvl 0 →+* K := ev.codRestrict K hevK
  let yK : K := ⟨y, hyK⟩
  have hevK' : ∀ a, ((evK a : K) : L) = ev a := fun _ => rfl
  have hgenK : IntermediateField.adjoin C (Set.range evK ∪ {yK}) = ⊤ := by
    apply top_le_iff.mp
    intro z _
    have hz : (z : L) ∈ IntermediateField.map K.val (IntermediateField.adjoin C (Set.range evK ∪ {yK})) := by
      rw [IntermediateField.adjoin_map]
      have hsub : K ≤ IntermediateField.adjoin C (K.val '' (Set.range evK ∪ {yK})) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro w (rfl | hw)
        · exact IntermediateField.subset_adjoin C _ ⟨evK (Lvl.x 0), Or.inl ⟨_, rfl⟩, by simp [hevK', hevx]⟩
        · simp only [Set.mem_singleton_iff] at hw; subst hw
          exact IntermediateField.subset_adjoin C _ ⟨yK, Or.inr rfl, rfl⟩
      exact hsub z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw
  let R : HypRealization (p.toHyp s) C K :=
    { ev := evK
      y := yK
      x_deriv := Subtype.ext (by
        change (ev (Lvl.x 0))′ = 1
        rw [hevx, hX])
      rad := Subtype.ext (by
        change y ^ 2 = ev p.a
        exact hrad')
      const := fun c' => Subtype.ext (by
        change (algebraMap C L c')′ = 0
        exact hconst c')
      constants := fun z hz => by
        obtain ⟨c', hc'⟩ := hC z (congrArg Subtype.val hz)
        exact ⟨c', Subtype.ext hc'⟩
      gen := hgenK }
  have hnog : ∀ g, ¬ (p.toHyp s).src.Mentions g := hasGen_false_mentions _ (checkSrcH_hasGen hsrc)
  have hval : ((R.srcVal : K) : L) = e.eval S X := by
    have h1 := eval_map K.val.toRingHom (evK (Lvl.x 0)) yK (fun _ => 0) (p.toHyp s).src
    calc ((R.srcVal : K) : L)
        = K.val.toRingHom ((p.toHyp s).src.eval (evK (Lvl.x 0)) yK (fun _ => 0)) := rfl
      _ = (p.toHyp s).src.eval (K.val.toRingHom (evK (Lvl.x 0))) (K.val.toRingHom yK)
            (fun _ => K.val.toRingHom 0) := h1.symm
      _ = (p.toHyp s).src.eval X y θ := by
          rw [show K.val.toRingHom (evK (Lvl.x 0)) = X from hevx]
          exact eval_congr (k := 0) (fun g hg => absurd hg (Nat.not_lt_zero _)) _
            (fun g hg => absurd hg (hnog g))
      _ = e.eval S X := hf
  refine ⟨K, hK, R, hval, fun h => ?_⟩
  apply anyConstants_of_tower TL
  rw [show algebraMap K L R.srcVal = e.eval S X from hval]
  exact h

end K4

end Risch.Route
