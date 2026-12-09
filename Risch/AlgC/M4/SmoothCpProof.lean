import Risch.AlgC.M4.GoodRed
import Risch.AlgC.M4.B1

/-!
# ADR 0062 PK′: `SmoothCp` from good reduction

A singular point of `F` over `ℂ_p` is algebraic over `K`: `ξ` is a root of `Res_y(F, F_y) ≠ 0` (`F` is separable over
`K(x)`), and `η` is integral over the integral closure of `K` (a root of the monic `F(ξ, ·)`). So both coordinates
are algebraic over `ℚ_p`, hence lie in `ℚ̄_p ⊆ ℂ_p`, where `smooth_K` excludes singular points.
-/

open Polynomial Risch.GC

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [DecidableEq K] [CharZero K] in
/-- A root of `F(ξ, ·)`, `F` monic, is integral when `ξ` is. -/
theorem isIntegral_snd {Ω : Type} [Field Ω] [Algebra K Ω] (F : K[X][X]) (hF : F.Monic) (ξ η : Ω)
    (hξ : IsIntegral K ξ) (h : eval₂ (eval₂RingHom (algebraMap K Ω) ξ) η F = 0) : IsIntegral K η := by
  set S := integralClosure K Ω
  let ξS : S := ⟨ξ, hξ⟩
  set PS : S[X] := (F.map (mapRingHom (algebraMap K S))).map (evalRingHom ξS)
  have hPS : aeval η PS = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, ← h]
    congr 1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_C, coe_evalRingHom,
        eval_C, coe_eval₂RingHom, eval₂_C]
      rfl
    · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.map_X, coe_evalRingHom,
        eval_X, coe_eval₂RingHom, eval₂_X]
      rfl
  have hηS : IsIntegral S η := ⟨PS, (hF.map _).map _, hPS⟩
  exact (IsAlgebraic.restrictScalars_of_isIntegral K hηS.isAlgebraic).isIntegral

variable {p : ℕ} [Fact p.Prime]

/-- An element of `ℂ_p` algebraic over `ℚ_p` lies in `ℚ̄_p`. -/
theorem mem_range_of_isAlgebraic (α : ℂ_[p]) (h : IsAlgebraic ℚ_[p] α) :
    ∃ a : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] a = α := by
  set P := minpoly ℚ_[p] α
  have hP0 : P ≠ 0 := minpoly.ne_zero h.isIntegral
  set P' := P.map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hroots := (IsAlgClosed.splits P').roots_map (algebraMap (PadicAlgCl p) ℂ_[p])
  have hmap : P'.map (algebraMap (PadicAlgCl p) ℂ_[p]) = P.map (algebraMap ℚ_[p] ℂ_[p]) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hα : α ∈ (P'.map (algebraMap (PadicAlgCl p) ℂ_[p])).roots := by
    rw [hmap, mem_roots_map_of_injective (algebraMap ℚ_[p] ℂ_[p]).injective hP0, ← aeval_def]
    exact minpoly.aeval ℚ_[p] α
  rw [hroots, Multiset.mem_map] at hα
  obtain ⟨a, -, ha⟩ := hα
  exact ⟨a, ha⟩

omit [DecidableEq K] in
/-- `Res_y(F, F_y) ≠ 0`. -/
theorem resultant_derivative_ne_zero (C : Curve K) [Fact (Irreducible C.toPolyK)] :
    resultant C.toPoly (derivative C.toPoly) ≠ 0 := by
  intro h0
  have hirr : Irreducible C.toPolyK := Fact.out
  have hcop : IsCoprime C.toPolyK (derivative C.toPolyK) := hirr.separable
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  have h1 := resultant_map_map C.toPoly (derivative C.toPoly) C.toPoly.natDegree (derivative C.toPoly).natDegree
    (algebraMap K[X] (RatFunc K))
  rw [h0, map_zero, ← natDegree_map_eq_of_injective hinj C.toPoly,
    ← natDegree_map_eq_of_injective hinj (derivative C.toPoly), ← derivative_map] at h1
  have h2 : resultant C.toPolyK (derivative C.toPolyK) = 0 := h1
  exact ((resultant_eq_zero_iff.1 h2).2) hcop

/-- **`SmoothCp` from good reduction.** -/
theorem smoothCp_of_goodRed (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) :
    SmoothCp (bivσ σ C.toPoly) := by
  intro ξ η h0
  by_contra hs
  simp only [not_or, not_not] at hs
  obtain ⟨hx, hy⟩ := hs
  set F := C.toPoly
  have hFm : F.Monic := Risch.GC.K.toPoly_monic C
  have hG0 : evalAt (F.map (mapRingHom (embC σ))) ξ η = 0 := by
    rwa [evalPt_eq_evalAt, bivσ_map σ F hint] at h0
  have hGx : evalAt ((dXL F).map (mapRingHom (embC σ))) ξ η = 0 := by
    rwa [evalPt_eq_evalAt, derivX_bivσ_map σ F hint] at hx
  have hGy : evalAt ((derivative F).map (mapRingHom (embC σ))) ξ η = 0 := by
    rwa [evalPt_eq_evalAt, derivative_bivσ_map σ F hint] at hy
  let _ : Algebra K ℂ_[p] := (embC σ).toAlgebra
  -- `ξ` is a root of `Res_y(F, F_y)`
  set Φ : K[X] →+* ℂ_[p] := (evalRingHom ξ).comp (mapRingHom (embC σ))
  have hev : ∀ P : K[X][X], evalAt (P.map (mapRingHom (embC σ))) ξ η = (P.map Φ).eval η := fun P => by
    rw [evalAt, Polynomial.map_map]
  set m := F.natDegree
  have hm : 1 ≤ m := by
    have h1 : m = C.n := Risch.G5.K.natDegree_toPolyK C
    have := hC.1; omega
  have hd1 : (derivative F).coeff (m - 1) = (m : K[X]) := by
    rw [coeff_derivative, show m - 1 + 1 = m by omega, hFm.coeff_natDegree, one_mul]
    push_cast [Nat.cast_sub hm]; ring
  have hdm : (derivative F).natDegree = m - 1 := by
    refine le_antisymm (natDegree_derivative_le F) (le_natDegree_of_ne_zero ?_)
    rw [hd1]; exact_mod_cast (show (m : K[X]) ≠ 0 by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hm))
  have hlc : Φ (derivative F).leadingCoeff ≠ 0 := by
    rw [leadingCoeff, hdm, hd1, map_natCast]; exact_mod_cast (Nat.one_le_iff_ne_zero.1 hm)
  have hdegs : (F.map Φ).natDegree = m ∧ ((derivative F).map Φ).natDegree = m - 1 :=
    ⟨hFm.natDegree_map Φ, by rw [natDegree_map_of_leadingCoeff_ne_zero Φ hlc, hdm]⟩
  have hres0 : resultant (F.map Φ) ((derivative F).map Φ) = 0 := by
    refine resultant_eq_zero_iff.2 ⟨Or.inl (hFm.map Φ).ne_zero, fun hcop => ?_⟩
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (eval η) hab
    rw [eval_add, eval_mul, eval_mul, ← hev, ← hev, hG0, hGy, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  have hDξ : Φ (resultant F (derivative F)) = 0 := by
    have := resultant_map_map F (derivative F) m (m - 1) Φ
    have e1 : resultant (F.map Φ) ((derivative F).map Φ) = resultant (F.map Φ) ((derivative F).map Φ) m (m - 1) := by
      show resultant (F.map Φ) _ (F.map Φ).natDegree ((derivative F).map Φ).natDegree = _
      rw [hdegs.1, hdegs.2]
    show Φ (resultant F (derivative F) m (derivative F).natDegree) = 0
    rw [hdm, ← this, ← e1]; exact hres0
  have hξint : IsIntegral K ξ := by
    refine (show IsAlgebraic K ξ from ⟨_, resultant_derivative_ne_zero C, ?_⟩).isIntegral
    change eval₂ (embC σ) ξ (resultant F (derivative F)) = 0
    have : Φ (resultant F (derivative F)) = eval₂ (embC σ) ξ (resultant F (derivative F)) := by
      simp only [Φ, RingHom.comp_apply, coe_mapRingHom, coe_evalRingHom, eval_map]
    rw [← this]; exact hDξ
  have hηint : IsIntegral K η := isIntegral_snd F hFm ξ η hξint (by
    change eval₂ (eval₂RingHom (embC σ) ξ) η F = 0
    rw [← evalAt_map_eq]; exact hG0)
  -- both coordinates are algebraic over `ℚ_p`, so lie in `ℚ̄_p`
  have hQp : ∀ α : ℂ_[p], IsIntegral K α → IsAlgebraic ℚ_[p] α := fun α hα => by
    obtain ⟨P, hPm, hP⟩ := hα
    refine (show IsIntegral ℚ_[p] α from ⟨P.map σ, hPm.map σ, ?_⟩).isAlgebraic
    rw [eval₂_map]; exact hP
  obtain ⟨ξ', hξ'⟩ := mem_range_of_isAlgebraic ξ (hQp ξ hξint)
  obtain ⟨η', hη'⟩ := mem_range_of_isAlgebraic η (hQp η hηint)
  set c := algebraMap (PadicAlgCl p) ℂ_[p]
  have hcσ : c.comp (Risch.G5.K.embσ σ) = embC σ := by
    ext x
    simp only [RingHom.comp_apply, Risch.G5.K.embσ, embC, c, ← IsScalarTower.algebraMap_apply]
  have hpull : ∀ P : K[X][X], evalAt (P.map (mapRingHom (embC σ))) ξ η = 0 →
      evalAt (P.map (mapRingHom (Risch.G5.K.embσ σ))) ξ' η' = 0 := fun P hP => by
    apply c.injective
    rw [map_zero, evalAt_map_hom, Polynomial.map_map, mapRingHom_comp, hcσ, hξ', hη']
    exact hP
  rcases smooth_K σ C hC hint hgood ξ' η' (hpull F hG0) with h | h
  · exact h (by rw [dXL_map]; exact hpull _ hGx)
  · exact h (by rw [derivative_map]; exact hpull _ hGy)

end Risch.AlgC.M4

