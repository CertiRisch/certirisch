import Risch.JacK.KernelPadic
import Risch.JacK.DivFactsK
import Risch.JacK.KGlue

/-!
# ADR 0027 T8: Theorem K at curve level (`kernel_K`)

Step A: principality of `N·X` in a realization over `ℚ̄_p` descends (V6, `principal_descent`) to
`A + B·y` over `ℚ(√d)`; through `σ` (with `σ(√d) ∈ ℚ_p`, or `X` rational so `A`, `B` are rational)
it is read over `ℚ_p` and scaled to a primitive pair over `ℤ_p` (`exists_primitive`); good reduction
gives `f` over `ℤ_p` (`goodRed_model`); the divisor facts F1–F3 (`divisor_factsT8`) and validity
(F4) are `kernel_core_padic`'s hypotheses, which end in `False`.
-/

open Polynomial

namespace Risch.JacK

open Risch Risch.Hyp Risch.Jac Risch.Jac.Padic Risch.Tor CompPoly

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma psi_eq_comp : ψ = (algebraMap ℚ_[p] 𝕂).comp PadicInt.Coe.ringHom :=
  IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] 𝕂

lemma exists_Qp_poly {Q : 𝕂[X]} (h : ∀ i, ∃ x : ℚ_[p], algebraMap ℚ_[p] 𝕂 x = Q.coeff i) :
    ∃ Qp : ℚ_[p][X], Qp.map (algebraMap ℚ_[p] 𝕂) = Q := by
  have : Q ∈ lifts (algebraMap ℚ_[p] 𝕂) := (lifts_iff_coeff_lifts Q).2 fun n => h n
  obtain ⟨Qp, hQp⟩ := this
  exact ⟨Qp, by rw [← coe_mapRingHom]; exact hQp⟩

/-- A polynomial over `ℚ(√d)` read through `σ` is over `ℚ_p`: when it is rational, or when
`σ(√d) ∈ ℚ_p`. -/
lemma qp_model {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* 𝕂) (Y : Poly (QF d))
    (h : (∀ i, (Y.coeff i).im = 0) ∨ ∃ r : ℚ_[p], σ (QF.ω d) = (r : 𝕂)) :
    ∃ Yp : ℚ_[p][X], Yp.map (algebraMap ℚ_[p] 𝕂) = (tp Y).map σ := by
  refine exists_Qp_poly fun i => ?_
  rw [coeff_map, ← CPolynomial.coeff_toPoly, sigma_apply]
  rcases h with h | ⟨r, hr⟩
  · exact ⟨((Y.coeff i).re : ℚ_[p]), by rw [h i]; simp⟩
  · exact ⟨((Y.coeff i).re : ℚ_[p]) + ((Y.coeff i).im : ℚ_[p]) * r, by rw [hr]; simp⟩

/-- **Good reduction gives `f` over `ℤ_p`**: of degree `2g + 1`, unit leading coefficient,
squarefree reduction. -/
lemma goodRed_model {P : Lvl 0} (hgood : GoodRed p P) :
    ∃ f : ℤ_[p][X], f.map ψ = (numQ P).map (algebraMap ℚ 𝕂) ∧ f.natDegree = 2 * genus P + 1 ∧
      IsUnit f.leadingCoeff ∧ Squarefree (f.map red) := by
  obtain ⟨hint, hlc, hodd, hsq⟩ := hgood
  choose w hw hwr using fun i => exists_ratInt' (p := p) (hint i)
  obtain ⟨f, hf⟩ := exists_lift_poly (P := (numQ P).map (Rat.castHom ℚ_[p])) fun i => by
    rw [coeff_map, ← pcoeff_eq, eq_ratCast, ← hw i]; exact PadicInt.norm_le_one _
  have hcf : ∀ i, f.coeff i = w i := fun i => coe_injective (by
    have := congrArg (fun Q => Q.coeff i) hf
    simp only [coeff_map, eq_ratCast] at this
    rw [this, ← pcoeff_eq]; exact (hw i).symm)
  have hmap : f.map ψ = (numQ P).map (algebraMap ℚ 𝕂) := by
    rw [psi_eq_comp, ← Polynomial.map_map, hf, Polynomial.map_map]
    congr 1
  have hdeg : f.natDegree = pdeg P := by
    rw [← natDegree_map_eq_of_injective psi_injective, hmap,
      natDegree_map_eq_of_injective (algebraMap ℚ 𝕂).injective, ← pdeg_eq]
  refine ⟨f, hmap, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hodd; rw [hdeg]; simp only [genus, hk]; omega
  · rw [isUnit_iff_red, leadingCoeff, hdeg, hcf, hwr]; exact hlc
  · have : f.map red = tp (pbarPoly p P) := by
      ext k
      rw [coeff_map, hcf, hwr, tp_pbarPoly (e := ⟨p, 0, 0, 0⟩)]
    rw [this]; exact hsq

/-- **T8 (Theorem K, curve level).** Odd `p`, good reduction, `X` valid and reduced of degree
`1 ≤ deg ≤ g` with the disc pattern over `ℚ̄_p` through `σ`, and every integral root of `u` in the
disc of a point of `ℤ_p` (`hcen`; amendment of 2026-11-14, found during the build): no positive
multiple of `X` is principal, in a realization over `ℚ̄_p`. -/
theorem kernel_K (hp2 : p ≠ 2) {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (hgood : GoodRed p inp.P)
    {L : Type} [Field L] [Differential L] [Algebra (PadicAlgCl p) L]
    (R : HypRealization inp (PadicAlgCl p) L) (σ : QF res.d →+* PadicAlgCl p)
    (X : MP (QF res.d)) (hX : X.Valid (polyQF res.d inp.P)) (hdeg : X.u.natDegree ≤ genus inp.P)
    (hX0 : 1 ≤ X.u.natDegree)
    (hσ : ratMP X = true ∨ ∃ r : ℚ_[p], σ (QF.ω res.d) = (r : PadicAlgCl p))
    (hK1 : K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v))
    (hcen : ∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - (c : PadicAlgCl p)‖ < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ Prin (checkCurve_of_checkRes hres) R ((N : ℤ) • mpDiv σ X) := by
  intro hprin
  set hcc := checkCurve_of_checkRes hres
  have hodd : Odd (pdeg inp.P) := hgood.2.2.1
  obtain ⟨f, hfψ, hfdeg, hflc, hfsq⟩ := goodRed_model hgood
  have hPk : Pk (C := 𝕂) inp = f.map ψ := by rw [hfψ]; rfl
  have hF : polyCl σ (polyQF res.d inp.P) = f.map ψ := by
    rw [polyCl, tp_polyQF_map, hPk]
  -- V6: the descended function
  obtain ⟨A, B₁, hAB, hrat, hall⟩ := principal_descent hcc hodd X MP.zero hX (zero_valid _) N R σ
    (by obtain ⟨w, hw⟩ := hprin
        exact ⟨w, hasDivG_congr hcc R rfl (by rw [mpDiv_zero, sub_zero]) hw⟩)
  have hd := hall (PadicAlgCl p) L R σ
  -- read over `ℚ_p`
  have hzero : ∀ j, ((MP.zero : MP (QF res.d)).u.coeff j).im = 0 ∧
      ((MP.zero : MP (QF res.d)).v.coeff j).im = 0 := fun j => by
    simp only [MP.zero, CPolynomial.coeff_toPoly, CPolynomial.toPoly_one, CPolynomial.toPoly_zero,
      Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp [QuadraticAlgebra.im_one]
  have hratAB : ratMP X = true → ∀ i, (A.coeff i).im = 0 ∧ (B₁.coeff i).im = 0 := fun hr =>
    hrat fun j => ⟨(ratMP_spec hr).1 j, (ratMP_spec hr).2 j, (hzero j).1, (hzero j).2⟩
  have hcase : ∀ Y : Poly (QF res.d), (ratMP X = true → ∀ i, (Y.coeff i).im = 0) →
      ∃ Yp : ℚ_[p][X], Yp.map (algebraMap ℚ_[p] 𝕂) = (tp Y).map σ := fun Y hY => by
    refine qp_model σ Y ?_
    rcases hσ with h | h
    · exact Or.inl (hY h)
    · exact Or.inr h
  obtain ⟨Ap, hAp⟩ := hcase A fun hr i => (hratAB hr i).1
  obtain ⟨Bp, hBp⟩ := hcase B₁ fun hr i => (hratAB hr i).2
  have hAB' : Ap ≠ 0 ∨ Bp ≠ 0 := by
    have key : ∀ (Y : Poly (QF res.d)) (Yp : ℚ_[p][X]),
        Yp.map (algebraMap ℚ_[p] 𝕂) = (tp Y).map σ → Y ≠ 0 → Yp ≠ 0 := by
      intro Y Yp hY hY0 h0
      rw [h0, Polynomial.map_zero] at hY
      apply hY0
      apply CPolynomial.toPoly_injective
      rw [(Polynomial.map_eq_zero_iff σ.injective).1 hY.symm, CPolynomial.toPoly_zero]
    rcases hAB with h | h
    · exact Or.inl (key A Ap hAp h)
    · exact Or.inr (key B₁ Bp hBp h)
  obtain ⟨cc, Az, Bz, hcc0, hAz, hBz, hprim⟩ := exists_primitive Ap Bp hAB'
  have Aψ : Az.map ψ = C (algebraMap ℚ_[p] 𝕂 cc) * (tp A).map σ := by
    rw [psi_eq_comp, ← Polynomial.map_map, hAz, Polynomial.map_mul, Polynomial.map_C, hAp]
  have Bψ : Bz.map ψ = C (algebraMap ℚ_[p] 𝕂 cc) * (tp B₁).map σ := by
    rw [psi_eq_comp, ← Polynomial.map_map, hBz, Polynomial.map_mul, Polynomial.map_C, hBp]
  -- the function `Az + Bz·y` has divisor `N·X`
  set U := polyCl σ X.u with hUdef
  set V := polyCl σ X.v with hVdef
  have hk : algebraMap ℚ_[p] 𝕂 cc ≠ 0 := (_root_.map_ne_zero _).2 hcc0
  have hdiv : HasDivG hcc R (xr R (Az.map ψ) + xr R (Bz.map ψ) * R.y) ((N : ℤ) • mpDivC U V) := by
    have h2 := hasDivG_mul hcc R (hasDivG_xrC hcc R hk) hd
    refine hasDivG_congr hcc R ?_ ?_ h2
    · rw [Aψ, Bψ]
      simp only [MP.zero, CPolynomial.toPoly_one, Polynomial.map_one, map_one, one_pow, div_one, xr,
        RingHom.comp_apply, R.psi_algebraMap, map_mul, Polynomial.aeval_C]
      ring
    · rw [zero_add, mpDiv_zero, sub_zero, mpDiv_eq_mpDivC]; rfl
  -- validity
  rw [valid_iff] at hX
  obtain ⟨hXm, hXv, hXd⟩ := hX
  have hU : U.Monic := hXm.map σ
  have hUV : U ∣ f.map ψ - V ^ 2 := by
    have := Polynomial.map_dvd σ hXd
    rw [Polynomial.map_sub, Polynomial.map_pow, tp_polyQF_map, hPk] at this
    exact this
  have hUdeg : U.natDegree = X.u.natDegree := by
    rw [hUdef, polyCl, natDegree_map_eq_of_injective σ.injective, ← CPolynomial.natDegree_toPoly]
  have hV : V.natDegree ≤ genus inp.P + 1 := by
    have h1 : V.natDegree ≤ (tp X.v).natDegree := by rw [hVdef, polyCl]; exact natDegree_map_le
    rcases hXv with h0 | hlt
    · rw [h0, natDegree_zero] at h1; omega
    · have hdeg' : (tp X.u).natDegree ≤ genus inp.P := by rw [← CPolynomial.natDegree_toPoly]; exact hdeg
      omega
  -- the divisor facts
  obtain ⟨⟨κ, hκ, hF1⟩, hF2, hF3⟩ := divisor_factsT8 hcc R
    (by rw [hPk, natDegree_map_eq_of_injective psi_injective, hfdeg]; exact odd_two_mul_add_one _)
    hU (by rw [hPk]; exact hUV) hN hdiv
  rw [hPk] at hF1
  have hF1' : (Az ^ 2 - Bz ^ 2 * f).map ψ = C κ * U ^ N := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]; exact hF1
  have hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α := fun α hα => by
    have h0 := (mem_roots hU.ne_zero).1 hα
    obtain ⟨Q, hQ⟩ := hUV
    have := congrArg (eval α) hQ
    rw [eval_mul, h0.eq_zero, zero_mul, eval_sub, eval_pow, sub_eq_zero] at this
    exact this.symm
  rw [hF] at hK1
  have hcen' : ∀ α ∈ U.roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - ψ c‖ < 1 := hcen
  exact kernel_core_padic hp2 (by omega) hfdeg hflc hfsq hprim hU (by omega) (by omega) hV hUV hκ hN
    hF1' hF2 hF3 hF4 hK1 hcen'

end Risch.JacK
