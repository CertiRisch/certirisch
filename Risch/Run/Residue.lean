import Risch.Run.LimIntX
import Risch.Run.Witness
import Risch.Monomial.HermiteReduce
import Risch.Monomial.ResultantMap
import Risch.Rational.RothsteinTrager
import Risch.Rational.LogResultant

/-!
# The residue exit and the IPP step on `Lvl n` (ADR 0005 P10b)

* `rtResultantM`: the executable Rothstein–Trager resultant `res_t(d, a − z·B)` in a monomial
  extension, by evaluation at `z = 0, …, deg d + N` (fixed sizes `deg d`, `N = max(deg a, deg B)`)
  and Lagrange interpolation. `toPoly_rtResultantM`: it is `monoRTResultant` (review M-2).
* `rm_num_denom_of_isReduced`, `hermiteReduceM_map`, `residueInputsX(_spec)`: the residue exit's
  inputs on the model, normalized (review M-3).
* `ippEntryX(_some)`, `ippFromEntry(_none)`: the IPP entry test (a non-polynomial remainder is an
  internal error, never a "no").
* `ippCheckX`, `ippNextX` and their transfer (A24, A25).
-/

namespace Risch.Run

open Polynomial CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

local notation "𝒟" η => Differential.implicitDeriv η

/-! ## The resultant (review M-2) -/

section Resultant

variable {k : Type*} [Field k] [Differential k]

/-- The Sylvester matrix of `(d, a − z·B)` is affine in `z`. -/
theorem sylvester_rtB (a B d : k[X]) (m n : ℕ) :
    sylvester (d.map C) (a.map C - C X * B.map C) m n =
      (X : k[X]) • (sylvester 0 (-B) m n).map C + (sylvester d a m n).map C := by
  ext i j
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> simp [coeff_map, coeff_C_mul, sub_eq_neg_add]
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> simp [coeff_map]

/-- `deg_z r ≤ deg d + N`. -/
theorem natDegree_monoRTResultant_le (η a d : k[X]) :
    (monoRTResultant η a d).natDegree ≤ d.natDegree + (rtPoly η a d).natDegree := by
  rw [monoRTResultant, resultant, ← rtPoly, rtPoly, sylvester_rtB]
  simpa using natDegree_det_X_add_C_le (sylvester 0 (-((𝒟 η) d)) _ _) (sylvester d a _ _)

/-- The `t`-degree of `a − z·B` is `max(deg a, deg B)` (no cancellation: `z` separates). -/
theorem natDegree_rtPoly (η a d : k[X]) :
    (rtPoly η a d).natDegree = max a.natDegree ((𝒟 η) d).natDegree := by
  set B := (𝒟 η) d
  refine le_antisymm ?_ ?_
  · refine (natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
    · exact natDegree_map_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_map_le
  · have hc : ∀ j, (rtPoly η a d).coeff j = C (a.coeff j) - X * C (B.coeff j) := fun j => by
      simp [rtPoly, coeff_map, coeff_C_mul, B]
    rcases le_total a.natDegree B.natDegree with h | h
    · rw [max_eq_right h]
      by_cases hB : B = 0
      · rw [hB, natDegree_zero]; exact Nat.zero_le _
      refine le_natDegree_of_ne_zero ?_
      rw [hc]
      intro h0
      have := congrArg (fun p => p.coeff 1) h0
      simp only [coeff_sub, coeff_C, coeff_X_mul, coeff_zero] at this
      simp at this
      exact hB this
    · rw [max_eq_left h]
      by_cases ha : a = 0
      · rw [ha, natDegree_zero]; exact Nat.zero_le _
      refine le_natDegree_of_ne_zero ?_
      rw [hc]
      intro h0
      have := congrArg (fun p => p.coeff 0) h0
      simp only [coeff_sub, coeff_C_zero, coeff_X_mul_zero, sub_zero, coeff_zero] at this
      exact ha (leadingCoeff_eq_zero.mp this)

variable [DecidableEq k]

/-- **The executable Rothstein–Trager resultant in a monomial extension** (signed off, Appendix H
v5; fixed sizes, F1). -/
def rtResultantM (a B d : Poly k) : Poly k :=
  CPolynomial.CLagrange.interpolate (Finset.range (d.natDegree + max a.natDegree B.natDegree + 1))
    (fun i : ℕ => (i : k))
    (fun i : ℕ => Poly.resultantMN d (a - CPolynomial.C (i : k) * B) d.natDegree
      (max a.natDegree B.natDegree))

/-- **Agreement**: it is `monoRTResultant` when `B` is `𝒟η d`. -/
theorem toPoly_rtResultantM [CharZero k] (η : k[X]) (a B d : Poly k)
    (hB : CPolynomial.toPoly B = (𝒟 η) (CPolynomial.toPoly d))
    (_hdeg : (CPolynomial.toPoly a).natDegree < (CPolynomial.toPoly d).natDegree) :
    CPolynomial.toPoly (rtResultantM a B d) =
      monoRTResultant η (CPolynomial.toPoly a) (CPolynomial.toPoly d) := by
  set τa := CPolynomial.toPoly a
  set τd := CPolynomial.toPoly d
  set N := max a.natDegree B.natDegree
  have hda : a.natDegree = τa.natDegree := CPolynomial.natDegree_toPoly a
  have hdd : d.natDegree = τd.natDegree := CPolynomial.natDegree_toPoly d
  have hdB : B.natDegree = ((𝒟 η) τd).natDegree := by
    rw [← hB]; exact CPolynomial.natDegree_toPoly B
  have hN : (rtPoly η τa τd).natDegree = N := by
    rw [natDegree_rtPoly, ← hda, ← hdB]
  have hvals : ∀ i : ℕ, Poly.resultantMN d (a - CPolynomial.C (i : k) * B) d.natDegree N =
      (monoRTResultant η τa τd).eval (i : k) := by
    intro i
    have hdeg : (a - CPolynomial.C (i : k) * B : Poly k).natDegree ≤ N := by
      rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
        CPolynomial.C_toPoly]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
      · rw [← CPolynomial.natDegree_toPoly]
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [← CPolynomial.natDegree_toPoly])
    rw [eval_monoRTResultant, hN, Poly.toPoly_resultantMN _ _ le_rfl hdeg,
      CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hB, hdd]
  rw [rtResultantM, CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  symm
  have hinj : Set.InjOn (fun i : ℕ => (i : k)) ↑(Finset.range (d.natDegree + N + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun i _ => (hvals i).symm
  rw [Finset.card_range]
  refine (Polynomial.degree_le_natDegree).trans_lt ?_
  have := natDegree_monoRTResultant_le η τa τd
  rw [hN, ← hdd] at this
  exact_mod_cast (show (monoRTResultant η τa τd).natDegree < d.natDegree + N + 1 by omega)

end Resultant

/-! ## Normalization at the residue exit (review M-3) -/

section Normalize

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

theorem rm_toRatFunc (φ : K →+* L) (f : RatFn K) : rm φ f = ratFuncMap φ f.toRatFunc := rfl

/-- **`hnorm` for reduced fractions.** A reduced `RatFn` maps to its `RatFunc` numerator and
denominator. -/
theorem rm_num_denom_of_isReduced (φ : K →+* L) (f : RatFn K) (hf : f.IsReduced) :
    (rm φ f).num = pm φ f.num ∧ (rm φ f).denom = pm φ f.den := by
  have hcop : IsCoprime (CPolynomial.toPoly f.num) (CPolynomial.toPoly f.den) :=
    Poly.isCoprime_of_gcdMonic_eq_one hf.2
  have hmon : (CPolynomial.toPoly f.den).Monic := (CPolynomial.monic_toPoly_iff _).mp hf.1
  rw [rm_eq]
  exact num_denom_div_of_isCoprime (hcop.map (mapRingHom φ)) (hmon.map φ)

end Normalize

/-! ## Hermite reduction under `φ` (A23) and the residue inputs -/

section Hermite

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] [CharZero K]
  {L : Type*} [Field L] [Differential L] [CharZero L]

/-- The denominator of a reduced `RatFn`'s `RatFunc` is its `den`. -/
theorem denom_toRatFunc_of_isReduced (f : RatFn K) (hf : f.IsReduced) :
    f.toRatFunc.denom = CPolynomial.toPoly f.den := by
  have hcop : IsCoprime (CPolynomial.toPoly f.num) (CPolynomial.toPoly f.den) :=
    Poly.isCoprime_of_gcdMonic_eq_one hf.2
  have hmon : (CPolynomial.toPoly f.den).Monic := (CPolynomial.monic_toPoly_iff _).mp hf.1
  rw [RatFn.toRatFunc]
  exact (num_denom_div_of_isCoprime hcop hmon).2

/-- The transfer of Hermite's three properties, for any `(g, h, r)` with `h`, `r` reduced. -/
theorem hermite_core_map (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (f g h r : RatFn K)
    (hh : h.IsReduced) (hr : r.IsReduced)
    (hf : f.toRatFunc = monomialDerivation (algebraMap K[X] (RatFunc K) (CPolynomial.toPoly η))
      g.toRatFunc + h.toRatFunc + r.toRatFunc)
    (hs : IsSimpleElt (CPolynomial.toPoly η) h.toRatFunc)
    (hre : IsReducedElt (CPolynomial.toPoly η) r.toRatFunc) :
    rm φ f = monomialDerivation (algebraMap L[X] (RatFunc L) (pm φ η)) (rm φ g) + rm φ h + rm φ r ∧
      IsSimpleElt (pm φ η) (rm φ h) ∧ IsReducedElt (pm φ η) (rm φ r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rm_toRatFunc, hf, map_add, map_add, monomialDerivation_apply,
      ratFuncMap_monomialDeriv φ hD, ← monomialDerivation_apply, ratFuncMap_algebraMap]
    rfl
  · unfold IsSimpleElt IsNormalPoly at hs ⊢
    rw [(rm_num_denom_of_isReduced φ _ hh).2]
    rw [denom_toRatFunc_of_isReduced _ hh] at hs
    have := hs.map (mapRingHom φ)
    simp only [coe_mapRingHom] at this
    rwa [implicitDeriv_map φ hD] at this
  · unfold IsReducedElt IsSpecialPoly at hre ⊢
    rw [(rm_num_denom_of_isReduced φ _ hr).2]
    rw [denom_toRatFunc_of_isReduced _ hr] at hre
    have := Polynomial.map_dvd φ hre
    rwa [implicitDeriv_map φ hD] at this

/-- **(T) A23.** Hermite reduction's proved properties transfer to the mapped data. -/
theorem hermiteReduceM_map (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (f : RatFn K) :
    let ghr := RatFn.hermiteReduceM η f
    rm φ f = monomialDerivation (algebraMap L[X] (RatFunc L) (pm φ η)) (rm φ ghr.1) +
        rm φ ghr.2.1 + rm φ ghr.2.2 ∧
      IsSimpleElt (pm φ η) (rm φ ghr.2.1) ∧ IsReducedElt (pm φ η) (rm φ ghr.2.2) := by
  have hred1 : (RatFn.hermiteReduceM η f).2.1.IsReduced :=
    (RatFn.hermiteReduceM_isReduced η f).2.1
  have hred2 : (RatFn.hermiteReduceM η f).2.2.IsReduced :=
    (RatFn.hermiteReduceM_isReduced η f).2.2
  have hspec := RatFn.hermiteReduceM_spec η f
  generalize RatFn.hermiteReduceM η f = ghr at hred1 hred2 hspec ⊢
  obtain ⟨g, h, r⟩ := ghr
  obtain ⟨hf, hs, hr, -⟩ := hspec
  exact hermite_core_map φ hD η f g h r hred1 hred2 hf hs hr

/-- The residue stage's inputs from Hermite's simple part `h`: `h = q + a/d`, `deg a < deg d`
(the project's `divR` and unscaled `modU`). -/
def residueInputsX (h : RatFn K) : Poly K × Poly K × Poly K :=
  (CPolynomial.divR h.num h.den, CPolynomial.modU h.num h.den, h.den)

/-- The residue inputs of a reduced, simple `h`, on the model. -/
theorem residueInputs_core (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (h : RatFn K)
    (hred : h.IsReduced) (hs : IsSimpleElt (CPolynomial.toPoly η) h.toRatFunc) :
    rm φ h = algebraMap L[X] (RatFunc L) (pm φ (CPolynomial.divR h.num h.den)) +
        algebraMap L[X] (RatFunc L) (pm φ (CPolynomial.modU h.num h.den)) /
          algebraMap L[X] (RatFunc L) (pm φ h.den) ∧
      IsNormalPoly (pm φ η) (pm φ h.den) ∧
      IsCoprime (pm φ (CPolynomial.modU h.num h.den)) (pm φ h.den) ∧
      (pm φ (CPolynomial.modU h.num h.den)).degree < (pm φ h.den).degree := by
  set q := CPolynomial.divR h.num h.den
  set a := CPolynomial.modU h.num h.den
  have hd0 : CPolynomial.toPoly h.den ≠ 0 := Poly.toPoly_ne_zero h.den_ne_zero
  have hq : CPolynomial.toPoly q = CPolynomial.toPoly h.num / CPolynomial.toPoly h.den := by
    rw [show q = h.num / h.den from CPolynomial.divR_eq _ _]
    exact CPolynomial.div_toPoly_eq_div _ _
  have ha : CPolynomial.toPoly a = CPolynomial.toPoly h.num % CPolynomial.toPoly h.den :=
    CPolynomial.modU_toPoly _ _ h.den_ne_zero
  have hdiv : CPolynomial.toPoly h.num =
      CPolynomial.toPoly h.den * CPolynomial.toPoly q + CPolynomial.toPoly a := by
    rw [hq, ha]; exact (EuclideanDomain.div_add_mod _ _).symm
  have hcop : IsCoprime (CPolynomial.toPoly h.num) (CPolynomial.toPoly h.den) :=
    Poly.isCoprime_of_gcdMonic_eq_one hred.2
  have hφ0 : pm φ h.den ≠ 0 := (pm_eq_zero_iff φ _).not.mpr h.den_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rm_eq]
    have e : pm φ h.num = pm φ h.den * pm φ q + pm φ a := by
      simp only [pm]; rw [hdiv, Polynomial.map_add, Polynomial.map_mul]
    rw [e, map_add, map_mul, add_div, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hφ0)]
  · unfold IsSimpleElt IsNormalPoly at hs
    rw [denom_toRatFunc_of_isReduced _ hred] at hs
    have := hs.map (mapRingHom φ)
    simp only [coe_mapRingHom] at this
    rwa [implicitDeriv_map φ hD] at this
  · have hc : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly h.den) := by
      have e : CPolynomial.toPoly a =
          CPolynomial.toPoly h.num + (-CPolynomial.toPoly q) * CPolynomial.toPoly h.den := by
        rw [hdiv]; ring
      rw [e]
      exact hcop.add_mul_right_left _
    exact hc.map (mapRingHom φ)
  · rw [pm, pm, degree_map_eq_of_injective φ.injective, degree_map_eq_of_injective φ.injective,
      ha]
    exact Polynomial.degree_mod_lt _ hd0

/-- **(T) The residue exit's inputs on the model (review M-3).** -/
theorem residueInputsX_spec (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) (f : RatFn K) :
    let h := (RatFn.hermiteReduceM η f).2.1
    let qad := residueInputsX h
    rm φ h = algebraMap L[X] (RatFunc L) (pm φ qad.1) +
        algebraMap L[X] (RatFunc L) (pm φ qad.2.1) / algebraMap L[X] (RatFunc L) (pm φ qad.2.2) ∧
      IsNormalPoly (pm φ η) (pm φ qad.2.2) ∧ IsCoprime (pm φ qad.2.1) (pm φ qad.2.2) ∧
      (pm φ qad.2.1).degree < (pm φ qad.2.2).degree := by
  have hred1 : (RatFn.hermiteReduceM η f).2.1.IsReduced :=
    (RatFn.hermiteReduceM_isReduced η f).2.1
  have hspec := RatFn.hermiteReduceM_spec η f
  generalize RatFn.hermiteReduceM η f = ghr at hred1 hspec ⊢
  obtain ⟨g, h, r⟩ := ghr
  obtain ⟨-, hs, -⟩ := hspec
  exact residueInputs_core φ hD η h hred1 hs

end Hermite

/-! ## The IPP entry (review M-3) -/

section Entry

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

/-- The remainder must lie in `k[t]`: after normalizing, a constant denominator `c` gives
`c⁻¹·num`; otherwise `none`. -/
def ippEntryX (rem : RatFn K) : Option (Poly K) :=
  if (RatFn.normalizeR rem).den.natDegree = 0 then
    some (CPolynomial.C ((RatFn.normalizeR rem).den.coeff 0)⁻¹ * (RatFn.normalizeR rem).num)
  else none

theorem ippEntryX_some (φ : K →+* L) (rem : RatFn K) (p : Poly K) (h : ippEntryX rem = some p) :
    rm φ rem = algebraMap L[X] (RatFunc L) (pm φ p) := by
  unfold ippEntryX at h
  set r := RatFn.normalizeR rem with hr
  split_ifs at h with hdeg
  cases h
  have hrr : rm φ rem = rm φ r := by
    rw [rm_toRatFunc, rm_toRatFunc, hr, RatFn.normalizeR_eq, RatFn.toRatFunc_normalize]
  rw [hrr, rm_eq]
  have hτ : CPolynomial.toPoly r.den = Polynomial.C (r.den.coeff 0) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (p := CPolynomial.toPoly r.den)
      (by rw [← CPolynomial.natDegree_toPoly]; exact hdeg),
      CPolynomial.coeff_toPoly]
  have hden : pm φ r.den = Polynomial.C (φ (r.den.coeff 0)) := by
    rw [pm, hτ, Polynomial.map_C]
  rw [hden, pm_mul, pm_C, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_inv₀,
    map_inv₀, div_eq_inv_mul]

/-- **A non-polynomial remainder answers `internalError`, never a negative.** -/
def ippFromEntry {k : Type*} (e : Option (Poly K)) (next : Poly K → IPPStep k) : IPPStep k :=
  match e with
  | some p => next p
  | none => .internalError

theorem ippFromEntry_none {k : Type*} (next : Poly K → IPPStep k) :
    ippFromEntry (k := k) none next = .internalError := rfl

end Entry

/-! ## The IPP check and step (A24, A25) -/

section IPP

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] {L : Type*} [Field L]
  [Differential L]

/-- The IPP check on `K` (`ipp_next`'s hypotheses). -/
def ippCheckX (η₀ : K) (p : Poly K) (b c : K) : Bool :=
  decide (p.leadingCoeff = b′ + c * η₀) && decide (c′ = 0)

/-- The IPP step `p − Dq₀`, `q₀ = c/(m+1)·t^(m+1) + b·t^m`. -/
def ippNextX (η₀ : K) (p : Poly K) (b c : K) : Poly K :=
  p - Poly.polyDM (CPolynomial.C η₀)
    (CPolynomial.C (c / (p.natDegree + 1)) * CPolynomial.X ^ (p.natDegree + 1) +
      CPolynomial.C b * CPolynomial.X ^ p.natDegree)

/-- **(T) A24.** -/
theorem ippCheckX_map (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (p : Poly K)
    (b c : K) (h : ippCheckX η₀ p b c = true) :
    (pm φ p).leadingCoeff = (φ b)′ + φ c * φ η₀ ∧ (φ c)′ = 0 := by
  simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · rw [leadingCoeff_pm, h.1, map_add, map_mul, hD]
  · rw [← hD, h.2, map_zero]

/-- **(C) A25.** -/
theorem ippNextX_agree [CharZero K] [CharZero L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′)
    (η₀ : K) (p : Poly K) (b c : K) :
    pm φ (ippNextX η₀ p b c) = pm φ p - (𝒟 (C (φ η₀)))
      (C (φ c / ((pm φ p).natDegree + 1)) * X ^ ((pm φ p).natDegree + 1) +
        C (φ b) * X ^ (pm φ p).natDegree) := by
  rw [ippNextX, pm_sub, pm_polyDM φ hD, pm_C, pm_add, pm_mul, pm_mul, pm_C, pm_C, pm_pow, pm_pow,
    pm_X, natDegree_pm, map_div₀]
  simp only [map_add, map_natCast, map_one]

end IPP

end Risch.Run
