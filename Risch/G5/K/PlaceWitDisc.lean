import Risch.G5.K.PlaceWit
import Risch.G5.K.CompPlace
import Risch.G5.K.CompRep
import Risch.G5.K.CompleteDefs
import Risch.G5.K.RedPrim
import Risch.G5.K.NilDisc
import Risch.G5.Base.PlaceWitDisc

/-!
# ADR 0058 part A S2: witnesses in `A`'s disc, over `K` (G5 `PlaceWitDisc`)

`main`'s W4 (G-S4) over `K`, the readings through `σ₀ : K →+* ℚ_[p]` (`embσ σ₀` into `𝕂`). ADR 0057
Appendix D's signed texts, verbatim: **K0-H8 `hom_eq_evKK`**, **K0-H9 `overPl_of_homK`**, **K0-H9′
`close_of_homK`**, **K0-H15 `exists_resMap_piK`**. The facts over `𝕂` only are `main`'s
(`Risch.G5.Base.PlaceWitDisc`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Branch

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

lemma map_mem_intSR_of_intσ (a : Poly K) (ha : ∀ i, ‖σ₀ (a.coeff i)‖ ≤ 1) :
    (CPolynomial.toPoly a).map (embσ σ₀) ∈ G5.intSR (p := p) := fun k => by
  rw [coeff_map, norm_embσ, ← CPolynomial.coeff_toPoly]; exact ha k

/-- **The truncated branch** (through `σ₀`). For `yAⁿ = f(xA)` with `σ₀ xA` integral and `σ₀ yA` a
unit (`p ∤ n`), a polynomial `G = yA + X·Q` with `σ₀`-integral coefficients and `Gⁿ ≡ f(xA + X)
(mod X^K)`, the error `X^K·H` integral. -/
lemma exists_branch_approxσ (f : Poly K) (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (hpn : ¬ p ∣ n) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (hA : yA ^ n = (CPolynomial.toPoly f).eval xA) (Kc : ℕ) :
    ∃ G H Q : K[X], G.map (embσ σ₀) ∈ G5.intSR (p := p) ∧ H.map (embσ σ₀) ∈ G5.intSR (p := p) ∧
      Q.map (embσ σ₀) ∈ G5.intSR (p := p) ∧ G = Polynomial.C yA + X * Q ∧
      G ^ n - (CPolynomial.toPoly f).comp (X + Polynomial.C xA) = X ^ Kc * H := by
  set F : K[X] := (CPolynomial.toPoly f).comp (X + Polynomial.C xA) with hFdef
  have hFint : F.map (embσ σ₀) ∈ G5.intSR (p := p) := by
    rw [hFdef, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    exact G5.comp_mem_intSR (map_mem_intSR_of_intσ σ₀ f hfi)
      (Subring.add_mem _ G5.X_mem_intSR (G5.C_mem_intSR (by rw [norm_embσ]; exact hx)))
  have hyA0 : yA ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hy; exact zero_ne_one hy
  set Fh : (PowerSeries K)[X] := X ^ n - Polynomial.C (F : PowerSeries K) with hFh
  have hF0 : PowerSeries.constantCoeff (F : PowerSeries K) = (CPolynomial.toPoly f).eval xA := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hFdef,
      coeff_zero_eq_eval_zero, eval_comp]
    simp
  have h₁ : (Fh.map PowerSeries.constantCoeff).eval yA = 0 := by
    rw [hFh]; simp [hF0, hA]
  have h₂ : (Fh.map PowerSeries.constantCoeff).derivative.eval yA ≠ 0 := by
    rw [hFh]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (pow_ne_zero _ hyA0)
  obtain ⟨Gs, hGs, hGs0⟩ := PowerSeries.exists_root_hensel Fh yA h₁ h₂
  have hGn : Gs ^ n = (F : PowerSeries K) := by
    have := hGs.eq_zero
    rw [hFh] at this
    simpa [sub_eq_zero] using this
  have hGint : ∀ k, ‖embσ σ₀ (PowerSeries.coeff k Gs)‖ ≤ 1 := by
    set Gp := PowerSeries.map σ₀ Gs
    have hFp : G5.IntPS (PowerSeries.map σ₀ (F : PowerSeries K)) := fun k => by
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, ← norm_embσ]
      have := hFint k
      rwa [coeff_map] at this
    have hGp := G5.intPS_branch n hn hpn _ Gp hFp (by rw [← map_pow, hGn]) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hGs0]
      exact hy)
    intro k
    have := hGp k
    rwa [PowerSeries.coeff_map, ← norm_embσ] at this
  set G : K[X] := PowerSeries.trunc (Kc + 1) Gs with hG
  have hGm : G.map (embσ σ₀) ∈ G5.intSR (p := p) := fun k => by
    rw [coeff_map, hG, PowerSeries.coeff_trunc]
    split_ifs
    · exact hGint k
    · simp
  have hG0 : G.coeff 0 = yA := by
    rw [hG, PowerSeries.coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hGs0]
  obtain ⟨Q, hQ⟩ : X ∣ G - Polynomial.C yA := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, hG0, sub_self]
  have hQm : Q.map (embσ σ₀) ∈ G5.intSR (p := p) := by
    refine G5.mem_intSR_of_X_pow_mul 1 ?_
    rw [pow_one, ← Polynomial.map_X (embσ σ₀), ← Polynomial.map_mul, ← hQ, Polynomial.map_sub,
      Polynomial.map_C]
    exact Subring.sub_mem _ hGm (G5.C_mem_intSR (by rw [norm_embσ]; exact hy.le))
  obtain ⟨H', hH'⟩ : X ^ (Kc + 1) ∣ G ^ n - F := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [coeff_sub, sub_eq_zero]
    have h1 : (G ^ n).coeff m =
        PowerSeries.coeff m (PowerSeries.trunc (Kc + 1) ((G : PowerSeries K) ^ n) : PowerSeries K) := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_of_eq_true _ _ (eq_true hm),
        ← Polynomial.coe_pow, Polynomial.coeff_coe]
    rw [h1, hG, PowerSeries.trunc_trunc_pow, hGn, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left_of_eq_true _ _ (eq_true hm), Polynomial.coeff_coe]
  have hH'm : H'.map (embσ σ₀) ∈ G5.intSR (p := p) := by
    refine G5.mem_intSR_of_X_pow_mul (Kc + 1) ?_
    rw [← Polynomial.map_X (embσ σ₀), ← Polynomial.map_pow, ← Polynomial.map_mul, ← hH',
      Polynomial.map_sub, Polynomial.map_pow]
    exact Subring.sub_mem _ (Subring.pow_mem _ hGm _) hFint
  refine ⟨G, X * H', Q, hGm, ?_, hQm, by rw [← hQ]; ring, by rw [hH']; ring⟩
  rw [Polynomial.map_mul, Polynomial.map_X]
  exact Subring.mul_mem _ G5.X_mem_intSR hH'm

end Branch

section Bridge

lemma toPoly_nredK {μ : Poly K} (hm : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    CPolynomial.toPoly (nred μ a) = CPolynomial.toPoly a %ₘ CPolynomial.toPoly μ := by
  rw [nred, toPoly_mod_monic hm, ← modByMonic_eq_mod _ hm]

lemma nred_eq_of_evK {μ : Poly K} (hm : (CPolynomial.toPoly μ).Monic) {a b : Poly K}
    (h : Risch.GC.K.ev μ a = Risch.GC.K.ev μ b) : nred μ a = nred μ b := by
  apply CPolynomial.toPoly_injective
  rw [toPoly_nredK hm, toPoly_nredK hm]
  refine modByMonic_eq_of_dvd_sub hm ?_
  rw [Risch.GC.K.ev_apply, Risch.GC.K.ev_apply, AdjoinRoot.mk_eq_mk] at h
  exact h

lemma toPoly_powMod_nilPK {μ : Poly K} (hm : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    ∀ k, CPolynomial.toPoly (powModK μ a k) = CPolynomial.toPoly a ^ k %ₘ CPolynomial.toPoly μ
  | 0 => by rw [powModK, toPoly_nredK hm, CPolynomial.toPoly_one, pow_zero]
  | k + 1 => by
    rw [powModK, toPoly_nredK hm, CPolynomial.toPoly_mul, toPoly_powMod_nilPK hm a k, pow_succ]
    refine modByMonic_eq_of_dvd_sub hm ?_
    have := modByMonic_add_div (CPolynomial.toPoly a ^ k) (CPolynomial.toPoly μ)
    have e : CPolynomial.toPoly a ^ k %ₘ CPolynomial.toPoly μ * CPolynomial.toPoly a -
        CPolynomial.toPoly a ^ k * CPolynomial.toPoly a =
        CPolynomial.toPoly μ * (-(CPolynomial.toPoly a ^ k /ₘ CPolynomial.toPoly μ * CPolynomial.toPoly a)) := by
      linear_combination CPolynomial.toPoly a * this
    rw [e]; exact dvd_mul_right _ _

omit [CharZero K] in
lemma nilP_congrK (R : DegOnePrime K) (μ : Poly K) {a b : Poly K} (h : nred μ a = nred μ b) :
    nilPK R μ a = nilPK R μ b := by
  simp only [nilPK, h]

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p

lemma polyInt_of_mapσ (a : Poly K) (h : (CPolynomial.toPoly a).map (embσ σ₀) ∈ G5.intSR (p := R.p)) :
    polyIntK R a = true := by
  simp only [polyIntK, List.all_eq_true, List.mem_range]
  intro i _
  refine (hR.isInt_iff _).2 ?_
  have := h i
  rwa [coeff_map, ← CPolynomial.coeff_toPoly, norm_embσ] at this

lemma polyZero_of_mapσ (a : Poly K) (h : G5.SmallP ((CPolynomial.toPoly a).map (embσ σ₀))) :
    polyZeroK R a = true := by
  simp only [polyZeroK, List.all_eq_true, List.mem_range]
  intro i _
  have hlt := h i
  rw [coeff_map, ← CPolynomial.coeff_toPoly, norm_embσ] at hlt
  simp only [pZeroK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨(hR.isInt_iff _).2 hlt.le, ?_⟩
  rw [← hR.res_eq _ hlt.le]
  set z : ℤ_[R.p] := ⟨σ₀ (CPolynomial.coeff a i), hlt.le⟩ with hzdef
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[R.p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; exact hlt
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  exact hm

/-- `nilPK` from its reading over `𝕂` through `σ₀`. -/
lemma nilP_of_mapσ (μ a : Poly K) (hm : (CPolynomial.toPoly μ).Monic)
    (hμ : (CPolynomial.toPoly μ).map (embσ σ₀) ∈ G5.intSR (p := R.p))
    (h1 : (CPolynomial.toPoly a).map (embσ σ₀) %ₘ (CPolynomial.toPoly μ).map (embσ σ₀) ∈ G5.intSR (p := R.p))
    (h2 : G5.SmallP (((CPolynomial.toPoly a).map (embσ σ₀) %ₘ (CPolynomial.toPoly μ).map (embσ σ₀)) ^
      (CPolynomial.toPoly μ).natDegree %ₘ (CPolynomial.toPoly μ).map (embσ σ₀))) : nilPK R μ a = true := by
  have e1 : (CPolynomial.toPoly (nred μ a)).map (embσ σ₀) =
      (CPolynomial.toPoly a).map (embσ σ₀) %ₘ (CPolynomial.toPoly μ).map (embσ σ₀) := by
    rw [toPoly_nredK hm, Polynomial.map_modByMonic _ hm]
  simp only [nilPK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, polyInt_of_mapσ R hR μ hμ⟩, polyInt_of_mapσ R hR _ (e1 ▸ h1)⟩, polyZero_of_mapσ R hR _ ?_⟩
  · rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]; exact hm.coeff_natDegree
  · rw [toPoly_powMod_nilPK hm, Polynomial.map_modByMonic _ hm, Polynomial.map_pow, e1,
      CPolynomial.natDegree_toPoly]
    exact h2

end Bridge

end Risch.G5.K
