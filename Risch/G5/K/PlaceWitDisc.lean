import Risch.G5.K.PlaceWit
import Risch.G5.K.CompPlace
import Risch.G5.K.CompRep
import Risch.G5.K.CompleteDefs
import Risch.G5.K.RedPrim
import Risch.G5.K.NilDisc
import Risch.G5.Base.PlaceWitDisc
import Risch.G5.K.RedGood2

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

section Points

-- `map_sum` on maps out of `OC C` (as `ringHom_ext_OCK`)
set_option synthInstance.maxHeartbeats 200000 in
/-- **K0-H8 (G5 `hom_eq_evK`, class A).** `ψ` agrees with `σ` on `K` (the hypothesis is over
`K[X]`, through `σ`). -/
theorem hom_eq_evKK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (ψ : OC C →+* T) (ξ : T)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) = a.eval₂ σ ξ) (a : OC C) :
    ψ a = evKσ σ (coOCK C hf gw hgw a) ξ (ψ (yOC C)) := by
  have ha : a = ∑ k : Fin C.n, algebraMap K[X] (OC C) (coOCK C hf gw hgw a k) * yOC C ^ (k : ℕ) := by
    apply Subtype.ext
    rw [coOC_specK C hf gw hgw a]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C)]
    rfl
  conv_lhs => rw [ha]
  rw [map_sum ψ, evKσ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul ψ, map_pow ψ, hξ]

/-- **K0-H9 (G5 `overPl_of_hom`, class A).** -/
theorem overPl_of_homK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ψ : OC C →+* T)
    (hker : RingHom.ker ψ = v.asIdeal) (ξ : T)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) = a.eval₂ σ ξ)
    (hon : ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ) :
    OverPlσ σ C f (.inl v) (some (ξ, ψ (yOC C))) := by
  refine ⟨hon, fun z b hz hval => ?_⟩
  set a : Risch.GC.K.OC C := ⟨z, mem_OC_of_inRK C hz⟩
  have ha : a ∈ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap
      (K := FF C)]
    exact hval
  rw [← hker, RingHom.mem_ker, hom_eq_evKK σ C hf gw hgw ψ ξ hξ a,
    inR_uniqueK C hf (coOC_specK C hf gw hgw a) hz] at ha
  exact ha

lemma yOC_pow_eqK (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) :
    yOC C ^ C.n = algebraMap K[X] (OC C) (CPolynomial.toPoly f) := by
  apply Subtype.ext
  have h := aeval_yF_toPolyK (C := C)
  rw [toPoly_of_superFK (C := C) hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
  push_cast
  exact h

/-- **K0-H9′ (G5 `close_of_hom`, class A; option (b); review L-1).** At a service prime realized by
`σ₀`, `ψ` agrees with `σ = (ℚ_p → 𝕂) ∘ σ₀` on `K[X]`. -/
theorem close_of_homK {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (ψ : OC C →+* PadicAlgCl p) (hker : RingHom.ker ψ = v.asIdeal) (ξ : PadicAlgCl p)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) =
      a.eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) ξ) :
    ‖ξ‖ ≤ 1 ∧ ‖ξ - algebraMap ℚ_[p] _ (σ₀ xA)‖ < 1 ∧ ‖ψ (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)‖ < 1 ∧
      ‖ψ (yOC C)‖ = 1 ∧
      ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) ξ ∧
      OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) (some (ξ, ψ (yOC C))) := by
  set σ : K →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀ with hσ
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  have hpow : ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ := by
    rw [← map_pow, yOC_pow_eqK C hf, hξ]
  have hP := overPl_of_homK σ C hf gw hgw v ψ hker ξ hξ hpow
  have hred := hV _ hP
  have hξ1 : ‖ξ‖ ≤ 1 := by
    by_contra hgt
    rw [G5.redPt, if_neg hgt] at hred
    exact absurd hred (by simp)
  rw [G5.redPt, if_pos hξ1, Option.some.injEq, Prod.mk.injEq] at hred
  have hnorm : ∀ a : K, ‖σ a‖ = ‖σ₀ a‖ := fun a => norm_embσ σ₀ a
  have hxA1 : ‖algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)‖ ≤ 1 := by rw [← hnorm] at hx; exact hx
  have hyA1 : ‖algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA)‖ = 1 := by rw [← hnorm] at hy; exact hy
  have hη1 : ‖ψ (yOC C)‖ ≤ 1 := by
    have hf1 : ‖(CPolynomial.toPoly f).eval₂ σ ξ‖ ≤ 1 := by
      rw [eval₂_eq_sum_range]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, hnorm, ← CPolynomial.coeff_toPoly]
      exact mul_le_one₀ (hfi i) (by positivity) (pow_le_one₀ (norm_nonneg _) hξ1)
    have h1 : ‖ψ (yOC C)‖ ^ C.n ≤ 1 := by rw [← norm_pow, hpow]; exact hf1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  have hyc : ‖ψ (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)‖ < 1 :=
    (Risch.JacK.rd_eq_iff hη1 hyA1.le).1 hred.2
  refine ⟨hξ1, (Risch.JacK.rd_eq_iff hξ1 hxA1).1 hred.1, hyc, ?_, hpow, hP⟩
  rw [← hyA1]; exact Risch.JacK.norm_eq_of_sub_lt (by rw [hyA1]; exact hyc)

end Points

section ResMap

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

open Classical in
/-- The roots in `𝕂` of `a ∈ K[X]` through `σ`. -/
noncomputable abbrev rootsKσ (σ : K →+* 𝕂) (a : K[X]) : Finset 𝕂 := (a.map σ).roots.toFinset

lemma card_rootsKσ (σ : K →+* 𝕂) {a : K[X]} (ha : Irreducible a) :
    (rootsKσ σ a).card = a.natDegree := by
  classical
  have hsep := (ha.separable).map (f := σ)
  rw [rootsKσ, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

lemma mem_rootsKσ (σ : K →+* 𝕂) {a : K[X]} (ha : a ≠ 0) {ξ : 𝕂} :
    ξ ∈ rootsKσ σ a ↔ a.eval₂ σ ξ = 0 := by
  classical
  rw [rootsKσ, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero ha), IsRoot, eval_map]

end ResMap

-- `map_sum`-free, but `RingHom.ext` on maps out of `OC C` (as `ringHom_ext_OCK`)
set_option synthInstance.maxHeartbeats 200000 in
/-- **K0-H15 (G5 `exists_resMap_pi`, the existential form; option (b); amended 2026-11-29: `hpn`).** At a
service prime `R` realized by `σ₀`, with `PadicAlgCl p = ℚ̄_p` and `σ = (ℚ_p → PadicAlgCl p) ∘ σ₀`. -/
theorem exists_resMap_piK {p : ℕ} [Fact p.Prime]
    (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (hpn : ‖((C.n : ℕ) : PadicAlgCl p)‖ = 1) (xA yA : K)
    (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ φ : OC C →+* Kμ π, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
      φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = AdjoinRoot.root (CPolynomial.toPoly π) ∧
      ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ π) a := by
  classical
  set σ : K →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀ with hσ
  have : Fact (Irreducible (CPolynomial.toPoly π)) := ⟨hπ⟩
  obtain ⟨μ, hμm, hμirr, φ1, hφ1s, hker1, hK1⟩ := exists_resFieldK C hf gw hgw π hπm v hv
  have : Fact (Irreducible (CPolynomial.toPoly μ)) := ⟨hμirr⟩
  have hπv : algebraMap K[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  -- `φ1` on `K[x]` is `aeval` at `φ1(x)` (its `K`-linearity, K0-H13's last conjunct)
  have hφ1a : ∀ a : K[X], φ1 (algebraMap K[X] (OC C) a) = aeval (φ1 (algebraMap K[X] (OC C) X)) a := by
    intro a
    have : φ1.comp (algebraMap K[X] (OC C)) = (aeval (φ1 (algebraMap K[X] (OC C) X))).toRingHom :=
      Polynomial.ringHom_ext (fun q => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply]
        exact hK1 q) (by simp)
    exact RingHom.congr_fun this a
  -- the embeddings of `K[z]/(μ)` over `σ`, by the roots of `μ` through `σ`
  let τ : ∀ θ : PadicAlgCl p, (CPolynomial.toPoly μ).eval₂ σ θ = 0 → Kμ μ →+* PadicAlgCl p := fun θ hθ =>
    AdjoinRoot.lift σ θ hθ
  let ξf : PadicAlgCl p → PadicAlgCl p := fun θ => if hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0 then
    τ θ hθ (φ1 (algebraMap K[X] (OC C) X)) else 0
  have hxi : ∀ θ (hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0) (a : K[X]),
      (τ θ hθ).comp φ1 (algebraMap K[X] (OC C) a) = a.eval₂ σ (ξf θ) := by
    intro θ hθ a
    rw [RingHom.comp_apply, hφ1a, aeval_def, Polynomial.hom_eval₂]
    congr 1
    · ext q; simp [τ]
    · simp [ξf, hθ]
  have hkerτ : ∀ θ (hθ : (CPolynomial.toPoly μ).eval₂ σ θ = 0),
      RingHom.ker ((τ θ hθ).comp φ1) = v.asIdeal := fun θ hθ => by
    rw [RingHom.ker_comp_of_injective _ (τ θ hθ).injective, hker1]
  have hmaps : Set.MapsTo ξf (rootsKσ σ (CPolynomial.toPoly μ)) (rootsKσ σ (CPolynomial.toPoly π)) := by
    intro θ hθ
    have hθ' := (mem_rootsKσ σ hμirr.ne_zero).1 hθ
    rw [Finset.mem_coe, mem_rootsKσ σ hπ.ne_zero, ← hxi θ hθ', ← RingHom.mem_ker, hkerτ θ hθ']
    exact hπv
  have hinj : Set.InjOn ξf (rootsKσ σ (CPolynomial.toPoly μ)) := by
    intro θ₁ h₁ θ₂ h₂ he
    have h₁' := (mem_rootsKσ σ hμirr.ne_zero).1 h₁
    have h₂' := (mem_rootsKσ σ hμirr.ne_zero).1 h₂
    obtain ⟨-, -, c₁, n₁, p₁, -⟩ := close_of_homK σ₀ C hf gw hgw hfi xA yA hx hy v hV _ (hkerτ θ₁ h₁')
      (ξf θ₁) (hxi θ₁ h₁')
    obtain ⟨-, -, c₂, -, p₂, -⟩ := close_of_homK σ₀ C hf gw hgw hfi xA yA hx hy v hV _ (hkerτ θ₂ h₂')
      (ξf θ₂) (hxi θ₂ h₂')
    have hη : (τ θ₁ h₁').comp φ1 (yOC C) = (τ θ₂ h₂').comp φ1 (yOC C) := by
      refine G5.eq_of_pow_eq_of_norm_sub_lt C.n hpn _ _ (by rw [p₁, p₂, he]) n₁ ?_
      have : (τ θ₁ h₁').comp φ1 (yOC C) - (τ θ₂ h₂').comp φ1 (yOC C) =
          ((τ θ₁ h₁').comp φ1 (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)) -
            ((τ θ₂ h₂').comp φ1 (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)) := by ring
      rw [this, sub_eq_add_neg]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt c₁ ?_)
      rw [norm_neg]; exact c₂
    have hψ : (τ θ₁ h₁').comp φ1 = (τ θ₂ h₂').comp φ1 :=
      ringHom_ext_OCK C f hf gw hgw (fun a => by rw [hxi θ₁ h₁', hxi θ₂ h₂', he]) hη
    have hτ : τ θ₁ h₁' = τ θ₂ h₂' := by
      refine RingHom.ext fun k => ?_
      obtain ⟨z, rfl⟩ := hφ1s k
      exact RingHom.congr_fun hψ z
    have := RingHom.congr_fun hτ (AdjoinRoot.root _)
    simpa [τ, AdjoinRoot.lift_root] using this
  have hcard := Finset.card_le_card_of_injOn ξf hmaps hinj
  rw [card_rootsKσ σ hμirr, card_rootsKσ σ hπ] at hcard
  -- `K[z]/(π) → K[z]/(μ)`, `z ↦ φ1(x)`, a `K`-algebra map, is onto
  have hπx : aeval (φ1 (algebraMap K[X] (OC C) X)) (CPolynomial.toPoly π) = 0 := by
    rw [← hφ1a, ← RingHom.mem_ker, hker1]; exact hπv
  let j : Kμ π →ₐ[K] Kμ μ := AdjoinRoot.liftAlgHom (CPolynomial.toPoly π) (Algebra.ofId K (Kμ μ))
    (φ1 (algebraMap K[X] (OC C) X)) (by rw [← hπx, aeval_def]; rfl)
  have hjinj : Function.Injective j := j.toRingHom.injective
  have hfr1 : Module.finrank K (Kμ π) = (CPolynomial.toPoly π).natDegree := by
    rw [(AdjoinRoot.powerBasis hπ.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfr2 : Module.finrank K (Kμ μ) = (CPolynomial.toPoly μ).natDegree := by
    rw [(AdjoinRoot.powerBasis hμirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have : FiniteDimensional K (Kμ π) := (AdjoinRoot.powerBasis hπ.ne_zero).finite
  have : FiniteDimensional K (Kμ μ) := (AdjoinRoot.powerBasis hμirr.ne_zero).finite
  have hle := LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap) hjinj
  have hsurj : Function.Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := j.toLinearMap) (by omega)).1 hjinj
  let e : Kμ π ≃ₐ[K] Kμ μ := AlgEquiv.ofBijective j ⟨hjinj, hsurj⟩
  refine ⟨e.symm.toRingEquiv.toRingHom.comp φ1, e.symm.surjective.comp hφ1s, ?_, ?_, fun a => ?_⟩
  · rw [RingHom.ker_comp_of_injective _ e.symm.injective, hker1]
  · show e.symm _ = _
    rw [AlgEquiv.symm_apply_eq]
    show _ = j (AdjoinRoot.root _)
    simp [j, AdjoinRoot.liftAlgHom_root]
  · show e.symm (φ1 _) = _
    rw [hK1, AlgEquiv.commutes]


section Disc

open Risch.AlgC (IrrCertSystem)

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

lemma eval_modByMonic_of_rootK {p : ℕ} [Fact p.Prime] {P Q : (PadicAlgCl p)[X]} {ξ : PadicAlgCl p}
    (hQ : Q.eval ξ = 0) : (P %ₘ Q).eval ξ = P.eval ξ := by
  conv_rhs => rw [← modByMonic_add_div P Q]
  rw [eval_add, eval_mul, hQ, zero_mul, add_zero]

-- `RingHom.ext` out of `OC C` and `K[z]/(π)` (as `exists_resMap_piK`)
set_option synthInstance.maxHeartbeats 200000 in
/-- **G-S4 (W4; ADR 0038 amendment G) over `K`**, at a good service prime `R` realized by `σ₀`, with the
certificate system's completeness on monic irreducibles as `hZ`. A place all of whose points reduce to
`Ā` has a checked unramified witness passing `inDiscK`, at any precision; rational at `(x_A, y_A)` when the
place carries that point. -/
theorem exists_placeW_disc_of_ofK (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}
    (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1) {B : OrderBasis K} {mc : MaxCert K}
    (hB : BasisFacts C B mc) (hspan : B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule)
    (hp5 : goodRed5K R C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (xA yA : K) (hA : yA ^ C.n = (CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true)
    (hy : pUnitK R yA = true) (v : HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPlσ (embσ σ₀) C f (.inl v) P → G5.redPt P = ptBarσ σ₀ xA yA)
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π}))
    (hZ : ∀ m : Poly K, (CPolynomial.toPoly m).Monic → Irreducible (CPolynomial.toPoly m) →
      ∃ c : W, S.check m c = true)
    (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w v.asIdeal ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ inDiscK R xA yA w = true ∧
      (OverPlσ (embσ σ₀) C f (.inl v) (some (embσ σ₀ xA, embσ σ₀ yA)) →
        w.μ.natDegree = 1 ∧ ratPtK w = (xA, yA)) := by
  classical
  have _ := hgcd
  set σ : K →+* PadicAlgCl R.p := embσ σ₀ with hσ
  have : Fact (Irreducible (CPolynomial.toPoly π)) := ⟨hπ⟩
  have hn : 2 ≤ C.n := two_le_n_of_superFK hf
  obtain ⟨hmod, hfP, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hpr : R.p.Prime := Fact.out
  have hpn0 : ¬ R.p ∣ C.n := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge R.p C.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; exact hpr.one_lt.ne' hmod
    · have : R.p = C.n := le_antisymm hle hge
      rw [this, Nat.mod_self] at hmod; exact absurd hmod (by omega)
  have hpn : ‖((C.n : ℕ) : PadicAlgCl R.p)‖ = 1 := by
    rw [show ((C.n : ℕ) : PadicAlgCl R.p) = algebraMap ℚ_[R.p] (PadicAlgCl R.p) (C.n : ℚ_[R.p]) by simp,
      G5.norm_algebraMap_Qp]
    have h1 := Padic.norm_int_le_one (p := R.p) (C.n : ℤ)
    have h2 : ¬ ‖((C.n : ℤ) : ℚ_[R.p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpn0
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.1 h2)
  have hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1 := fun i => by
    by_cases hi : i ≤ f.natDegree
    · simp only [polyIntK, List.all_eq_true, List.mem_range] at hfP
      exact (hR.isInt_iff _).1 (hfP i (by omega))
    · rw [CPolynomial.coeff_toPoly, coeff_eq_zero_of_natDegree_lt (by rw [← CPolynomial.natDegree_toPoly]; omega),
        map_zero, norm_zero]
      exact zero_le_one
  have hx' : ‖σ₀ xA‖ ≤ 1 := (hR.isInt_iff _).1 hx
  have hy' : ‖σ₀ yA‖ = 1 := by have := norm_eq_one_of_pUnitσ R hR yA hy; rwa [norm_embσ] at this
  have hxA1 : ‖σ xA‖ ≤ 1 := by rw [hσ, norm_embσ]; exact hx'
  have hyA1 : ‖σ yA‖ = 1 := by rw [hσ, norm_embσ]; exact hy'
  have hV' : ∀ P, OverPlσ ((algebraMap ℚ_[R.p] (PadicAlgCl R.p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[R.p] (PadicAlgCl R.p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[R.p] (PadicAlgCl R.p) (σ₀ yA))) := hV
  -- the residue map onto `K[z]/(π)`, `x ↦ z`, `K`-linear (K0-H15, amended)
  obtain ⟨φ, hφs, hker, hφx, hφK⟩ :=
    exists_resMap_piK σ₀ C hf gw hgw hfi hpn xA yA hx' hy' v hV' π hπm hπ hv
  have hπv : algebraMap K[X] (OC C) (CPolynomial.toPoly π) ∈ v.asIdeal := by
    have h := (Ideal.liesOver_iff _ _).1 hv
    have : CPolynomial.toPoly π ∈ Ideal.under K[X] v.asIdeal := by
      rw [← h]; exact Ideal.subset_span rfl
    exact this
  -- the embeddings over `σ` at the roots of `π`
  set Rt := rootsKσ σ (CPolynomial.toPoly π) with hRt
  let τ : ∀ ξ : PadicAlgCl R.p, (CPolynomial.toPoly π).eval₂ σ ξ = 0 → Kμ π →+* PadicAlgCl R.p :=
    fun ξ hξ => AdjoinRoot.lift σ ξ hξ
  have hτx : ∀ ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0) (a : K[X]),
      (τ ξ hξ).comp φ (algebraMap K[X] (OC C) a) = a.eval₂ σ ξ := by
    intro ξ hξ a
    have : ((τ ξ hξ).comp φ).comp (algebraMap K[X] (OC C)) = Polynomial.eval₂RingHom σ ξ :=
      Polynomial.ringHom_ext (fun q => by simp [τ, hφK]) (by simp [τ, hφx])
    exact RingHom.congr_fun this a
  have hτker : ∀ ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0),
      RingHom.ker ((τ ξ hξ).comp φ) = v.asIdeal := fun ξ hξ => by
    rw [RingHom.ker_comp_of_injective _ (τ ξ hξ).injective, hker]
  have hτev : ∀ ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0) (a : Poly K),
      τ ξ hξ (Risch.GC.K.ev π a) = (CPolynomial.toPoly a).eval₂ σ ξ := fun ξ hξ a => by
    rw [Risch.GC.K.ev_apply, AdjoinRoot.lift_mk]
  have hclose := fun ξ (hξ : (CPolynomial.toPoly π).eval₂ σ ξ = 0) =>
    close_of_homK σ₀ C hf gw hgw hfi xA yA hx' hy' v hV' _ (hτker ξ hξ) ξ (hτx ξ hξ)
  have hRne : Rt.Nonempty := by
    rw [← Finset.card_pos, hRt, card_rootsKσ σ hπ]; exact hπ.natDegree_pos
  have hy0 : φ (yOC C) ≠ 0 := by
    obtain ⟨ξ0, hξ0⟩ := hRne
    have hξ0' := (mem_rootsKσ σ hπ.ne_zero).1 hξ0
    obtain ⟨-, -, -, h1, -⟩ := hclose ξ0 hξ0'
    intro h0
    rw [RingHom.comp_apply, h0, map_zero, norm_zero] at h1
    exact zero_ne_one h1
  -- the witness (K0-H6)
  obtain ⟨cπ, hcπ⟩ := hZ π hπm hπ
  have hlc : π.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hπm
  set g0 : Poly K := Risch.GC.K.liftK π (φ (yOC C)) with hg0
  have hg0e : Risch.GC.K.ev π g0 = φ (yOC C) := Risch.GC.K.ev_liftK π _
  have hπφ : φ (algebraMap K[X] (OC C) (CPolynomial.toPoly π)) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact hπv
  have hpX : φ (algebraMap K[X] (OC C) X) = Risch.GC.K.ev π pXK := by
    rw [hφx, Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
  obtain ⟨w, hw, hP, he, hN, hwμ, hwα, hwy⟩ := exists_checked_of_resMapK hf gw hgw hB hspan π cπ hcπ hlc
    π cπ hcπ hlc φ hφs hφK hπφ pXK g0 hpX hg0e.symm (by rw [hg0e]; exact hy0) N₀
  -- the reading over `𝕂`: `π = ∏ (X − ξ)`, every `ξ` near `x_A`
  set Pm : (PadicAlgCl R.p)[X] := (CPolynomial.toPoly π).map σ with hPm
  have hPmm : Pm.Monic := hπm.map _
  set d := (CPolynomial.toPoly π).natDegree with hd
  have hRcard : Rt.card = d := card_rootsKσ σ hπ
  have hRprop : ∀ ξ ∈ Rt, ‖ξ‖ ≤ 1 ∧ ‖ξ - σ xA‖ < 1 := fun ξ h => by
    obtain ⟨a, b, -⟩ := hclose ξ ((mem_rootsKσ σ hπ.ne_zero).1 h)
    exact ⟨a, b⟩
  have hPmprod : Pm = ∏ ξ ∈ Rt, (X - Polynomial.C ξ) := by
    have hsep := (hπ.separable).map (f := σ)
    have hroots : Pm.roots.card = Pm.natDegree := (IsAlgClosed.splits Pm).natDegree_eq_card_roots.symm
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmm hroots]
    rw [Finset.prod_eq_multiset_prod, hRt, rootsKσ, Multiset.toFinset_val,
      Multiset.dedup_eq_self.2 (nodup_roots hsep)]
  have hPmint : Pm ∈ G5.intSR (p := R.p) :=
    hPmprod ▸ G5.prod_X_sub_C_mem_intSR Rt fun ξ h => (hRprop ξ h).1
  set U : (PadicAlgCl R.p)[X] := X - Polynomial.C (σ xA) with hU
  have hUm : U ∈ G5.intSR (p := R.p) := Subring.sub_mem _ G5.X_mem_intSR (G5.C_mem_intSR hxA1)
  have hS0 : G5.SmallP (U ^ d - Pm) := by
    rw [← hRcard, hPmprod]
    exact G5.small_pow_sub_prod _ hxA1 Rt fun ξ h => (hRprop ξ h).2
  -- `x − x_A`
  have hnilx : nilPK R π (pXK - pCK xA) = true := by
    have hmapx : (CPolynomial.toPoly (pXK - pCK xA)).map σ = U := by
      rw [CPolynomial.toPoly_sub, pXK, CPolynomial.X_toPoly, pCK, CPolynomial.C_toPoly,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    obtain ⟨h1, h2⟩ := G5.nil_of_congr d hPmint hPmm hUm hS0 (Subring.one_mem _) G5.smallP_zero
      (c := U) (by rw [mul_one, add_zero, sub_self]; exact dvd_zero _)
    refine nilP_of_mapσ R hR π _ hπm hPmint ?_ ?_
    · rw [hmapx]; exact h1
    · rw [hmapx]; exact h2
  -- `y − y_A`: the truncated branch approximates `ȳ` at every root
  have hnily : nilPK R π (g0 - pCK yA) = true := by
    obtain ⟨ξm, hξm, hmax⟩ := Finset.exists_max_image Rt (fun ξ => ‖ξ - σ xA‖) hRne
    set ρ := ‖ξm - σ xA‖ with hρdef
    have hρ : ρ < 1 := (hRprop ξm hξm).2
    have hL := G5.lagC_nonneg (p := R.p) Rt
    obtain ⟨Kc, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (G5.lagC Rt + 1) by positivity) hρ
    have hKl : ρ ^ Kc * G5.lagC Rt < 1 := by
      have hρK : 0 ≤ ρ ^ Kc := pow_nonneg (norm_nonneg _) _
      calc ρ ^ Kc * G5.lagC Rt ≤ ρ ^ Kc * (G5.lagC Rt + 1) := by nlinarith
        _ < 1 / (G5.lagC Rt + 1) * (G5.lagC Rt + 1) := mul_lt_mul_of_pos_right hK (by linarith)
        _ = 1 := by field_simp
    obtain ⟨G, H, Q, hGm, hHm, hQm, hGQ, hGH⟩ :=
      exists_branch_approxσ σ₀ f hfi C.n (by omega) hpn0 xA yA hx' hy' hA Kc
    set sP := (G.map σ).comp U with hs
    set h := (Q.map σ).comp U with hh
    have hhm : h ∈ G5.intSR (p := R.p) := G5.comp_mem_intSR hQm hUm
    have hsU : sP = Polynomial.C (σ yA) + U * h := by
      rw [hs, hh, hGQ, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
        add_comp, C_comp, mul_comp, X_comp]
    set gh := (CPolynomial.toPoly g0).map σ with hgh
    set r := (gh - sP) %ₘ Pm with hr
    have hmapy : (CPolynomial.toPoly (g0 - pCK yA)).map σ = gh - Polynomial.C (σ yA) := by
      rw [CPolynomial.toPoly_sub, pCK, CPolynomial.C_toPoly, Polynomial.map_sub, Polynomial.map_C]
    have hc : Pm ∣ (gh - Polynomial.C (σ yA)) - (U * h + r) := by
      have := modByMonic_add_div (gh - sP) Pm
      have e : (gh - Polynomial.C (σ yA)) - (U * h + r) = Pm * ((gh - sP) /ₘ Pm) := by
        rw [hr]; linear_combination -this + hsU
      rw [e]; exact dvd_mul_right _ _
    have hrs : G5.SmallP r := by
      intro k
      have hdeg : r.degree < Rt.card := by
        rw [hRcard, hr]
        have := degree_modByMonic_lt (gh - sP) hPmm
        rwa [degree_eq_natDegree hPmm.ne_zero, hPm, natDegree_map] at this
      refine lt_of_le_of_lt (G5.norm_coeff_le_of_eval Rt (fun ξ h => (hRprop ξ h).1) hdeg
        (ε := ρ ^ Kc) ?_ k) hKl
      intro ξ hξ
      have hξ' := (mem_rootsKσ σ hπ.ne_zero).1 hξ
      obtain ⟨hξ1, hξx, hηy, hη1, hηpow, -⟩ := hclose ξ hξ'
      set η := (τ ξ hξ').comp φ (yOC C) with hη
      set t := ξ - σ xA with ht
      have hPmξ : Pm.eval ξ = 0 := by rw [hPm, eval_map]; exact hξ'
      have hgη : gh.eval ξ = η := by
        rw [hη, RingHom.comp_apply, ← hg0e, hτev ξ hξ', hgh, eval_map]
      have hsξ : sP.eval ξ = (G.map σ).eval t := by
        rw [hs, eval_comp, hU, eval_sub, eval_X, eval_C]
      have ht1 : ‖t‖ < 1 := hξx
      have htρ : ‖t‖ ≤ ρ := hmax ξ hξ
      have hGt : (G.map σ).eval t - σ yA = t * (Q.map σ).eval t := by
        rw [hGQ, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, eval_add,
          eval_C, eval_mul, eval_X]; ring
      have hQt : ‖(Q.map σ).eval t‖ ≤ 1 := Risch.JacK.norm_eval_le_one hQm ht1.le
      have hHt : ‖(H.map σ).eval t‖ ≤ 1 := Risch.JacK.norm_eval_le_one hHm ht1.le
      have hGy : ‖(G.map σ).eval t - σ yA‖ < 1 := by
        rw [hGt, norm_mul]
        calc ‖t‖ * ‖(Q.map σ).eval t‖ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hQt (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact ht1
      have hclose2 : ‖η - (G.map σ).eval t‖ < 1 := by
        have : η - (G.map σ).eval t = (η - σ yA) + -((G.map σ).eval t - σ yA) := by ring
        rw [this]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hηy ?_)
        rw [norm_neg]; exact hGy
      have hkey := G5.norm_sub_le_pow_sub C.n hpn η _ hη1 hclose2
      have hGn : ((G.map σ).eval t) ^ C.n =
          (CPolynomial.toPoly f).eval₂ σ ξ + t ^ Kc * (H.map σ).eval t := by
        have := congrArg (fun P : K[X] => (P.map σ).eval t) hGH
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_comp,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_pow, eval_mul,
          eval_comp, eval_add, eval_X, eval_C] at this
        rw [ht, sub_add_cancel] at this
        rw [← eval_map]
        linear_combination this
      rw [eval_modByMonic_of_rootK hPmξ, eval_sub, hgη, hsξ]
      refine hkey.trans ?_
      rw [hηpow, show (algebraMap ℚ_[R.p] (PadicAlgCl R.p)).comp σ₀ = σ from rfl, hGn, sub_add_cancel_left,
        norm_neg, norm_mul, norm_pow]
      calc ‖t‖ ^ Kc * ‖(H.map σ).eval t‖ ≤ ‖t‖ ^ Kc * 1 :=
            mul_le_mul_of_nonneg_left hHt (pow_nonneg (norm_nonneg _) _)
        _ ≤ ρ ^ Kc := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) htρ Kc
    obtain ⟨h1, h2⟩ := G5.nil_of_congr d hPmint hPmm hUm hS0 hhm hrs hc
    refine nilP_of_mapσ R hR π _ hπm hPmint ?_ ?_
    · rw [hmapy]; exact h1
    · rw [hmapy]; exact h2
  refine ⟨w, hw, hker ▸ hP, he, hN, ?_, ?_⟩
  · have hny : nred π (lget w.ys 0 - pCK yA) = nred π (g0 - pCK yA) :=
      nred_eq_of_evK hπm (by rw [map_sub, map_sub, hwy])
    simp only [inDiscK, Bool.and_eq_true, beq_iff_eq]
    rw [hwμ, hwα, nilP_congrK R π hny]
    exact ⟨⟨he, hnilx⟩, hnily⟩
  · -- `A`'s place: `π = x − x_A`, and its only point is `(x_A, y_A)`
    intro hA'
    have hv₀ := overPl_inl_eqσ C hf gw hgw σ v (σ xA) (σ yA) hA'
    have hxv : algebraMap K[X] (OC C) (X - Polynomial.C xA) ∈ v.asIdeal := by
      rw [hv₀, mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by omega)]
      simp [toKKσ]
    have hdvd : CPolynomial.toPoly π ∣ X - Polynomial.C xA := by
      have h := (Ideal.liesOver_iff _ _).1 hv
      have : X - Polynomial.C xA ∈ Ideal.under K[X] v.asIdeal := hxv
      rw [← h, Ideal.mem_span_singleton] at this
      exact this
    have hπeq : CPolynomial.toPoly π = X - Polynomial.C xA :=
      (eq_of_monic_of_dvd_of_natDegree_le hπm (monic_X_sub_C xA) hdvd (by
        rw [natDegree_X_sub_C]; exact hπ.natDegree_pos)).symm
    have hξA : (CPolynomial.toPoly π).eval₂ σ (σ xA) = 0 := by
      rw [hπeq]; simp
    obtain ⟨-, -, -, -, -, hover⟩ := hclose (σ xA) hξA
    have hη := overPl_rat_eqσ C hf gw hgw σ v xA yA hA' _ hover
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hη
    rw [RingHom.comp_apply, ← hg0e, ← hwy, hτev _ hξA, Polynomial.eval₂_at_apply] at hη
    have hy'' := σ.injective hη
    have hr : -(w.μ.coeff 0) / w.μ.coeff 1 = xA := by
      rw [hwμ, CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, hπeq]; simp
    refine ⟨by rw [hwμ, CPolynomial.natDegree_toPoly, hπeq, natDegree_X_sub_C], ?_⟩
    simp only [ratPtK]
    rw [hr, CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, hwα, pXK, CPolynomial.X_toPoly, eval_X,
      hy'']

end Disc

end Risch.G5.K
