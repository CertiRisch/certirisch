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


end Risch.G5.K
