import Risch.AlgC.M4.P6.PrinOfP
import Risch.AlgC.M4.P6.AtInf
import Risch.G5.K.IntBasis

/-!
# ADR 0062 P6-S6 (completeness): the degree bound at infinity over `K`

**`weight_le_of_val`**: on P, if `z = Σ uₖ(x)·yᵏ` has a pole of order at most `M` at every place at infinity, then
`deg uₖ + k ≤ M` for every nonzero coordinate. With `d` the top weight and `c(Y) = Σ [x^{d−k}]uₖ·Yᵏ` the top form,
`z* = t^d·φ(z)` (`phiInf_vecL_uStar`) lies in every place of `C.atInf` over `t = 0` when `d > M`, and so does
`c(w) = z* − t·(…)`. Then `c(w)` is in the radical of `(t)` (`OC` of `C.atInf` is Dedekind), so `c^N(w) ∈ t·OC`, and
reading the power-basis coordinates at `t = 0`, `topF ∣ c^N`; `topF` is separable, so `topF ∣ c`, while
`deg c < n` (`top_zero_of_mem`). No algebraic closure and no points are needed.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Rad

variable (D : Curve K) [Fact (Irreducible D.toPolyK)]

/-- **A top form in every place over `t = 0` vanishes.** On a curve `D` (monic of degree `n` in `w`) whose power basis
spans the integral closure, and whose fibre at `t = 0` is separable: if `c(w) ∈ P` for every height-one `P ∋ t`, with
`c ∈ K[Y]` of degree `< n`, then `c = 0`. -/
theorem top_zero_of_mem {mc : MaxCert K} (hmax : BasisFacts D (powBK D.n) mc)
    (hspan : OrderBasis.span D (powBK D.n) = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF D)))
    (hv : D.low.length = D.n) (hn : 1 ≤ D.n) (hsep : (D.toPoly.map (evalRingHom 0)).Separable)
    (c : K[X]) (hc : c.natDegree < D.n)
    (hmem : ∀ w : HeightOneSpectrum (OC D), algebraMap (Polynomial K) (OC D) X ∈ w.asIdeal →
      aeval (yOC D) (c.map Polynomial.C) ∈ w.asIdeal) : c = 0 := by
  classical
  set P : K[X][X] := c.map Polynomial.C with hP
  set t : OC D := algebraMap (Polynomial K) (OC D) X with ht
  set z : OC D := aeval (yOC D) P with hz
  have hdegD : D.toPoly.natDegree = D.n := natDegree_curve D hv
  have hmon := toPoly_monic D
  -- `t ≠ 0`
  have ht0 : t ≠ 0 := by
    intro h0
    have h1 : (algebraMap (Polynomial K) (FF D)) X = 0 := by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (OC D) (FF D), ← ht, h0, map_zero]
    exact X_ne_zero ((algebraMap_injective D).eq_iff.1 (h1.trans (map_zero _).symm))
  -- `z` is in the radical of `(t)`
  have hrad : z ∈ (Ideal.span {t}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJ, hprime⟩
    have hne : J ≠ ⊥ := fun h => ht0 (by
      have : t ∈ J := hJ (Ideal.subset_span rfl)
      rwa [h, Ideal.mem_bot] at this)
    exact hmem ⟨J, hprime, hne⟩ (hJ (Ideal.subset_span rfl))
  obtain ⟨N, hN⟩ := hrad
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hN
  -- in `FF D`: `aeval y (P^N) = r·x`
  have hFF : aeval (yF D) (P ^ N) = (r : FF D) * algebraMap (Polynomial K) (FF D) X := by
    have h1 := congrArg (Subtype.val : OC D → FF D) hr
    rw [hz, ← map_pow] at h1
    have h2 : ((aeval (yOC D) (P ^ N) : OC D) : FF D) = aeval (yF D) (P ^ N) :=
      (Polynomial.aeval_algHom_apply (integralClosure (Polynomial K) (FF D)).val (yOC D) (P ^ N)).symm
    rw [← h2, ← h1, Subalgebra.coe_mul, ht]
    rfl
  -- reduce mod `D.toPoly`
  set R := P ^ N %ₘ D.toPoly with hR
  have hRdeg : R.natDegree < D.n := by
    have := natDegree_modByMonic_lt (P ^ N) hmon (fun h => by
      have := congrArg Polynomial.natDegree h; rw [hdegD, natDegree_one] at this; omega)
    rwa [hdegD] at this
  have hRv : aeval (yF D) R = aeval (yF D) (P ^ N) :=
    aeval_modByMonic_eq_self_of_root (Risch.G5.K.aeval_yF_toPolyK D)
  -- coordinates: `R`'s and `r·x`'s
  obtain ⟨ur, -, hur⟩ := exists_coords_of hmax hspan (r : FF D) r.2
  set uR : List (Poly K) := (List.range D.n).map fun k => CPolynomial.ringEquiv.symm (R.coeff k) with huR
  set ur' : List (Poly K) := (List.range D.n).map fun k => lget ur k * pXK with hur'
  have hlR : ∀ k < D.n, tp (lget uR k) = R.coeff k := by
    intro k hk
    rw [huR, Risch.GC.K.lget_map_range _ hk]
    exact RingEquiv.apply_symm_apply CPolynomial.ringEquiv _
  have hlr : ∀ k < D.n, tp (lget ur' k) = tp (lget ur k) * X := by
    intro k hk
    rw [hur', Risch.GC.K.lget_map_range _ hk, CPolynomial.toPoly_mul, pXK, CPolynomial.X_toPoly]
  have hvR : vecL (powBK D.n) D uR = aeval (yF D) R := by
    rw [Risch.GC.K.vecL_powB, aeval_eq_sum_range' hRdeg]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hlR k (Finset.mem_range.1 hk), Algebra.smul_def]
  have hvr : vecL (powBK D.n) D ur' = (r : FF D) * algebraMap (Polynomial K) (FF D) X := by
    rw [← hur, Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hlr k (Finset.mem_range.1 hk), map_mul]; ring
  have heq := lget_eq_of_vecL_eq hmax (hvR.trans (hRv.trans (hFF.trans hvr.symm)))
  have hR0 : R.map (evalRingHom 0) = 0 := by
    ext k
    rw [coeff_map, coeff_zero]
    rcases Nat.lt_or_ge k D.n with hk | hk
    · rw [← hlR k hk, heq k hk, hlr k hk]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  -- `topF ∣ c^N`
  set top := D.toPoly.map (evalRingHom 0) with htop
  have htopm : top.Monic := hmon.map _
  have htopdeg : top.natDegree = D.n := by rw [htop, hmon.natDegree_map, hdegD]
  have hPN : (P ^ N).map (evalRingHom 0) = c ^ N := by
    rw [Polynomial.map_pow, hP, Polynomial.map_map]
    congr 1
    conv_rhs => rw [← Polynomial.map_id (p := c)]
    congr 1
    ext a; simp
  have hdvd : top ∣ c ^ N := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd htopm, ← hPN, ← map_modByMonic _ hmon]
    exact hR0
  by_contra hc0
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [pow_zero] at hdvd
    have := natDegree_le_of_dvd hdvd one_ne_zero
    rw [natDegree_one, htopdeg] at this; omega
  · have h2 := (hsep.squarefree.dvd_pow_iff_dvd hN0.ne').1 hdvd
    have := natDegree_le_of_dvd h2 hc0
    omega

end Rad

section Weight

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιI" => algebraMap (Polynomial K) (FF C.atInf)

lemma recip_zero' (k : ℕ) : recip (0 : Poly K) k = 0 := by
  apply CPolynomial.toPoly_injective
  rw [Risch.GC.K.toPoly_recip, CPolynomial.toPoly_zero]
  simp

/-- **`t^d·φ(z) = z*`**: the reflected coordinates (`infExp = 1`, every nonzero `uₖ` of weight `deg uₖ + k ≤ d`). -/
lemma phiInf_vecL_uStar (hE : C.infExp = 1) (u : List (Poly K)) (d : ℕ)
    (hd : ∀ k < C.n, lget u k ≠ 0 → (lget u k).natDegree + k ≤ d) :
    phiInf C (vecL (powBK C.n) C u) * (xF C.atInf) ^ d = vecL (powBK C.atInf.n) C.atInf (uStarP C.n d u) := by
  have ht := xF_ne_zero C.atInf
  rw [Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [uStarP, Risch.GC.K.lget_map_range _ (show k < C.n from hk)]
  by_cases h0 : lget u k = 0
  · rw [h0, recip_zero', CPolynomial.toPoly_zero, map_zero, zero_mul, map_zero, map_zero, zero_mul, zero_mul]
  · have hdk := hd k hk h0
    rw [Risch.GC.K.phiInf_recip C _ _ (by rw [← CPolynomial.natDegree_toPoly]; omega), map_mul, map_pow,
      Risch.GC.K.phiInf_yF, hE,
      pow_one]
    have hsplit : (xF C.atInf) ^ d = (xF C.atInf) ^ (d - k) * (xF C.atInf) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    field_simp
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

/-- In `ℤₘ₀`, `x < 1 → x ≤ exp (−1)`. -/
lemma le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

/-- **The degree bound at infinity** (P, over `K`). If `z = Σ uₖ(x)·yᵏ` has `v_w(z) ≤ exp M` (a pole of order at
most `M`) at every place at infinity, every nonzero coordinate has `deg uₖ + k ≤ M`. -/
theorem weight_le_of_val (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (u : List (Poly K)) (M : ℤ)
    (h : ∀ w : InfPlace C, Place.val C (.inr w) (vecL (powBK C.n) C u) ≤ WithZero.exp M) :
    ∀ k < C.n, lget u k ≠ 0 → (((lget u k).natDegree + k : ℕ) : ℤ) ≤ M := by
  classical
  have hE : C.infExp = 1 := Risch.AlgC.M4.infExp_eq_one C hC hsq
  have hn : 1 ≤ C.n := by have := hC.1; omega
  intro k0 hk0 hu0
  by_contra hcon
  push_neg at hcon
  -- the top weight `d`
  set f : ℕ → ℕ := fun k => if lget u k = 0 then 0 else (lget u k).natDegree + k with hf
  set d := (Finset.range C.n).sup f with hd
  have hfd : ∀ k < C.n, f k ≤ d := fun k hk => Finset.le_sup (f := f) (Finset.mem_range.2 hk)
  have hdk : ∀ k < C.n, lget u k ≠ 0 → (lget u k).natDegree + k ≤ d := fun k hk h0 => by
    have := hfd k hk; simp only [hf, if_neg h0] at this; exact this
  obtain ⟨k1, hk1, hk1d⟩ : ∃ k1 < C.n, lget u k1 ≠ 0 ∧ (lget u k1).natDegree + k1 = d := by
    obtain ⟨k1, hk1m, hk1e⟩ := Finset.exists_mem_eq_sup (Finset.range C.n) ⟨0, Finset.mem_range.2 (by omega)⟩ f
    by_cases h1 : lget u k1 = 0
    · refine ⟨k0, hk0, hu0, le_antisymm (hdk k0 hk0 hu0) ?_⟩
      rw [← hd] at hk1e
      rw [hk1e]; simp [hf, h1]
    · refine ⟨k1, Finset.mem_range.1 hk1m, h1, ?_⟩
      rw [← hd] at hk1e; rw [hk1e]; simp [hf, h1]
  have hdM : M < d := by
    have := hdk k0 hk0 hu0; omega
  -- the top form `c`
  set c : K[X] := ∑ k ∈ Finset.range C.n, Polynomial.monomial k ((lget u k).coeff (d - k)) with hc
  have hcoef : ∀ k, c.coeff k = if k < C.n then (lget u k).coeff (d - k) else 0 := by
    intro k
    rw [hc, finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single k (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd (Finset.mem_range.2 hk) h), coeff_monomial, if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => by
        rw [coeff_monomial, if_neg]; rintro rfl; exact hk (Finset.mem_range.1 hb)
  have hc0 : c ≠ 0 := by
    intro h0
    have := hcoef k1
    rw [h0, coeff_zero, if_pos hk1, ← hk1d.2, Nat.add_sub_cancel, CPolynomial.coeff_toPoly,
      CPolynomial.natDegree_toPoly] at this
    exact hk1d.1 (CPolynomial.toPoly_injective (by
      rw [CPolynomial.toPoly_zero]
      exact Polynomial.leadingCoeff_eq_zero.1 (by rw [Polynomial.leadingCoeff]; exact this.symm)))
  have hcdeg : c.natDegree < C.n := by
    rw [Polynomial.natDegree_lt_iff_degree_lt (by exact hc0)]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [hcoef, if_neg (by omega)]
  -- `z*` and `c(w)` in every place at infinity
  have hv' := Risch.AlgC.M4.atInf_low_length C
  have hnI : 2 ≤ C.atInf.n := by show 2 ≤ C.n; have := hC.1; omega
  have hmaxI := basisFacts_powP C.atInf hv' hnI
  have hspanI := span_powP C.atInf hv' hnI (smoothProjP_atInf C hC hsq hsm)
  have hsepI : (C.atInf.toPoly.map (evalRingHom 0)).Separable := by
    rw [atInf_toPoly C hC hE, Risch.AlgC.M4.Fst_zero]; exact hsq
  refine hc0 (top_zero_of_mem C.atInf hmaxI hspanI hv' (by omega) hsepI c (by show c.natDegree < C.n; exact hcdeg)
    fun w hw => ?_)
  -- `z*` is in `w`
  set zs := vecL (powBK C.atInf.n) C.atInf (uStarP C.n d u) with hzs
  have hzsI : zs ∈ integralClosure (Polynomial K) (FF C.atInf) := by
    rw [hzs, Risch.GC.K.vecL_powB]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Risch.GC.K.isIntegral_yF C.atInf) _)
  have hvt : w.valuation (FF C.atInf) (xF C.atInf) ≤ WithZero.exp (-1) := by
    apply le_exp_neg_one_of_lt_one
    have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF C.atInf) w
      (algebraMap (Polynomial K) (OC C.atInf) X)).2 hw
    convert this using 2
    rw [← Risch.GC.K.ιI_X C]; rfl
  have hzv : w.valuation (FF C.atInf) zs < 1 := by
    rw [hzs, ← phiInf_vecL_uStar C hE u d hdk, map_mul, map_pow]
    have h1 := h ⟨w, hw⟩
    have h2 : w.valuation (FF C.atInf) (xF C.atInf) ^ d ≤ WithZero.exp (-1) ^ d := pow_le_pow_left₀ zero_le' hvt d
    calc w.valuation (FF C.atInf) (phiInf C (vecL (powBK C.n) C u)) * w.valuation (FF C.atInf) (xF C.atInf) ^ d
        ≤ WithZero.exp M * WithZero.exp (-1) ^ d := mul_le_mul' h1 h2
      _ = WithZero.exp (M - d) := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; simp; ring
      _ < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hzm : (⟨zs, hzsI⟩ : OC C.atInf) ∈ w.asIdeal :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem w ⟨zs, hzsI⟩).1 hzv
  -- `z* − c(w) = t·r₀`
  set q : ℕ → Poly K := fun k => CPolynomial.ringEquiv.symm ((tp (recip (lget u k) (d - k))) /ₘ X) with hq
  set r0 : FF C.atInf := ∑ k ∈ Finset.range C.n, ιI (tp (q k)) * yF C.atInf ^ k with hr0
  have hr0I : r0 ∈ integralClosure (Polynomial K) (FF C.atInf) :=
    Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Risch.GC.K.isIntegral_yF C.atInf) _)
  have hcW : ((aeval (yOC C.atInf) (c.map Polynomial.C) : OC C.atInf) : FF C.atInf) =
      zs - xF C.atInf * r0 := by
    rw [show ((aeval (yOC C.atInf) (c.map Polynomial.C) : OC C.atInf) : FF C.atInf) =
      aeval (yF C.atInf) (c.map Polynomial.C) from
      (Polynomial.aeval_algHom_apply (integralClosure (Polynomial K) (FF C.atInf)).val _ _).symm]
    rw [aeval_eq_sum_range' (n := C.n) (by rw [natDegree_map_eq_of_injective (C_injective) ]; exact hcdeg),
      hzs, Risch.GC.K.vecL_powB, hr0, Finset.mul_sum, show C.atInf.n = C.n from rfl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [coeff_map, Algebra.smul_def, uStarP, Risch.GC.K.lget_map_range _ (show k < C.n from hk)]
    simp only [hq]
    rw [show tp (CPolynomial.ringEquiv.symm (tp (recip (lget u k) (d - k)) /ₘ X)) =
      tp (recip (lget u k) (d - k)) /ₘ X from RingEquiv.apply_symm_apply CPolynomial.ringEquiv _]
    rw [← Risch.GC.K.ιI_X C, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    congr 2
    -- `recip(uₖ) = C(c_k) + X·(recip(uₖ) /ₘ X)`
    rw [hcoef, if_pos hk]
    have h0 : (tp (recip (lget u k) (d - k))).eval 0 = (lget u k).coeff (d - k) := by
      rw [Risch.GC.K.toPoly_recip, eval_finset_sum]
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      simp only [eval_mul, eval_C, eval_pow, eval_X, pow_zero, mul_one, Nat.sub_zero]
      exact (CPolynomial.coeff_toPoly _ _).symm
    have key : tp (recip (lget u k) (d - k)) = Polynomial.C ((tp (recip (lget u k) (d - k))).eval 0) +
        X * (tp (recip (lget u k) (d - k)) /ₘ X) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div (tp (recip (lget u k) (d - k))) X]
      rw [Polynomial.modByMonic_X]
    rw [← h0]
    linear_combination -key
  have : (aeval (yOC C.atInf) (c.map Polynomial.C) : OC C.atInf) =
      ⟨zs, hzsI⟩ - algebraMap (Polynomial K) (OC C.atInf) X * ⟨r0, hr0I⟩ := by
    apply Subtype.ext
    rw [hcW, Subalgebra.coe_sub, Subalgebra.coe_mul, ← Risch.GC.K.ιI_X C]
    rfl
  rw [this]
  exact w.asIdeal.sub_mem hzm (w.asIdeal.mul_mem_right _ hw)

end Weight

end Risch.AlgC.M4.P6
