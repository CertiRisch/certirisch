import Risch.GC.R2Inv
import Risch.GC.R2Solve

/-!
# C1 (ADR 0065 §11.4): the interface between the producer's tables and the order facts

`c0Of C B` is the partial certificate holding the producer's `tables` (coordinates of `1` and the structure
constants). The bridge lemma `bridge : R2Inv C B p → KR.BasisFacts C B (c0Of C B)` says these are the true
coordinates; the enlarge lemma (P5) and the stop-case soundness (P6) consume it.
-/

namespace Risch.GC.R2

open CompPoly Risch.GC.K Risch.GC.KR

variable {K : Type} [Field K] [DecidableEq K]

/-- The producer's tables as a (partial) certificate. -/
def c0Of (C : Curve K) (B : OrderBasis K) : MaxCert K :=
  { (default : MaxCert K) with one := (tables C B).1, m := (tables C B).2 }

section Bridge

variable {C : Curve K} [Nontrivial (FF C)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "ιR" => algebraMap (RatFunc K) (FF C)

lemma ιA_toPoly (a : Poly K) : ιA (CPolynomial.toPoly a) = ιR (κ a) := by
  rw [κ_apply, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]

lemma invA_toPoly (a : Poly K) : invA C (CPolynomial.toPoly a) = ιR (κ a)⁻¹ := by
  rw [invA, κ_apply]

/-- `yval` in the powers of `y` over `RatFunc K`. -/
lemma yval_smul (u : List (Poly K)) (hu : u.length ≤ C.n) :
    yval C u = ∑ r ∈ Finset.range C.n, κ (lget u r) • yF C ^ r := by
  rw [KR.yval_eq_sum C u C.n hu]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ιA_toPoly, Algebra.smul_def]

/-- **The coefficient identity.** An identity in `FF C` between `yval v / dv` and a `K[x]`-combination of
the `bE` gives `tables_*_spec`'s κ-sum hypothesis (by the independence of `1, y, …, y^(n−1)`). -/
lemma kappa_of_eq (hv : C.low.length = C.n) (hlen : ∀ k < C.n, (B.num.getD k []).length ≤ C.n)
    (v : List (Poly K)) (hvl : v.length ≤ C.n) (dv : Poly K) (c : List (Poly K))
    (h : yval C v * invA C (CPolynomial.toPoly dv) =
      ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c k)) * KR.bE C B k) :
    ∀ r < C.n, ∑ k ∈ Finset.range C.n, κ (mget (numMat B C.n) r k) * (κ (lget c k) / κ (lget B.den k)) =
      κ (lget v r) / κ dv := by
  -- both sides as Σ_r g_r • y^r
  have hL : yval C v * invA C (CPolynomial.toPoly dv) =
      ∑ r ∈ Finset.range C.n, (κ (lget v r) / κ dv) • yF C ^ r := by
    rw [yval_smul v hvl, invA_toPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, div_eq_mul_inv, map_mul]; ring
  have hR : ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c k)) * KR.bE C B k =
      ∑ r ∈ Finset.range C.n, (∑ k ∈ Finset.range C.n,
        κ (mget (numMat B C.n) r k) * (κ (lget c k) / κ (lget B.den k))) • yF C ^ r := by
    simp only [KR.bE]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [yval_smul _ (hlen k (Finset.mem_range.1 hk)), invA_toPoly, ιA_toPoly, Finset.sum_mul, Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [numMat, KR.mget_numMat B C.n r k (Finset.mem_range.1 hr) (Finset.mem_range.1 hk)]
    rw [Algebra.smul_def, Algebra.smul_def, div_eq_mul_inv, map_mul, map_mul]; ring
  rw [hL, hR, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  intro r hr
  exact (sub_eq_zero.1 (KR.powers_indep C hv _ h r hr)).symm

lemma toPoly_symm (q : Polynomial K) : CPolynomial.toPoly ((CPolynomial.ringEquiv (R := K)).symm q) = q := by
  rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]

/-- Polynomial coordinates of an element of `spanR`, as a list. -/
lemma exists_coords {x : FF C} (hv : C.low.length = C.n) (hlen : ∀ k < C.n, (B.num.getD k []).length ≤ C.n)
    (hx : x ∈ B.spanR C) :
    ∃ c : List (Poly K), x = ∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget c k)) * KR.bE C B k := by
  rw [OrderBasis.spanR, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨f, hf⟩ := hx
  refine ⟨(List.range C.n).map fun k => if hk : k < C.n then (CPolynomial.ringEquiv (R := K)).symm (f ⟨k, hk⟩)
    else 0, ?_⟩
  rw [← hf, ← Fin.sum_univ_eq_sum_range (fun k => ιA (CPolynomial.toPoly (lget ((List.range C.n).map fun k =>
    if hk : k < C.n then (CPolynomial.ringEquiv (R := K)).symm (f ⟨k, hk⟩) else 0) k)) * KR.bE C B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.2
  rw [KR.elem_eq C B k (hlen k k.2), Algebra.smul_def]
  congr 2
  simp [lget, hk, toPoly_symm]

lemma yreduce_length (n : ℕ) (low u : List (Poly K)) : (yreduce n low u).length = n := by
  simp [yreduce_eq]

/-- **The bridge.** Under the round invariant, the producer's `tables` are the true coordinates of `1` and of the
products `bᵢ bⱼ`: the order facts for `c0Of C B`. -/
theorem bridge' (h : R2Core C B) : KR.BasisFacts C B (c0Of C B) := by
  have hv := h.low
  have hlen : ∀ k < C.n, (B.num.getD k []).length ≤ C.n := fun k hk => (h.den k hk).2
  have hden : ∀ k < C.n, lget B.den k ≠ 0 := fun k hk => (h.den k hk).1
  refine ⟨⟨⟨hv, h.n2⟩, hlen, hden, ?_, ?_⟩, ?_⟩
  · intro i hi j hj
    have hbi : KR.bE C B i ∈ B.spanR C := by
      rw [← KR.elem_eq C B ⟨i, hi⟩ (hlen i hi)]; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hbj : KR.bE C B j ∈ B.spanR C := by
      rw [← KR.elem_eq C B ⟨j, hj⟩ (hlen j hj)]; exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨c, hc⟩ := exists_coords hv hlen (h.mul _ hbi _ hbj)
    have hprod : KR.bE C B i * KR.bE C B j =
        yval C (yreduce C.n C.low (lmul (B.num.getD i []) (B.num.getD j []))) *
          invA C (CPolynomial.toPoly (lget B.den i * lget B.den j)) := by
      rw [yval_yreduce C hv, yval_lmul, CPolynomial.toPoly_mul, invA_mul, KR.bE, KR.bE]; ring
    have hk := tables_m_spec C B i j hi hj c h.det hden
      (kappa_of_eq hv hlen _ (by rw [yreduce_length]) _ c (hprod ▸ hc))
    rw [hc]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [show m3 (c0Of C B) i j k = lget (((tables C B).2.getD i []).getD j []) k from rfl,
      hk k (Finset.mem_range.1 hk')]
  · obtain ⟨c, hc⟩ := exists_coords hv hlen h.one
    have h1 : (1 : FF C) = yval C [1] * invA C (CPolynomial.toPoly 1) := by
      rw [CPolynomial.toPoly_one, invA, map_one, inv_one, map_one, mul_one]
      simp [yval, toPolyY, lget]
    have hk := tables_one_spec C B c h.det hden (kappa_of_eq hv hlen [1] (by have := h.n2; simp; omega) 1 c (h1 ▸ hc))
    rw [hc]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [show lget (c0Of C B).one k = lget (tables C B).1 k from rfl, hk k (Finset.mem_range.1 hk')]
  · intro h0
    apply h.det
    have := congrArg CPolynomial.toPoly h0
    rw [toPoly_mdet, CPolynomial.toPoly_zero] at this
    have e : toMat (numMat B C.n) C.n = (CPolynomial.ringEquiv (R := K)).toRingHom.mapMatrix (ofL (numMat B C.n) C.n C.n) := by
      ext i j; simp [toMat, ofL]
    rw [show ((List.range C.n).map fun i => (List.range C.n).map fun j => lget (B.num.getD j []) i) = numMat B C.n
      from rfl, e, ← RingHom.map_det] at this
    exact CPolynomial.toPoly_injective (by rw [CPolynomial.toPoly_zero]; exact this)

end Bridge

/-- **The bridge** (with the nontriviality instance derived from the invariant). -/
theorem bridgeCore {C : Curve K} {B : OrderBasis K} (h : R2Core C B) :
    @KR.BasisFacts K _ _ C (KR.nontrivial_FF C h.low (by have := h.n2; omega)) B (c0Of C B) :=
  @bridge' K _ _ C (KR.nontrivial_FF C h.low (by have := h.n2; omega)) B h

/-- **The bridge** under the round invariant. -/
theorem bridge {C : Curve K} {B : OrderBasis K} {p : Poly K} (h : R2Inv C B p) :
    @KR.BasisFacts K _ _ C (KR.nontrivial_FF C h.low (by have := h.n2; omega)) B (c0Of C B) :=
  bridgeCore h.toCore

end Risch.GC.R2
