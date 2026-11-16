import Risch.GCInt.Bound

/-!
# ADR 0032 stage GI4: GI-S5, step C — polynomial coordinates

At an unlisted `α`, the `n` Hensel places `σᵢ` give `det [σᵢ(bₖ)](0) ≠ 0`: `yᵐ = Σₖ Mₘₖ(x) bₖ` with
`Mₘₖ ∈ ℚ[x]` (G1's basis spans the integral closure), so the Vandermonde matrix of the distinct
`βᵢ = σᵢ(y)(0)` factors through `[σᵢ(bₖ)](0)`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

lemma GReal.toFF_algebraMap_poly (q : ℚ[X]) :
    R.toFF (algebraMap ℚ[X] (FF inp.C) q) = aeval R.x q := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF inp.C), AdjoinRoot.algebraMap_eq, R.toFF_of,
    R.Φ₀_algebraMap]

/-- **Powers of `y` in G1's basis, with `ℚ[x]` coefficients.** -/
lemma GReal.ypow_coords [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) (m : ℕ) :
    ∃ M : Fin inp.C.n → ℚ[X], R.y ^ m = ∑ k, aeval R.x (M k) * R.bL B k := by
  have hint : IsIntegral ℚ[X] (yF inp.C ^ m) := (isIntegral_yF inp.C).pow m
  have hmem : yF inp.C ^ m ∈ B.span inp.C := by
    rw [span_eq_integralClosure inp.C B mc hB]; exact hint
  obtain ⟨M, hM⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ[X]).1 hmem
  refine ⟨M, ?_⟩
  have h := congrArg R.toFF hM
  rw [map_sum, map_pow, show R.toFF (yF inp.C) = R.y from R.toFF_root] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, map_mul, R.toFF_algebraMap_poly,
    ← bv_eq_elem (checkMaxAt_of_checkMax hB), show R.toFF (bv B inp.C k) = R.bL B k from R.toFF_bE B k]

lemma exists_lift_of_NN {f : LaurentSeries Ck} (h : NN f) :
    ∃ F : PowerSeries Ck, HahnSeries.ofPowerSeries ℤ Ck F = f := by
  rcases h with h | h
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact exists_coe_of_order_nonneg h

/-- **The values of the basis at the `n` points over an unlisted `α` are independent.** -/
theorem GReal.det_vals_ne_zero [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax inp.C B mc = true) (σ : Fin inp.C.n → (L →+* LaurentSeries Ck)) (α : Ck)
    (hx : ∀ i, σ i R.x = algebraMap Ck (LaurentSeries Ck) α + T) (β : Fin inp.C.n → Ck)
    (hβ : Function.Injective β) (hyN : ∀ i, NN (σ i R.y)) (hy0 : ∀ i, (σ i R.y).coeff 0 = β i)
    (hb : ∀ i (k : Fin inp.C.n), NN (σ i (R.bL B k))) :
    (Matrix.of fun i (k : Fin inp.C.n) => (σ i (R.bL B k)).coeff 0).det ≠ 0 := by
  classical
  choose Bk hBk using fun i k => exists_lift_of_NN (hb i k)
  choose Y hY using fun i => exists_lift_of_NN (hyN i)
  choose M hM using fun m : Fin inp.C.n => R.ypow_coords hB m
  have hX : ∀ i, σ i R.x = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X) := fun i => by
    rw [hx, ofPowerSeries_shift]
  -- `βᵢᵐ = Σₖ Mₘₖ(α) bₖ(Pᵢ)(0)`
  have hrel : ∀ (i m : Fin inp.C.n), β i ^ (m : ℕ) =
      ∑ k, aeval α (M m k) * PowerSeries.constantCoeff (Bk i k) := by
    intro i m
    have h := congrArg (σ i) (hM m)
    have hl : σ i (R.y ^ (m : ℕ)) = HahnSeries.ofPowerSeries ℤ Ck (Y i ^ (m : ℕ)) := by
      rw [map_pow, map_pow, hY]
    have hr : σ i (∑ k, aeval R.x (M m k) * R.bL B k) = HahnSeries.ofPowerSeries ℤ Ck
        (∑ k, aeval (PowerSeries.C α + PowerSeries.X) (M m k) * Bk i k) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_aeval_rat, map_aeval_rat, hX, hBk]
    rw [hl, hr] at h
    have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h)
    rw [map_pow, map_sum] at h2
    have hY0 : PowerSeries.constantCoeff (Y i) = β i := by
      rw [← hy0 i, ← hY i, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hY0] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_aeval_rat]
    congr 2
    simp
  -- the Vandermonde matrix factors
  have hfac : Matrix.vandermonde β = (Matrix.of fun i (k : Fin inp.C.n) => (σ i (R.bL B k)).coeff 0) *
      Matrix.of fun k (m : Fin inp.C.n) => aeval α (M m k) := by
    ext i m
    rw [Matrix.vandermonde_apply, Matrix.mul_apply, hrel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, Matrix.of_apply, ← hBk, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm]
  intro h0
  have := Matrix.det_vandermonde_ne_zero_iff.2 hβ
  rw [hfac, Matrix.det_mul, h0, zero_mul] at this
  exact this rfl

/-- **The `n` Hensel places over an unlisted `α`**, with distinct values `βᵢ` of `y`. -/
lemma GReal.hensel_family [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (hc : checkCurveG inp c = true)
    (α : Ck) (hα : ∀ fw ∈ c.s.fins, (tp fw.π).eval₂ (algebraMap ℚ Ck) α ≠ 0) :
    ∃ (p : Fin inp.C.n → DPlace Ck L) (β : Fin inp.C.n → Ck), Function.Injective β ∧
      (∀ i, (p i).φ R.x = algebraMap Ck (LaurentSeries Ck) α + T) ∧
      (∀ i, NN ((p i).φ R.y)) ∧ (∀ i, ((p i).φ R.y).coeff 0 = β i) := by
  classical
  obtain ⟨hnd, hcard⟩ := card_roots_fAt (checkCurveG_valid hc) (checkCurveG_cover hc) α hα
  set rts := (fAt (inp := inp) α).roots.toFinset
  have hrc : rts.card = inp.C.n := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  let e := (Finset.equivFinOfCardEq hrc).symm
  have hroot : ∀ i, inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ Ck) α) (e i : Ck) = 0 := by
    intro i
    have := (e i).2
    rw [Multiset.mem_toFinset, mem_roots (fAt_monic α).ne_zero, IsRoot, fAt, eval_map] at this
    exact this
  choose p Z hZ0 hpx hpy hpw using fun i =>
    R.exists_henselPlace_of_cover (checkCurveG_valid hc) (checkCurveG_cover hc) α hα (e i) (hroot i)
  refine ⟨p, fun i => e i, fun i j h => e.injective (Subtype.ext h), hpx, fun i => ?_, fun i => ?_⟩
  · rw [hpy]; exact NN_coe _
  · rw [hpy, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0]

lemma bE_isIntegral [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hmax : checkMaxAt inp.C B mc = true) (k : Fin inp.C.n) : IsIntegral ℚ[X] (bE inp.C B k) :=
  IsIntegral.of_mem_of_fg (ord hmax) (ord_fg hmax) _ (Submodule.subset_span ⟨k, rfl⟩)

lemma DPlace.φ_aeval_Ck (p : DPlace Ck L) (q : Ck[X]) (z : L) : p.φ (aeval z q) = aeval (p.φ z) q := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext fun c => by rw [RingHom.comp_apply, p.φ_C, C_eq_algebraMap]

/-- **Division at an unlisted point.** If `(x - α)·z = Σₖ Pₖ(x) bₖ` with `z` pole-free wherever `x`
is, then `X - α` divides every `Pₖ`. -/
theorem GReal.dvd_at_unlisted [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (hc : checkCurveG inp c = true)
    (α : Ck) (hα : ∀ fw ∈ c.s.fins, (tp fw.π).eval₂ (algebraMap ℚ Ck) α ≠ 0) (z : L)
    (hz : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ z)) (P : Fin inp.C.n → Ck[X])
    (h : aeval R.x (X - Polynomial.C α) * z = ∑ k, aeval R.x (P k) * R.bL c.B k) :
    ∀ k, (X - Polynomial.C α) ∣ P k := by
  classical
  have hB : checkMax inp.C c.B c.mc = true := by
    have hs := checkCurveG_supp hc
    simp only [checkSupp, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1
  have hmax := checkCurveG_max hc
  obtain ⟨p, β, hβ, hpx, hpy, hpy0⟩ := R.hensel_family c hc α hα
  have hxN : ∀ i, NN ((p i).φ R.x) := fun i => by
    rw [hpx]; exact NN_add (NN_algebraMap α) (Or.inr (by rw [order_T]; norm_num))
  have hbN : ∀ i (k : Fin inp.C.n), NN ((p i).φ (R.bL c.B k)) := fun i k => by
    rw [← R.toFF_bE]; exact DPlace.NN_toFF R (p i) (hxN i) (bE_isIntegral hmax k)
  have hdet := R.det_vals_ne_zero hB (fun i => (p i).φ) α hpx β hβ hpy hpy0 hbN
  choose Bk hBk using fun i k => exists_lift_of_NN (hbN i k)
  choose Zl hZl using fun i => exists_lift_of_NN (hz (p i) (hxN i))
  have hX : ∀ i, (p i).φ R.x = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X) := fun i => by
    rw [hpx, ofPowerSeries_shift]
  -- at `t = 0`: `Σₖ Pₖ(α) bₖ(Pᵢ)(0) = 0`
  have hmv : (Matrix.of fun i (k : Fin inp.C.n) => ((p i).φ (R.bL c.B k)).coeff 0).mulVec
      (fun k => (P k).eval α) = 0 := by
    funext i
    have h1 := congrArg (p i).φ h
    rw [map_mul, DPlace.φ_aeval_Ck, map_sum, hX, ← hZl] at h1
    have hr : ∑ k, (p i).φ (aeval R.x (P k) * R.bL c.B k) = HahnSeries.ofPowerSeries ℤ Ck
        (∑ k, aeval (PowerSeries.C α + PowerSeries.X) (P k) * Bk i k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, DPlace.φ_aeval_Ck, hX, ← hBk, map_mul]
      congr 1
      rw [aeval_def, aeval_def, hom_eval₂]
      congr 1
    rw [hr, show aeval (HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X))
        (X - Polynomial.C α) = HahnSeries.ofPowerSeries ℤ Ck PowerSeries.X by
      rw [map_sub, aeval_X, aeval_C, map_add, HahnSeries.ofPowerSeries_C, C_eq_algebraMap]; ring,
      ← map_mul] at h1
    have h2 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h1)
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul, map_sum] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← hBk, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm]
    congr 1
    rw [aeval_def, hom_eval₂, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero,
      eval]
    congr 1
  have hP := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
  intro k
  rw [dvd_iff_isRoot]
  exact congrFun hP k

end Risch.GCInt
