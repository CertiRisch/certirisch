import Risch.GK.C6c.SemRes
import Risch.GK.GCInt.Coords
import Risch.GK.GCInt.PlaceOf
import Risch.GK.GCInt.Embed
import Risch.GK.GCInt.Nil
import Risch.Algebraic.Generic.GCInt.Coords
import Risch.Algebraic.Generic.GCInt.Witnessed
import Risch.Algebraic.Generic.Hyp.Units

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the structure argument by coordinates (S9 over `K`)

Ported from `Risch/GC/C6c/SemTorsCoord.lean` (the Bézout coordinates), `Risch/GC/C6c/SemTorsKit.lean`
(`reads_of_exp`, `reads_of_fibre`, `readsQ_fin`, `readsQ_inf`), `Risch/GC/C6c/SemTors.lean` (`res_unseen_C`,
`torsion_of_elementary_CQ_of`) and `Risch/AlgC/M4/P8/TorsionPK.lean` (`trager_span_any`), over `K` for `AlgRealK`
through `phiK` (ADR 0065 §28.49–§28.52, route R). Internal, unsigned. The ℚ files are unchanged. Changes:

* `reads_of_expK`, `reads_of_fibreK`: the ℚ lemmas ask for a `DPlace` for **every** ring hom `g` with non-constant `x`
  (over ℚ every ring hom fixes ℚ); over `K` only for `g` fixing `K` through `τ`, which is what `reads_of_exp`'s own
  `g = lmap ρ ∘ ε` does (`ε` fixes `K`, GK's `IsExpansion`; `ρ` extends `σ`, which restricts to `τ`), and what GK's
  `GReal.exists_place_of_hom` needs;
* `lamK`: the ℚ-linear `λⱼ : Ck → ℚ` is any extension of `coordQ(·)ⱼ` along `K → Ck` (a left inverse of
  `K →ₗ[ℚ] Ck`); with it Trager's span step reads coordinate `j` of every residue (decision 1);
* `torsion_of_elementary_K` (S9 by coordinates): if `g` has an elementary integral and S1's conclusion holds for the
  coordinate divisor `D` (`m·res_p(g)` read through `coordQ(·)ⱼ` is `e·D(Q)`), a positive multiple of `D` is
  principal on `C`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Module Risch Risch.GC Risch.AlgCK Risch.GK.GCInt IsDedekindDomain Risch.Hyp
  Risch.Hyp.Laurent
open Risch.GCInt (DPlace lmap NN exists_lift_of_NN ofPowerSeries_shift NN_add NN_algebraMap NN_coe NN_mul)
open Risch.GC.C6c (ReadsAt DOverV DOverG principal_descent_gen kconst_of_accept liesOver_of_mem)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local instance instFactMonicSTo (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-! ## The Bézout identity -/

/-- **`A·f + B·f_y = H(x)`, `H ≠ 0`** (`f` is separable over `K(x)`). -/
theorem exists_bezoutK (C : Curve K) [Fact (Irreducible C.toPolyK)] :
    ∃ (A Bc : K[X][X]) (H : K[X]), H ≠ 0 ∧ A * C.toPoly + Bc * derivative C.toPoly = Polynomial.C H := by
  classical
  have hirr : Irreducible C.toPolyK := Fact.out
  have hsep : C.toPolyK.Separable := hirr.separable
  obtain ⟨a, b, hab⟩ := hsep
  have hK : C.toPolyK = C.toPoly.map (algebraMap K[X] (RatFunc K)) := rfl
  set M := nonZeroDivisors K[X]
  obtain ⟨b1, hb1M, hb1⟩ := IsLocalization.integerNormalization_spec M a
  obtain ⟨b2, hb2M, hb2⟩ := IsLocalization.integerNormalization_spec M b
  set A0 := IsLocalization.integerNormalization M a
  set B0 := IsLocalization.integerNormalization M b
  refine ⟨Polynomial.C b2 * A0, Polynomial.C b1 * B0, b1 * b2,
    mul_ne_zero (nonZeroDivisors.ne_zero hb1M) (nonZeroDivisors.ne_zero hb2M), ?_⟩
  apply Polynomial.map_injective (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective K[X] (RatFunc K))
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hb1, hb2, ← hK, ← Polynomial.derivative_map, ← hK]
  have e : ∀ (c : K[X]) (p : (RatFunc K)[X]), c • p = Polynomial.C (algebraMap K[X] (RatFunc K) c) * p :=
    fun c p => by rw [Algebra.smul_def]; rfl
  rw [e, e, map_mul, Polynomial.C_mul]
  linear_combination (Polynomial.C (algebraMap K[X] (RatFunc K) b1) *
    Polynomial.C (algebraMap K[X] (RatFunc K) b2)) * hab

/-! ## Coordinates through a GI realization -/

section Coords

variable [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : GReal inp Ck L)

lemma fy_ne_of_bezoutK {A Bc : K[X][X]} {H : K[X]}
    (hab : A * inp.C.toPoly + Bc * derivative inp.C.toPoly = Polynomial.C H) (α β : Ck)
    (hf : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β = 0)
    (hα : H.eval₂ (algebraMap K Ck) α ≠ 0) :
    (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β ≠ 0 := by
  intro h0
  have e := congrArg (fun P => P.eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) β) hab
  simp only [eval₂_add, eval₂_mul, hf, h0, mul_zero, zero_add, eval₂_C, coe_eval₂RingHom] at e
  exact hα e.symm

lemma card_roots_fAt_of_bezoutK {A Bc : K[X][X]} {H : K[X]}
    (hab : A * inp.C.toPoly + Bc * derivative inp.C.toPoly = Polynomial.C H) (α : Ck)
    (hα : H.eval₂ (algebraMap K Ck) α ≠ 0) :
    (fAt (inp := inp) α).roots.Nodup ∧ (fAt (inp := inp) α).roots.card = inp.C.n := by
  classical
  have h0 : fAt (inp := inp) α ≠ 0 := (fAt_monic α).ne_zero
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun β => ?_, ?_⟩
  · rw [count_roots]
    by_contra hlt
    push Not at hlt
    obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot h0).1 hlt
    rw [IsRoot, fAt, eval_map] at hr
    rw [IsRoot, fAt, derivative_map, eval_map] at hd
    exact fy_ne_of_bezoutK hab α β hr hα hd
  · rw [IsAlgClosed.card_roots_eq_natDegree, fAt_natDegree]

lemma hensel_family_of_bezoutK {A Bc : K[X][X]} {H : K[X]}
    (hab : A * inp.C.toPoly + Bc * derivative inp.C.toPoly = Polynomial.C H) (α : Ck)
    (hα : H.eval₂ (algebraMap K Ck) α ≠ 0) :
    ∃ (p : Fin inp.C.n → DPlace Ck L) (β : Fin inp.C.n → Ck), Function.Injective β ∧
      (∀ i, (p i).φ R.x = algebraMap Ck (LaurentSeries Ck) α + T) ∧
      (∀ i, NN ((p i).φ R.y)) ∧ (∀ i, ((p i).φ R.y).coeff 0 = β i) := by
  classical
  obtain ⟨hnd, hcard⟩ := card_roots_fAt_of_bezoutK hab α hα
  set rts := (fAt (inp := inp) α).roots.toFinset
  have hrc : rts.card = inp.C.n := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  let e := (Finset.equivFinOfCardEq hrc).symm
  have hroot : ∀ i, inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) (e i : Ck) = 0 := by
    intro i
    have := (e i).2
    rw [Multiset.mem_toFinset, mem_roots (fAt_monic α).ne_zero, IsRoot, fAt, eval_map] at this
    exact this
  choose p Z hZ0 hpx hpy hpw using fun i =>
    R.exists_henselPlace α (e i) (hroot i) (fy_ne_of_bezoutK hab α _ (hroot i) hα)
  refine ⟨p, fun i => e i, fun i j h => e.injective (Subtype.ext h), hpx, fun i => ?_, fun i => ?_⟩
  · rw [hpy]; exact NN_coe _
  · rw [hpy, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0]

theorem dvd_at_goodK [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax inp.C B mc = true) {A Bc : K[X][X]} {H : K[X]}
    (hab : A * inp.C.toPoly + Bc * derivative inp.C.toPoly = Polynomial.C H)
    (α : Ck) (hα : H.eval₂ (algebraMap K Ck) α ≠ 0) (z : L)
    (hz : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ z)) (P : Fin inp.C.n → Ck[X])
    (h : aeval R.x (X - Polynomial.C α) * z = ∑ k, aeval R.x (P k) * R.bL B k) :
    ∀ k, (X - Polynomial.C α) ∣ P k := by
  classical
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨p, β, hβ, hpx, hpy, hpy0⟩ := hensel_family_of_bezoutK R hab α hα
  have hxN : ∀ i, NN ((p i).φ R.x) := fun i => by
    rw [hpx]; exact NN_add (NN_algebraMap α) (Or.inr (by rw [Risch.Hyp.order_T]; norm_num))
  have hbN : ∀ i (k : Fin inp.C.n), NN ((p i).φ (R.bL B k)) := fun i k => by
    rw [← R.toFF_bE]; exact DPlace.NN_toFF R (p i) (hxN i) (bE_isIntegral hmax k)
  have hdet := R.det_vals_ne_zero hB (fun i => (p i).φ) α (fun i c => (p i).φ_C c) hpx β hβ hpy hpy0 hbN
  choose Bk hBk using fun i k => exists_lift_of_NN (hbN i k)
  choose Zl hZl using fun i => exists_lift_of_NN (hz (p i) (hxN i))
  have hX : ∀ i, (p i).φ R.x = HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X) := fun i => by
    rw [hpx, ofPowerSeries_shift]
  have hmv : (Matrix.of fun i (k : Fin inp.C.n) => ((p i).φ (R.bL B k)).coeff 0).mulVec
      (fun k => (P k).eval α) = 0 := by
    funext i
    have h1 := congrArg (p i).φ h
    rw [map_mul, Risch.GCInt.DPlace.φ_aeval_Ck, map_sum, hX, ← hZl] at h1
    have hr : ∑ k, (p i).φ (aeval R.x (P k) * R.bL B k) = HahnSeries.ofPowerSeries ℤ Ck
        (∑ k, aeval (PowerSeries.C α + PowerSeries.X) (P k) * Bk i k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Risch.GCInt.DPlace.φ_aeval_Ck, hX, ← hBk, map_mul]
      congr 1
      rw [aeval_def, aeval_def, hom_eval₂]
      congr 1
    rw [hr, show aeval (HahnSeries.ofPowerSeries ℤ Ck (PowerSeries.C α + PowerSeries.X))
        (X - Polynomial.C α) = HahnSeries.ofPowerSeries ℤ Ck PowerSeries.X by
      rw [map_sub, aeval_X, aeval_C, map_add, HahnSeries.ofPowerSeries_C, Risch.GCInt.C_eq_algebraMap]; ring,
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

theorem clear_goodK [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax inp.C B mc = true) {A Bc : K[X][X]} {H : K[X]}
    (hab : A * inp.C.toPoly + Bc * derivative inp.C.toPoly = Polynomial.C H)
    (v : L) (hv : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ v)) :
    ∀ (d : ℕ) (D : Ck[X]), D.natDegree = d → D.Monic → ∀ P : Fin inp.C.n → Ck[X],
      aeval R.x D * v = ∑ k, aeval R.x (P k) * R.bL B k →
      ∃ (D' : Ck[X]) (P' : Fin inp.C.n → Ck[X]), D'.Monic ∧
        (∀ α, D'.IsRoot α → H.eval₂ (algebraMap K Ck) α = 0) ∧
        aeval R.x D' * v = ∑ k, aeval R.x (P' k) * R.bL B k := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro D hd hD P hP
    by_cases hall : ∀ α, D.IsRoot α → H.eval₂ (algebraMap K Ck) α = 0
    · exact ⟨D, P, hD, hall, hP⟩
    push Not at hall
    obtain ⟨α, hα, hun⟩ := hall
    obtain ⟨D₁, hD₁⟩ := dvd_iff_isRoot.2 hα
    have hD₁m : D₁.Monic := by
      rw [hD₁] at hD; exact (monic_X_sub_C α).of_mul_monic_left hD
    have hdeg : D₁.natDegree < d := by
      rw [← hd, hD₁, (monic_X_sub_C α).natDegree_mul hD₁m, natDegree_X_sub_C]; omega
    have hz : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ (aeval R.x D₁ * v)) := fun p hx => by
      rw [map_mul, Risch.GCInt.DPlace.φ_aeval_Ck]
      exact NN_mul (Risch.GCInt.NN_aeval_Ck hx D₁) (hv p hx)
    have hP' : aeval R.x (X - Polynomial.C α) * (aeval R.x D₁ * v) =
        ∑ k, aeval R.x (P k) * R.bL B k := by
      rw [← mul_assoc, ← map_mul, ← hD₁, hP]
    have hdv := dvd_at_goodK R hB hab α hun _ hz P hP'
    choose P₁ hP₁ using hdv
    have hxα : aeval R.x (X - Polynomial.C α) ≠ 0 := R.aeval_x_ne_zero_Ck (X_sub_C_ne_zero α)
    refine ih _ hdeg D₁ rfl hD₁m P₁ ?_
    apply mul_left_cancel₀ hxα
    rw [hP', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP₁ k, map_mul]; ring

lemma dvd_H_powK {H : K[X]} {D : Ck[X]} (hD : D.Monic)
    (hroots : ∀ α, D.IsRoot α → H.eval₂ (algebraMap K Ck) α = 0) :
    D ∣ (H.map (algebraMap K Ck)) ^ D.natDegree := by
  have hD' := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := D) IsAlgClosed.card_roots_eq_natDegree
  rw [hD.leadingCoeff, C_1, one_mul] at hD'
  conv_lhs => rw [← hD']
  rw [← IsAlgClosed.card_roots_eq_natDegree (p := D), ← Multiset.prod_replicate,
    ← Multiset.map_const']
  refine Multiset.prod_dvd_prod_of_dvd _ _ fun α hα => ?_
  rw [dvd_iff_isRoot, IsRoot, eval_map]
  exact hroots α ((mem_roots hD.ne_zero).1 hα)

theorem poly_coords_of_bezoutK [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax inp.C B mc = true) {A Bc : K[X][X]} {H : K[X]}
    (hab : A * inp.C.toPoly + Bc * derivative inp.C.toPoly = Polynomial.C H)
    (v : L) (hv : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ v)) :
    ∃ (N : ℕ) (P : Fin inp.C.n → Ck[X]),
      aeval R.x (H ^ N) * v = ∑ k, aeval R.x (P k) * R.bL B k := by
  classical
  have hmax := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R.Kx).1 (R.bL_span hmax (Submodule.mem_top (x := v)))
  set r : Fin inp.C.n → RatFunc Ck := fun k => R.eψ.symm (a k)
  have har : ∀ k, (a k : L) = aeval R.x (r k).num / aeval R.x (r k).denom := by
    intro k
    have : a k = R.eψ (r k) := by simp [r]
    rw [this, R.eψ_apply]
    conv_lhs => rw [← RatFunc.num_div_denom (r k)]
    rw [map_div₀, R.ψ_algebraMap, R.ψ_algebraMap]
  set D0 : Ck[X] := ∏ k, (r k).denom
  have hD0 : D0.Monic := monic_prod_of_monic _ _ fun k _ => RatFunc.monic_denom _
  set P0 : Fin inp.C.n → Ck[X] := fun k => (r k).num * ∏ l ∈ Finset.univ.erase k, (r l).denom
  have hP0 : aeval R.x D0 * v = ∑ k, aeval R.x (P0 k) * R.bL B k := by
    rw [← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, har]
    have hdk : aeval R.x (r k).denom ≠ 0 := R.aeval_x_ne_zero_Ck (RatFunc.denom_ne_zero _)
    have hsplit : D0 = (r k).denom * ∏ l ∈ Finset.univ.erase k, (r l).denom :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    rw [hsplit, map_mul, map_mul]
    field_simp
  obtain ⟨D', P', hD', hroots, hP'⟩ := clear_goodK R hB hab v hv _ D0 rfl hD0 P0 hP0
  obtain ⟨Q, hQ⟩ := dvd_H_powK hD' hroots
  refine ⟨D'.natDegree, fun k => Q * P' k, ?_⟩
  have hH : aeval R.x (H ^ D'.natDegree) = aeval R.x D' * aeval R.x Q := by
    rw [← aeval_map_algebraMap Ck, Polynomial.map_pow, hQ, map_mul]
  rw [hH, mul_comm (aeval R.x D'), mul_assoc, hP', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]; ring

end Coords

end Risch.GK.C6c
