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
    ← bv_eq_elem (checkMaxAt_basis (checkMaxAt_of_checkMax hB)), show R.toFF (bv B inp.C k) = R.bL B k from R.toFF_bE B k]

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
    (hmax : BasisFacts inp.C B mc) (k : Fin inp.C.n) : IsIntegral ℚ[X] (bE inp.C B k) :=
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
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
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

lemma NN_aeval_Ck {s : LaurentSeries Ck} (hs : NN s) (q : Ck[X]) : NN (aeval s q) := by
  rw [aeval_def]
  induction q using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact NN_algebraMap a
  | add p q hp hq => rw [eval₂_add]; exact NN_add hp hq
  | monomial k a _ => rw [eval₂_mul, eval₂_C, eval₂_X_pow]; exact NN_mul (NN_algebraMap a) (NN_pow hs _)

/-- `Hπ = Π πₖ` over the listed finite fibres. -/
noncomputable def Hπ (fins : List FibreW) : ℚ[X] := (fins.map fun fw => tp fw.π).prod

/-- **Strip the unlisted roots.** -/
theorem GReal.clear_unlisted [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (hc : checkCurveG inp c = true)
    (v : L) (hv : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ v)) :
    ∀ (d : ℕ) (D : Ck[X]), D.natDegree = d → D.Monic → ∀ P : Fin inp.C.n → Ck[X],
      aeval R.x D * v = ∑ k, aeval R.x (P k) * R.bL c.B k →
      ∃ (D' : Ck[X]) (P' : Fin inp.C.n → Ck[X]), D'.Monic ∧
        (∀ α, D'.IsRoot α → ∃ fw ∈ c.s.fins, (tp fw.π).eval₂ (algebraMap ℚ Ck) α = 0) ∧
        aeval R.x D' * v = ∑ k, aeval R.x (P' k) * R.bL c.B k := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro D hd hD P hP
    by_cases hall : ∀ α, D.IsRoot α → ∃ fw ∈ c.s.fins, (tp fw.π).eval₂ (algebraMap ℚ Ck) α = 0
    · exact ⟨D, P, hD, hall, hP⟩
    push Not at hall
    obtain ⟨α, hα, hun⟩ := hall
    obtain ⟨D₁, hD₁⟩ := dvd_iff_isRoot.2 hα
    have hD₁m : D₁.Monic := by
      rw [hD₁] at hD; exact (monic_X_sub_C α).of_mul_monic_left hD
    have hdeg : D₁.natDegree < d := by
      rw [← hd, hD₁, (monic_X_sub_C α).natDegree_mul hD₁m, natDegree_X_sub_C]; omega
    have hz : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ (aeval R.x D₁ * v)) := fun p hx => by
      rw [map_mul, DPlace.φ_aeval_Ck]
      exact NN_mul (NN_aeval_Ck hx D₁) (hv p hx)
    have hP' : aeval R.x (X - Polynomial.C α) * (aeval R.x D₁ * v) =
        ∑ k, aeval R.x (P k) * R.bL c.B k := by
      rw [← mul_assoc, ← map_mul, ← hD₁, hP]
    have hdv := R.dvd_at_unlisted c hc α hun _ hz P hP'
    choose P₁ hP₁ using hdv
    have hxα : aeval R.x (X - Polynomial.C α) ≠ 0 := R.aeval_x_ne_zero_Ck (X_sub_C_ne_zero α)
    refine ih _ hdeg D₁ rfl hD₁m P₁ ?_
    apply mul_left_cancel₀ hxα
    rw [hP', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP₁ k, map_mul]; ring

/-- A monic polynomial with all roots among the listed fibres divides a power of `Hπ`. -/
lemma dvd_Hπ_pow (fins : List FibreW) {D : Ck[X]} (hD : D.Monic)
    (hroots : ∀ α, D.IsRoot α → ∃ fw ∈ fins, (tp fw.π).eval₂ (algebraMap ℚ Ck) α = 0) :
    D ∣ ((Hπ fins).map (algebraMap ℚ Ck)) ^ D.natDegree := by
  have hD' := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := D) IsAlgClosed.card_roots_eq_natDegree
  rw [hD.leadingCoeff, C_1, one_mul] at hD'
  conv_lhs => rw [← hD']
  rw [← IsAlgClosed.card_roots_eq_natDegree (p := D), ← Multiset.prod_replicate,
    ← Multiset.map_const']
  refine Multiset.prod_dvd_prod_of_dvd _ _ fun α hα => ?_
  obtain ⟨fw, hfw, hπ⟩ := hroots α ((mem_roots hD.ne_zero).1 hα)
  have h1 : X - Polynomial.C α ∣ (tp fw.π).map (algebraMap ℚ Ck) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map]; exact hπ
  refine h1.trans ?_
  rw [Hπ, Polynomial.map_list_prod, List.map_map]
  exact List.dvd_prod (List.mem_map.2 ⟨fw, hfw, rfl⟩)

/-- **Polynomial coordinates** (GI-S5, step C): an element pole-free wherever `x` is has
`Hπ(x)ᴺ · v = Σₖ Pₖ(x) bₖ` with `Pₖ ∈ Ck[x]`. -/
theorem GReal.poly_coords [Fact (Irreducible inp.C.toPolyK)] (c : GCert) (hc : checkCurveG inp c = true)
    (v : L) (hv : ∀ p : DPlace Ck L, NN (p.φ R.x) → NN (p.φ v)) :
    ∃ (N : ℕ) (P : Fin inp.C.n → Ck[X]),
      aeval R.x (Hπ c.s.fins ^ N) * v = ∑ k, aeval R.x (P k) * R.bL c.B k := by
  classical
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  -- coordinates over `Ck(x)`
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
  have hP0 : aeval R.x D0 * v = ∑ k, aeval R.x (P0 k) * R.bL c.B k := by
    rw [← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, har]
    have hdk : aeval R.x (r k).denom ≠ 0 := R.aeval_x_ne_zero_Ck (RatFunc.denom_ne_zero _)
    have hsplit : D0 = (r k).denom * ∏ l ∈ Finset.univ.erase k, (r l).denom :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    rw [hsplit, map_mul, map_mul]
    field_simp
  obtain ⟨D', P', hD', hroots, hP'⟩ := R.clear_unlisted c hc v hv _ D0 rfl hD0 P0 hP0
  obtain ⟨Q, hQ⟩ := dvd_Hπ_pow c.s.fins hD' hroots
  refine ⟨D'.natDegree, fun k => Q * P' k, ?_⟩
  have hH : aeval R.x (Hπ c.s.fins ^ D'.natDegree) = aeval R.x D' * aeval R.x Q := by
    rw [← aeval_map_algebraMap Ck, Polynomial.map_pow, hQ, map_mul]
  rw [hH, mul_comm (aeval R.x D'), mul_assoc, hP', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]; ring

end Risch.GCInt
