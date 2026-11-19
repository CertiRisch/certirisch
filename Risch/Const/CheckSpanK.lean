import Risch.Const.LIK
import Risch.Const.Span
import Risch.StructureK.Statements

/-!
# ADR 0039 M2: the tower check over a `ConstSpan` field (Q3; an untrusted parameter, the lead,
2026-11-18)

ADR 0018's `checkTowerK` (Tc2/Tc3, K1–K7) needs `ConstCoords`, which `ℚ(c₁, …, cₖ)` lacks. This
is its variant over `ConstSpan` (D1), beside it: the flattening's level 0 splits each coefficient
row into the `ℚ`-coordinates of **that row's own frame** (`ConstSpan.frame (List.ofFn row)`,
`ℚ`-linear and injective on the row's `ℚ`-span), so `flatQS_spec` (K1) holds as K1 does. The
support lemmas and K4–K7 are ADR 0018's, copied without the unused `ConstCoords` hypothesis (`S`
suffix); K3 is `StructureK.structure_radicalK_aux`, which never needed it.
-/

set_option linter.unusedSectionVars false

namespace Risch.S2
open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

section Support
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

theorem expWitnessK_eqS {k : ℕ} (N : ℕ) (z : LvlK K k) :
    expWitnessK N z = LvlK.t k ^ N / LvlK.up z := by
  apply Frac.toRF_injective
  show (RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹)).toRatFunc =
    Frac.toRF ((Frac.X : Frac (LvlK K k)) ^ N / Frac.C z)
  rw [Frac.toRF_div, Frac.toRF_npow, Frac.toRF_X, Frac.toRF_C, RatFn.toRatFunc_def]
  show algebraMap _ (RatFunc (LvlK K k)) (CompPoly.CPolynomial.monomial N z⁻¹).toPoly /
      algebraMap _ (RatFunc (LvlK K k)) (1 : Poly (LvlK K k)).toPoly = _
  rw [CompPoly.CPolynomial.monomial_toPoly, CompPoly.CPolynomial.toPoly_one, map_one, div_one,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, map_inv₀, div_eq_mul_inv, mul_comm]

theorem D_expWitnessK_eq_zeroS {k : ℕ} (T : TowerK K k) (b : LvlK K k) (N : ℕ) (z : LvlK K k)
    (h : ((N : ℤ) : LvlK K k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitnessK N z) = 0 := by
  rw [expWitnessK_eqS]
  by_cases hz : z = 0
  · rw [hz, map_zero, div_zero, map_zero]
  · have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
    have hpow : (T.snoc (.exp b)).D (LvlK.t k ^ N) =
        LvlK.up ((N : LvlK K k) * T.D b) * LvlK.t k ^ N := by
      rw [Derivation.leibniz_pow, TowerK.D_exp_t, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      rcases N with _ | N
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h' : (N : LvlK K k) * T.D b * z = T.D z := by
      rw [Int.cast_natCast] at h
      rw [h, div_mul_cancel₀ _ hz]
    rw [Derivation.leibniz_div, hpow, TowerK.D_up, smul_eq_mul, smul_eq_mul, ← h', map_mul,
      map_mul]
    field_simp
    simp only [map_mul]
    ring

theorem expWitnessK_not_constS {k : ℕ} (N : ℕ) (hN : N ≠ 0) (z : LvlK K k) (hz : z ≠ 0) (c : K) :
    expWitnessK N z ≠ LvlK.cst (k + 1) c := by
  rw [expWitnessK_eqS]
  intro h
  have hz' : LvlK.up z ≠ 0 := (map_ne_zero _).mpr hz
  apply t_zpow_ne_upK (m := (N : ℤ)) (by exact_mod_cast hN) (LvlK.cst k c * z)
  rw [zpow_natCast, map_mul, LvlK.up_cst, ← h, div_mul_cancel₀ _ hz']

/-- **Tc3.** What a step asks the span. -/
def stepTargetS {k : ℕ} (T : TowerK K k) : StepK K k → LvlK K k
  | .log u _ => T.D u / u
  | .exp b => T.D b

/-- **Tc3. The step logic** (ADR 0006's `stepFrom`, with `LvlK.cst` for the rational casts). -/
def stepFromS {k : ℕ} (T : TowerK K k) :
    (s : StepK K k) → Option (Fin k → ℚ) → TowerCheckK (T.snoc s)
  | _, none => .regular
  | .log u _, some r =>
      let v := combQK r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := LvlK.t k - LvlK.up v
            deriv_eq := by rw [map_sub, TowerK.D_log_t, TowerK.D_up, h, sub_self]
            not_const := fun c hc => LvlK.t_ne_up (v + LvlK.cst k c)
              (by rw [map_add, LvlK.up_cst, ← hc]; ring) }
      else .failed
  | .exp b, some r =>
      let N : ℕ := denL r
      let z := radProdK (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        if h : ((N : ℤ) : LvlK K k) * T.D b = T.D z / z then
          .relation
            { a := expWitnessK N z
              deriv_eq := D_expWitnessK_eq_zeroS T b N z h
              not_const := expWitnessK_not_constS N (denL_pos r).ne' z hz }
        else .failed
      else .failed

/-- `wᵢ` is the derivative of `θᵢ` (S0a over `K`). -/
theorem TowerK.D_thetaS {n : ℕ} (T : TowerK K n) (i : Fin n) : T.D (T.theta i) = T.w i := by
  induction T with
  | base => exact i.elim0
  | snoc T s ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases s with
      | log u hu =>
        simp only [TowerK.theta, TowerK.w, Fin.lastCases_last, TowerK.D_log_t]
      | exp b =>
        simp only [TowerK.theta, TowerK.w, Fin.lastCases_last, TowerK.D_up]
    · cases s <;> simp only [TowerK.theta, TowerK.w, Fin.lastCases_castSucc, TowerK.D_up, ih]

/-- `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0` (S0b over `K`). -/
theorem TowerK.rad_specS {n : ℕ} (T : TowerK K n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i := by
  induction T with
  | base => exact i.elim0
  | snoc T s ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases s with
      | log u hu =>
        simp only [TowerK.rad, TowerK.w, Fin.lastCases_last, TowerK.D_up, ← map_mul]
        exact ⟨(map_ne_zero _).mpr hu, by rw [div_mul_cancel₀ _ hu]⟩
      | exp b =>
        simp only [TowerK.rad, TowerK.w, Fin.lastCases_last, TowerK.D_exp_t]
        exact ⟨LvlK.t_ne_zero _, trivial⟩
    · obtain ⟨h0, h1⟩ := ih j
      cases s <;>
        simp only [TowerK.rad, TowerK.w, Fin.lastCases_castSucc, TowerK.D_up, h1, map_mul] <;>
        exact ⟨(map_ne_zero _).mpr h0, trivial⟩

/-- `combQK` of a family with one more member. -/
theorem combQK_snocS {k m : ℕ} (r : Fin m → ℚ) (c : ℚ) (g : Fin m → LvlK K k) (f : LvlK K k) :
    combQK (Fin.snoc r c : Fin (m + 1) → ℚ) (Fin.snoc g f : Fin (m + 1) → LvlK K k) =
      combQK r g + (c : LvlK K k) * f := by
  unfold combQK
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Rational coefficients are constants. -/
theorem D_combQKS {n m : ℕ} (T : TowerK K n) (r : Fin m → ℚ) (g : Fin m → LvlK K n) :
    T.D (combQK r g) = combQK r (fun i => T.D (g i)) := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  unfold combQK
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show T.D ((r j : ℚ) : LvlK K n) = 0 from Run.deriv_ratCast (L := LvlK K n) _, mul_zero,
    add_zero]

theorem combQK_negS {n m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K n) :
    combQK (-r) g = -combQK r g := by
  unfold combQK
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, Rat.cast_neg, neg_mul]

/-- The radical `∏ ρⱼ^{eⱼ}` is nonzero, with logarithmic derivative `Σ eⱼ·ρⱼ′/ρⱼ`. -/
theorem logDeriv_radProdKS {n m : ℕ} (T : TowerK K n) (e : Fin m → ℤ) (ρ : Fin m → LvlK K n)
    (hρ : ∀ i, ρ i ≠ 0) :
    radProdK e ρ ≠ 0 ∧
      T.D (radProdK e ρ) / radProdK e ρ = ∑ i, (e i : LvlK K n) * (T.D (ρ i) / ρ i) := by
  unfold radProdK
  have key : ∀ s : Finset (Fin m), (∏ j ∈ s, ρ j ^ e j) ≠ 0 ∧
      T.D (∏ j ∈ s, ρ j ^ e j) / (∏ j ∈ s, ρ j ^ e j) =
        ∑ i ∈ s, (e i : LvlK K n) * (T.D (ρ i) / ρ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨h0, h1⟩ := ih
      have hp : ρ a ^ e a ≠ 0 := zpow_ne_zero _ (hρ a)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨mul_ne_zero hp h0, ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← h1, ← D_zpow_div T.D _ _ (hρ a)]
      field_simp
      ring
  exact key Finset.univ

/-- The exp step's radical: `z = ∏ ρⱼ^{N·rⱼ}` is nonzero and `z′/z = N·Σ rⱼwⱼ`. -/
theorem radProdK_denL_specS {n : ℕ} (T : TowerK K n) (r : Fin n → ℚ) :
    radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad ≠ 0 ∧
      T.D (radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad) /
        radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad =
          (denL r : LvlK K n) * combQK r T.w := by
  have hρ : ∀ i, T.rad i ≠ 0 := fun i => (TowerK.rad_specS T i).1
  obtain ⟨hz, hlog⟩ := logDeriv_radProdKS T (fun j => ((denL r : ℚ) * r j).num) T.rad hρ
  refine ⟨hz, ?_⟩
  rw [hlog]
  unfold combQK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : T.D (T.rad j) / T.rad j = T.w j := by
    rw [(TowerK.rad_specS T j).2, mul_div_cancel_right₀ _ (hρ j)]
  rw [hw, show ((((denL r : ℚ) * r j).num : ℤ) : LvlK K n) =
      (((denL r : ℚ) * r j : ℚ) : LvlK K n) from by
    rw [← Rat.cast_intCast, denL_mul_num]]
  push_cast
  ring

/-- The step logic accepts exactly correct span witnesses (S6c over `K`). -/
theorem stepFromK_relation_iffS {k : ℕ} (T : TowerK K k) (s : StepK K k) (r : Fin k → ℚ) :
    (∃ w, stepFromS T s (some r) = .relation w) ↔ combQK r T.w = stepTargetS T s := by
  have hDθ : T.D (combQK r T.theta) = combQK r T.w := by
    rw [D_combQKS]
    exact congrArg (combQK r) (funext fun i => TowerK.D_thetaS T i)
  cases s with
  | log u hu =>
    simp only [stepFromS, stepTargetS]
    split_ifs with h
    · exact ⟨fun _ => hDθ ▸ h, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨w, hw⟩ => (nomatch hw), fun h2 => absurd (hDθ.trans h2) h⟩
  | exp b =>
    obtain ⟨hz, hlog⟩ := radProdK_denL_specS T r
    have hN : (denL r : LvlK K k) ≠ 0 := Nat.cast_ne_zero.mpr (denL_pos r).ne'
    simp only [stepFromS, stepTargetS]
    split_ifs with h
    · refine ⟨fun _ => ?_, fun _ => ⟨_, rfl⟩⟩
      rw [hlog, Int.cast_natCast] at h
      exact (mul_left_cancel₀ hN h).symm
    · refine ⟨fun ⟨_, hw⟩ => hw.elim, fun h2 => absurd ?_ h⟩
      rw [hlog, Int.cast_natCast, h2]

/-- A new constant refutes regularity. -/
theorem TowerRelationK.not_isRegularTowerKS {n : ℕ} {T : TowerK K n} (w : TowerRelationK T) :
    ¬ IsRegularTowerK T := fun hT => by
  obtain ⟨c, hc⟩ := hT w.a w.deriv_eq
  exact w.not_const c hc


end Support

section Span
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **Tc2 over `ConstSpan`.** `ℚ`-rows of a family: level 0 splits each `K`-coefficient row into
the coordinates of the row's own frame; level `k+1` recurses (`flatQK`). -/
def flatQS : (k : ℕ) → {m : ℕ} → (Fin m → LvlK K k) → List (Fin m → ℚ)
  | 0, _, v => ((coeffRows fun j => ((v j : LvlK K 0) : Frac K).1).2).flatMap fun row =>
      List.ofFn fun c : Fin (ConstSpan.width (List.ofFn row)) =>
        fun j => ConstSpan.frame (List.ofFn row) (row j) c
  | k + 1, _, v =>
      ((coeffRows fun j => ((v j : LvlK K (k + 1)) : Frac (LvlK K k)).1).2).flatMap (flatQS k)

/-- **Tc2 over `ConstSpan`.** `f` in the `ℚ`-span of `g` (`spanQK` over `flatQS`). -/
def spanQS {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) : Option (Fin m → ℚ) :=
  let rows := flatQS k (Fin.snoc g f)
  let A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray
  match Linear.solveArr rows.length m A b with
  | .inl x => some (Linear.Arr.toVec m x)
  | .inr _ => none

/-- **Tc3 over `ConstSpan`.** One step (`stepCheckK`). -/
def stepCheckS {k : ℕ} (T : TowerK K k) (s : StepK K k) : TowerCheckK (T.snoc s) :=
  stepFromS T s (spanQS T.w (stepTargetS T s))

/-- **Tc3 over `ConstSpan`. The tower check**, bottom-up (`checkTowerK`). -/
def checkTowerS : {n : ℕ} → (T : TowerK K n) → TowerCheckK T
  | 0, .base => .regular
  | _, .snoc T s =>
    match checkTowerS T with
    | .relation w => .relation (w.up s)
    | .failed => .failed
    | .regular => stepCheckS T s

/-- A row's frame vanishes at `0`. -/
theorem frame_zero (F : List K) : ConstSpan.frame F 0 = 0 := by
  have h := ConstSpan.frame_lin F (fun _ => 0)
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_smul] at h
  exact h

/-- **A rational combination of a row vanishes iff each coordinate of the row's frame does.** -/
theorem comb_eq_zero_iff_frame {m : ℕ} (r : Fin m → ℚ) (row : Fin m → K) :
    ∑ j, (r j : K) * row j = 0 ↔
      ∀ c : Fin (ConstSpan.width (List.ofFn row)),
        ∑ j, r j * ConstSpan.frame (List.ofFn row) (row j) c = 0 := by
  set F := List.ofFn row with hF
  have hlen : F.length = m := List.length_ofFn
  let c' : Fin F.length → ℚ := fun i => r (Fin.cast hlen i)
  have hget : ∀ i : Fin F.length, F.get i = row (Fin.cast hlen i) := fun i => by
    rw [List.get_ofFn]
  have hcomb : ∑ i, (c' i : K) * F.get i = ∑ j, (r j : K) * row j := by
    rw [← (finCongr hlen).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hget]; rfl
  have hlin := ConstSpan.frame_lin F c'
  rw [hcomb] at hlin
  have hsum : ∀ c, ∑ j, r j * ConstSpan.frame F (row j) c =
      ConstSpan.frame F (∑ j, (r j : K) * row j) c := fun c => by
    rw [hlin, Finset.sum_apply, ← (finCongr hlen).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hget]; rfl
  simp only [hsum]
  constructor
  · intro h c
    rw [h, frame_zero]
    rfl
  · intro h
    have h0 : ConstSpan.frame F (∑ i, (c' i : K) * F.get i) = 0 := by
      rw [hcomb]; exact funext h
    have := ConstSpan.frame_inj F c' h0
    rwa [hcomb] at this

/-- **K1 over `ConstSpan`.** The rows of `flatQS` are exactly the `ℚ`-relations of the family
(`flatQK_spec`, with `comb_eq_zero_iff_frame` at level 0). -/
theorem flatQS_spec (k : ℕ) {m : ℕ} (v : Fin m → LvlK K k) (r : Fin m → ℚ) :
    combQK r v = 0 ↔ ∀ row ∈ flatQS k v, ∑ j, r j * row j = 0 := by
  induction k with
  | zero =>
    have e : combQK r v = ∑ j, Frac.C ((r j : K)) * (show Frac K from v j) := by
      unfold combQK
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_ratCast]
      rfl
    rw [e]
    refine (coeffRows_comb_eq_zero_iff (fun j => (show Frac K from v j))
      (fun j => (r j : K))).trans ?_
    show _ ↔ ∀ row' ∈ ((coeffRows fun j => (show Frac K from v j).1).2).flatMap
      (fun row => List.ofFn fun c : Fin (ConstSpan.width (List.ofFn row)) =>
        fun j => ConstSpan.frame (List.ofFn row) (row j) c), _
    simp only [List.mem_flatMap, List.mem_ofFn]
    constructor
    · rintro H row' ⟨row, hrow, c, rfl⟩
      exact (comb_eq_zero_iff_frame r row).mp (H row hrow) c
    · intro H row hrow
      exact (comb_eq_zero_iff_frame r row).mpr fun c => H _ ⟨row, hrow, c, rfl⟩
  | succ k ih =>
    have e : combQK r v = ∑ j, Frac.C ((r j : LvlK K k)) *
        (show Frac (LvlK K k) from v j) := by
      unfold combQK
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_ratCast]
      rfl
    rw [e]
    refine (coeffRows_comb_eq_zero_iff (fun j => (show Frac (LvlK K k) from v j))
      (fun j => (r j : LvlK K k))).trans ?_
    show _ ↔ ∀ row' ∈ ((coeffRows fun j =>
      (show Frac (LvlK K k) from v j).1).2).flatMap (flatQS k), _
    simp only [List.mem_flatMap]
    constructor
    · rintro H row' ⟨row, hrow, hrow'⟩
      exact (ih row).mp (H row hrow) row' hrow'
    · intro H row hrow
      exact (ih row).mpr fun row' hrow' => H row' ⟨row, hrow, hrow'⟩

/-- **K2 over `ConstSpan`.** `spanQS` is exact, on every level. Proof: ADR 0006's
S5 (`spanQ_spec`) with `flatQS_spec` (K1). -/
theorem spanQS_spec {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) :
    (∀ r, spanQS g f = some r → combQK r g = f) ∧
    (spanQS g f = none → ∀ r : Fin m → ℚ, combQK r g ≠ f) := by
  set rows := flatQS k (Fin.snoc g f : Fin (m + 1) → LvlK K k) with hrows
  set A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray with hA
  set b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray with hb
  have hspan : spanQS g f = match Linear.solveArr rows.length m A b with
      | .inl x => some (Linear.Arr.toVec m x)
      | .inr _ => none := rfl
  have hM : Linear.Arr.toMatrix rows.length m A = fun i j => (rows.get i) j.castSucc := by
    funext i j
    simp [Linear.Arr.toMatrix, hA, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  have hbv : Linear.Arr.toVec rows.length b = fun i => (rows.get i) (Fin.last m) := by
    funext i
    simp [Linear.Arr.toVec, hb, Array.getD_eq_getD_getElem?, List.get_eq_getElem]
  have key : ∀ r : Fin m → ℚ, combQK r g = f ↔
      (Linear.Arr.toMatrix rows.length m A).mulVec r = Linear.Arr.toVec rows.length b := by
    intro r
    have h4 := flatQS_spec k (Fin.snoc g f : Fin (m + 1) → LvlK K k) (Fin.snoc r (-1))
    rw [combQK_snocS, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h4
    rw [h4, hM, hbv]
    constructor
    · intro H
      funext i
      have := H (rows.get i) (List.get_mem _ _)
      rw [Fin.sum_univ_castSucc] at this
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at this
      simp only [Matrix.mulVec, dotProduct]
      rw [show (∑ x, rows.get i x.castSucc * r x) = ∑ x, r x * rows.get i x.castSucc from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]
      linear_combination this
    · intro H row hrow
      rw [← hrows] at hrow
      obtain ⟨i, rfl⟩ := List.get_of_mem hrow
      have := congrFun H i
      simp only [Matrix.mulVec, dotProduct] at this
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [show (∑ x, rows.get i x.castSucc * r x) = ∑ x, r x * rows.get i x.castSucc from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _] at this
      linear_combination this
  have hsol := Linear.solveArr_eq rows.length m A b
  have hsp := Linear.solve_spec rows.length m (Linear.Arr.toMatrix rows.length m A)
    (Linear.Arr.toVec rows.length b)
  constructor
  · intro r hr
    rw [hspan] at hr
    cases hs : Linear.solveArr rows.length m A b with
    | inl x =>
      rw [hs] at hr hsol
      simp only [Option.some.injEq] at hr
      subst hr
      rw [Sum.map_inl] at hsol
      rw [← hsol] at hsp
      exact (key _).mpr hsp
    | inr y => rw [hs] at hr; exact absurd hr (by simp)
  · intro hn r hr
    rw [hspan] at hn
    cases hs : Linear.solveArr rows.length m A b with
    | inl x => rw [hs] at hn; exact absurd hn (by simp)
    | inr y =>
      rw [hs, Sum.map_inr] at hsol
      rw [← hsol] at hsp
      obtain ⟨hyA, hyb⟩ := hsp
      apply hyb
      rw [← (key r).mp hr, Matrix.dotProduct_mulVec, hyA, zero_dotProduct]

/-- **K4 over `K`, without `ConstCoords`.** Cor. 9.3.1 (i) over `K`. Proof: ADR 0006's S2
(`logDeriv_isDeriv_iff`) with K3. -/
theorem logDeriv_isDeriv_iffS {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) (u : LvlK K n) :
    (∃ v : LvlK K n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQK r T.w := by
  have hDθ : (fun i => T.D (T.theta i)) = T.w := funext fun i => TowerK.D_thetaS T i
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, c, hrc⟩ := StructureK.structure_radicalK_aux T hT 1 one_ne_zero v u
      (by rw [Int.cast_one, one_mul, hv])
    refine ⟨-r, ?_⟩
    have hD := congrArg T.D hrc
    rw [Derivation.map_add, D_combQKS, StructureK.D_cst] at hD
    rw [combQK_negS, ← hv, ← hDθ]
    linear_combination hD
  · rintro ⟨r, hr⟩
    refine ⟨combQK r T.theta, ?_⟩
    rw [D_combQKS, hDθ, hr]

/-- **K5 over `K`, without `ConstCoords`.** Cor. 9.3.1 (ii) over `K`. Proof: ADR 0006's S3
(`deriv_isLogDerivRadical_iff`) with K3. -/
theorem deriv_isLogDerivRadical_iffS {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (b : LvlK K n) :
    (letI : Differential (LvlK K n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQK r T.w := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hDθ : (fun i => T.D (T.theta i)) = T.w := funext fun i => TowerK.D_thetaS T i
  constructor
  · rintro ⟨m, v, hm, hv, hmv⟩
    obtain ⟨r, c, hrc⟩ := StructureK.structure_radicalK_aux T hT m hm b v hmv
    refine ⟨-r, ?_⟩
    have hD := congrArg T.D hrc
    rw [Derivation.map_add, D_combQKS, hDθ, StructureK.D_cst] at hD
    rw [combQK_negS]
    linear_combination hD
  · rintro ⟨r, hr⟩
    obtain ⟨hz, hlog⟩ := radProdK_denL_specS T r
    refine ⟨denL r, radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad,
      by exact_mod_cast (denL_pos r).ne', hz, ?_⟩
    show (((denL r : ℤ)) : LvlK K n) * T.D b = T.D _ / _
    rw [hlog, hr, Int.cast_natCast]

/-- **K6 over `ConstSpan`.** One step, over a regular tower: `regular` iff the
extended tower is regular, and never `failed`. Proof: ADR 0006's S6a (`stepCheck_spec`) with K2,
K4, K5 and Thms 5.1.1–5.1.2 over `K` (`snoc_log_iffK`, `snoc_exp_iffK`). -/
theorem stepCheckS_spec {k : ℕ} (T : TowerK K k) (hT : IsRegularTowerK T) (s : StepK K k) :
    (stepCheckS T s = .regular ↔ IsRegularTowerK (T.snoc s)) ∧ stepCheckS T s ≠ .failed := by
  have hspan := spanQS_spec T.w (stepTargetS T s)
  unfold stepCheckS
  cases hq : spanQS T.w (stepTargetS T s) with
  | none =>
    have hno := hspan.2 hq
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp [stepFromS]⟩
    cases s with
    | log u hu =>
      refine (IsRegularTowerK.snoc_log_iffK hT hu).mpr fun v hv => ?_
      obtain ⟨r, hr⟩ := (logDeriv_isDeriv_iffS T hT u).mp ⟨v, hv⟩
      exact hno r hr.symm
    | exp b =>
      refine (IsRegularTowerK.snoc_exp_iffK hT).mpr fun hrad => ?_
      obtain ⟨r, hr⟩ := (deriv_isLogDerivRadical_iffS T hT b).mp hrad
      exact hno r hr.symm
  | some r =>
    obtain ⟨w, hw⟩ := (stepFromK_relation_iffS T s r).mpr (hspan.1 r hq)
    rw [hw]
    exact ⟨⟨fun h => (nomatch h), fun h => absurd h (Risch.S2.TowerRelationK.not_isRegularTowerKS w)⟩, fun h => nomatch h⟩

/-- **K7 over `ConstSpan`.** The check answers `regular` exactly on regular
towers. Proof: ADR 0006's S6 (`checkTower_regular_iff`) with K6. -/
theorem checkTowerS_regular_iff {n : ℕ} (T : TowerK K n) :
    checkTowerS T = .regular ↔ IsRegularTowerK T := by
  induction T with
  | base => exact ⟨fun _ => IsRegularTowerK.base, fun _ => rfl⟩
  | snoc T s ih =>
    simp only [checkTowerS]
    cases hc : checkTowerS T with
    | regular => exact (stepCheckS_spec T (ih.mp hc) s).1
    | relation w =>
      exact ⟨fun h => (nomatch h), fun h => absurd (IsRegularTowerK.of_snoc h)
        (fun hT => by rw [ih.mpr hT] at hc; exact nomatch hc)⟩
    | failed =>
      exact ⟨fun h => (nomatch h), fun h => absurd (IsRegularTowerK.of_snoc h)
        (fun hT => by rw [ih.mpr hT] at hc; exact nomatch hc)⟩

/-- **The check over `ConstSpan` never fails** (`checkTower_ne_failed`): a regular prefix's step
is never `failed` (K6), and a relation or a failure below is passed up. -/
theorem checkTowerS_ne_failed {n : ℕ} (T : TowerK K n) : checkTowerS T ≠ .failed := by
  induction T with
  | base => exact fun h => nomatch h
  | snoc T s ih =>
    simp only [checkTowerS]
    cases hc : checkTowerS T with
    | regular => exact (stepCheckS_spec T ((checkTowerS_regular_iff T).mp hc) s).2
    | relation w => exact fun h => nomatch h
    | failed => exact absurd hc ih

/-! ## The check's `Sound` and `Total` fields, in their exact shapes -/

/-- **`Sound.check_relation` for `checkTowerS`.** -/
theorem checkTowerS_relation {n : ℕ} (T : TowerK K n) (w : TowerRelationK T)
    (_ : checkTowerS T = .relation w) : ¬ IsRegularTowerK T :=
  Risch.S2.TowerRelationK.not_isRegularTowerKS w

/-- **`Sound.check_regular` for `checkTowerS`.** -/
theorem checkTowerS_regular {n : ℕ} (T : TowerK K n) (h : checkTowerS T = .regular) :
    IsRegularTowerK T :=
  (checkTowerS_regular_iff T).mp h

end Span

end Risch.S2
