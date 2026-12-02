import Risch.StructureK.RegularIffK
import Risch.StructureK.CCBridgeK

/-!
# ADR 0018's signed-off statements K1–K7 (the structure theorems and the tower check over `K`)

K1, K2 and K4–K7 port ADR 0006's S4, S5, S2, S3, S6a and S6 (`Risch/Structure/Statements.lean`)
from `Lvl` to `LvlK K`; K1's level 0 also splits each `K`-coefficient into its `ℚ`-coordinates
(`ConstCoords`). K3 is proved through ADR 0007's `cc_tower` on the tower's own field
(`Risch/StructureK/CCBridgeK.lean`), not by ADR 0006's `ℚ`-only descent.
-/

set_option linter.unusedSectionVars false

namespace Risch
open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-! ## Support (not signed off): ports of ADR 0006's lemmas over `K` -/

omit [ConstCoords K] in
/-- `wᵢ` is the derivative of `θᵢ` (S0a over `K`). -/
theorem TowerK.D_theta {n : ℕ} (T : TowerK K n) (i : Fin n) : T.D (T.theta i) = T.w i := by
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

omit [ConstCoords K] in
/-- `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0` (S0b over `K`). -/
theorem TowerK.rad_spec {n : ℕ} (T : TowerK K n) (i : Fin n) :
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

omit [ConstCoords K] in
/-- `combQK` of a family with one more member. -/
theorem combQK_snoc {k m : ℕ} (r : Fin m → ℚ) (c : ℚ) (g : Fin m → LvlK K k) (f : LvlK K k) :
    combQK (Fin.snoc r c : Fin (m + 1) → ℚ) (Fin.snoc g f : Fin (m + 1) → LvlK K k) =
      combQK r g + (c : LvlK K k) * f := by
  unfold combQK
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

omit [ConstCoords K] in
/-- Rational coefficients are constants. -/
theorem D_combQK {n m : ℕ} (T : TowerK K n) (r : Fin m → ℚ) (g : Fin m → LvlK K n) :
    T.D (combQK r g) = combQK r (fun i => T.D (g i)) := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  unfold combQK
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show T.D ((r j : ℚ) : LvlK K n) = 0 from Run.deriv_ratCast (L := LvlK K n) _, mul_zero,
    add_zero]

omit [ConstCoords K] in
theorem combQK_neg {n m : ℕ} (r : Fin m → ℚ) (g : Fin m → LvlK K n) :
    combQK (-r) g = -combQK r g := by
  unfold combQK
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, Rat.cast_neg, neg_mul]

omit [ConstCoords K] in
/-- The radical `∏ ρⱼ^{eⱼ}` is nonzero, with logarithmic derivative `Σ eⱼ·ρⱼ′/ρⱼ`. -/
theorem logDeriv_radProdK {n m : ℕ} (T : TowerK K n) (e : Fin m → ℤ) (ρ : Fin m → LvlK K n)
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

omit [ConstCoords K] in
/-- The exp step's radical: `z = ∏ ρⱼ^{N·rⱼ}` is nonzero and `z′/z = N·Σ rⱼwⱼ`. -/
theorem radProdK_denL_spec {n : ℕ} (T : TowerK K n) (r : Fin n → ℚ) :
    radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad ≠ 0 ∧
      T.D (radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad) /
        radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad =
          (denL r : LvlK K n) * combQK r T.w := by
  have hρ : ∀ i, T.rad i ≠ 0 := fun i => (TowerK.rad_spec T i).1
  obtain ⟨hz, hlog⟩ := logDeriv_radProdK T (fun j => ((denL r : ℚ) * r j).num) T.rad hρ
  refine ⟨hz, ?_⟩
  rw [hlog]
  unfold combQK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : T.D (T.rad j) / T.rad j = T.w j := by
    rw [(TowerK.rad_spec T j).2, mul_div_cancel_right₀ _ (hρ j)]
  rw [hw, show ((((denL r : ℚ) * r j).num : ℤ) : LvlK K n) =
      (((denL r : ℚ) * r j : ℚ) : LvlK K n) from by
    rw [← Rat.cast_intCast, denL_mul_num]]
  push_cast
  ring

/-- The step logic accepts exactly correct span witnesses (S6c over `K`). -/
theorem stepFromK_relation_iff {k : ℕ} (T : TowerK K k) (s : StepK K k) (r : Fin k → ℚ) :
    (∃ w, stepFromK T s (some r) = .relation w) ↔ combQK r T.w = stepTargetK T s := by
  have hDθ : T.D (combQK r T.theta) = combQK r T.w := by
    rw [D_combQK]
    exact congrArg (combQK r) (funext fun i => TowerK.D_theta T i)
  cases s with
  | log u hu =>
    simp only [stepFromK, stepTargetK]
    split_ifs with h
    · exact ⟨fun _ => hDθ ▸ h, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨w, hw⟩ => (nomatch hw), fun h2 => absurd (hDθ.trans h2) h⟩
  | exp b =>
    obtain ⟨hz, hlog⟩ := radProdK_denL_spec T r
    have hN : (denL r : LvlK K k) ≠ 0 := Nat.cast_ne_zero.mpr (denL_pos r).ne'
    simp only [stepFromK, stepTargetK]
    split_ifs with h
    · refine ⟨fun _ => ?_, fun _ => ⟨_, rfl⟩⟩
      rw [hlog, Int.cast_natCast] at h
      exact (mul_left_cancel₀ hN h).symm
    · refine ⟨fun ⟨_, hw⟩ => hw.elim, fun h2 => absurd ?_ h⟩
      rw [hlog, Int.cast_natCast, h2]

/-- A new constant refutes regularity. -/
theorem TowerRelationK.not_isRegularTowerK {n : ℕ} {T : TowerK K n} (w : TowerRelationK T) :
    ¬ IsRegularTowerK T := fun hT => by
  obtain ⟨c, hc⟩ := hT w.a w.deriv_eq
  exact w.not_const c hc

/-- `ℚ`-coordinates of a rational combination in `K`. -/
theorem coords_comb {m : ℕ} (r : Fin m → ℚ) (row : Fin m → K) :
    ConstCoords.coords (∑ j, (r j : K) * row j) = ∑ j, r j • ConstCoords.coords (row j) := by
  have h0 : ConstCoords.coords (0 : K) = 0 := by
    have := ConstCoords.coords_add (0 : K) 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  let φ : K →+ (Fin (ConstCoords.dim K) → ℚ) :=
    { toFun := ConstCoords.coords
      map_zero' := h0
      map_add' := ConstCoords.coords_add }
  change φ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ConstCoords.coords_ratMul (r j) (row j)

/-- A rational combination in `K` vanishes iff each of its `ℚ`-coordinates does. -/
theorem comb_eq_zero_iff_coords {m : ℕ} (r : Fin m → ℚ) (row : Fin m → K) :
    ∑ j, (r j : K) * row j = 0 ↔
      ∀ c : Fin (ConstCoords.dim K), ∑ j, r j * ConstCoords.coords (row j) c = 0 := by
  have h0 : ConstCoords.coords (0 : K) = 0 := by
    have := ConstCoords.coords_add (0 : K) 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have e : ∀ c, ∑ j, r j * ConstCoords.coords (row j) c =
      ConstCoords.coords (∑ j, (r j : K) * row j) c := fun c => by
    rw [coords_comb, Finset.sum_apply]
    rfl
  simp only [e]
  constructor
  · intro h c
    rw [h, h0]
    rfl
  · intro h
    exact ConstCoords.coords_eq_zero _ (funext h)

/-! ## The statements -/

/-- **K1 (ADR 0018, signed off 2026-11-11).** The rows of `flatQK` are exactly the ℚ-relations of
the family. Proof: as ADR 0006's S4 (`flatQ_spec`), with level 0 split into `ℚ`-coordinates
(`comb_eq_zero_iff_coords`: `ConstCoords` is `ℚ`-linear and injective). -/
theorem flatQK_spec (k : ℕ) {m : ℕ} (v : Fin m → LvlK K k) (r : Fin m → ℚ) :
    combQK r v = 0 ↔ ∀ row ∈ flatQK k v, ∑ j, r j * row j = 0 := by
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
      (fun row => List.ofFn fun c : Fin (ConstCoords.dim K) =>
        fun j => ConstCoords.coords (row j) c), _
    simp only [List.mem_flatMap, List.mem_ofFn]
    constructor
    · rintro H row' ⟨row, hrow, c, rfl⟩
      exact (comb_eq_zero_iff_coords r row).mp (H row hrow) c
    · intro H row hrow
      exact (comb_eq_zero_iff_coords r row).mpr fun c => H _ ⟨row, hrow, c, rfl⟩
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
      (show Frac (LvlK K k) from v j).1).2).flatMap (flatQK k), _
    simp only [List.mem_flatMap]
    constructor
    · rintro H row' ⟨row, hrow, hrow'⟩
      exact (ih row).mp (H row hrow) row' hrow'
    · intro H row hrow
      exact (ih row).mpr fun row' hrow' => H row' ⟨row, hrow, hrow'⟩

/-- **K2 (ADR 0018, signed off 2026-11-11).** `spanQK` is exact, on every level. Proof: ADR 0006's
S5 (`spanQ_spec`) with `flatQK_spec` (K1). -/
theorem spanQK_spec {k m : ℕ} (g : Fin m → LvlK K k) (f : LvlK K k) :
    (∀ r, spanQK g f = some r → combQK r g = f) ∧
    (spanQK g f = none → ∀ r : Fin m → ℚ, combQK r g ≠ f) := by
  set rows := flatQK k (Fin.snoc g f : Fin (m + 1) → LvlK K k) with hrows
  set A : Array (Array ℚ) :=
    (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray with hA
  set b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray with hb
  have hspan : spanQK g f = match Linear.solveArr rows.length m A b with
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
    have h4 := flatQK_spec k (Fin.snoc g f : Fin (m + 1) → LvlK K k) (Fin.snoc r (-1))
    rw [combQK_snoc, Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h4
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

/-- **K3 (ADR 0018, signed off 2026-11-11).** Thm 9.3.1 (radical form) over `K`. Proof: ADR 0007's
`cc_tower` on the tower's own field, with `C = K`, `γ = (1)`, `U = (u)` and `N·v`, then divided
by `N`; `u = 0` separately (`N·Dv = 0`, so `v ∈ K` by regularity, `r = 0`). See
`Risch/StructureK/CCBridgeK.lean` (`StructureK.structure_radicalK_aux`). -/
theorem structure_radicalK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) (N : ℤ)
    (hN : N ≠ 0) (v u : LvlK K n) (h : (N : LvlK K n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (c : K), v + combQK r T.theta = LvlK.cst n c := by
  exact StructureK.structure_radicalK_aux T hT N hN v u h

/-- **K4 (ADR 0018, signed off 2026-11-11).** Cor. 9.3.1 (i) over `K`. Proof: ADR 0006's S2
(`logDeriv_isDeriv_iff`) with K3. -/
theorem logDeriv_isDeriv_iffK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T) (u : LvlK K n) :
    (∃ v : LvlK K n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQK r T.w := by
  have hDθ : (fun i => T.D (T.theta i)) = T.w := funext fun i => TowerK.D_theta T i
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, c, hrc⟩ := structure_radicalK T hT 1 one_ne_zero v u
      (by rw [Int.cast_one, one_mul, hv])
    refine ⟨-r, ?_⟩
    have hD := congrArg T.D hrc
    rw [Derivation.map_add, D_combQK, StructureK.D_cst] at hD
    rw [combQK_neg, ← hv, ← hDθ]
    linear_combination hD
  · rintro ⟨r, hr⟩
    refine ⟨combQK r T.theta, ?_⟩
    rw [D_combQK, hDθ, hr]

/-- **K5 (ADR 0018, signed off 2026-11-11).** Cor. 9.3.1 (ii) over `K`. Proof: ADR 0006's S3
(`deriv_isLogDerivRadical_iff`) with K3. -/
theorem deriv_isLogDerivRadical_iffK {n : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (b : LvlK K n) :
    (letI : Differential (LvlK K n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQK r T.w := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hDθ : (fun i => T.D (T.theta i)) = T.w := funext fun i => TowerK.D_theta T i
  constructor
  · rintro ⟨m, v, hm, hv, hmv⟩
    obtain ⟨r, c, hrc⟩ := structure_radicalK T hT m hm b v hmv
    refine ⟨-r, ?_⟩
    have hD := congrArg T.D hrc
    rw [Derivation.map_add, D_combQK, hDθ, StructureK.D_cst] at hD
    rw [combQK_neg]
    linear_combination hD
  · rintro ⟨r, hr⟩
    obtain ⟨hz, hlog⟩ := radProdK_denL_spec T r
    refine ⟨denL r, radProdK (fun j => ((denL r : ℚ) * r j).num) T.rad,
      by exact_mod_cast (denL_pos r).ne', hz, ?_⟩
    show (((denL r : ℤ)) : LvlK K n) * T.D b = T.D _ / _
    rw [hlog, hr, Int.cast_natCast]

/-- **K6 (ADR 0018, signed off 2026-11-11).** One step, over a regular tower: `regular` iff the
extended tower is regular, and never `failed`. Proof: ADR 0006's S6a (`stepCheck_spec`) with K2,
K4, K5 and Thms 5.1.1–5.1.2 over `K` (`snoc_log_iffK`, `snoc_exp_iffK`). -/
theorem stepCheckK_spec {k : ℕ} (T : TowerK K k) (hT : IsRegularTowerK T) (s : StepK K k) :
    (stepCheckK T s = .regular ↔ IsRegularTowerK (T.snoc s)) ∧ stepCheckK T s ≠ .failed := by
  have hspan := spanQK_spec T.w (stepTargetK T s)
  unfold stepCheckK
  cases hq : spanQK T.w (stepTargetK T s) with
  | none =>
    have hno := hspan.2 hq
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp [stepFromK]⟩
    cases s with
    | log u hu =>
      refine (IsRegularTowerK.snoc_log_iffK hT hu).mpr fun v hv => ?_
      obtain ⟨r, hr⟩ := (logDeriv_isDeriv_iffK T hT u).mp ⟨v, hv⟩
      exact hno r hr.symm
    | exp b =>
      refine (IsRegularTowerK.snoc_exp_iffK hT).mpr fun hrad => ?_
      obtain ⟨r, hr⟩ := (deriv_isLogDerivRadical_iffK T hT b).mp hrad
      exact hno r hr.symm
  | some r =>
    obtain ⟨w, hw⟩ := (stepFromK_relation_iff T s r).mpr (hspan.1 r hq)
    rw [hw]
    exact ⟨⟨fun h => (nomatch h), fun h => absurd h w.not_isRegularTowerK⟩, fun h => nomatch h⟩

/-- **K7 (ADR 0018, signed off 2026-11-11).** The check answers `regular` exactly on regular
towers. Proof: ADR 0006's S6 (`checkTower_regular_iff`) with K6. -/
theorem checkTowerK_regular_iff {n : ℕ} (T : TowerK K n) :
    checkTowerK T = .regular ↔ IsRegularTowerK T := by
  induction T with
  | base => exact ⟨fun _ => IsRegularTowerK.base, fun _ => rfl⟩
  | snoc T s ih =>
    simp only [checkTowerK]
    cases hc : checkTowerK T with
    | regular => exact (stepCheckK_spec T (ih.mp hc) s).1
    | relation w =>
      exact ⟨fun h => (nomatch h), fun h => absurd (IsRegularTowerK.of_snoc h)
        (fun hT => by rw [ih.mpr hT] at hc; exact nomatch hc)⟩
    | failed =>
      exact ⟨fun h => (nomatch h), fun h => absurd (IsRegularTowerK.of_snoc h)
        (fun hT => by rw [ih.mpr hT] at hc; exact nomatch hc)⟩

end Risch
