import Risch.Build.Expr
import Risch.Structure.Statements

/-!
# ADR 0008, S1: the formal models of exp/log structures

* **Exp/log structures from families** (`ofFamilies`): given `θ, ρ : Fin m → L` with `ρⱼ ≠ 0`,
  `ρⱼ′ = θⱼ′·ρⱼ`, and both `k ↦ Σ kⱼθⱼ` and `k ↦ ∏ ρⱼ^{kⱼ}` injective on `ℤᵐ`, the structure
  `A = ℤ-span θ`, `P = {∏ ρᵏ}`, `E(Σ kθ) = ∏ ρᵏ`, `Lg(∏ ρᵏ) = Σ kθ` satisfies the seven laws.
* **The tower model** (`towerExpLog`): on a regular tower, `θ = T.theta`, `ρ = T.rad`. Both maps
  are injective because the `wⱼ = θⱼ′` are ℚ-independent on a regular tower (`w_indep`, from
  ADR 0006's `stepCheck_spec`). This is the model of ADR 0008's `towerModel` (non-vacuity of Rep);
  the statement itself names the checker `repOf` and is proved with it (S2,
  `Risch/Build/Check.lean`).
* **`logTwo_not_forced`** (ADR 0008, signed off): the axioms do not force `log(2x) = log x`. The
  model is `ofFamilies` on `ℚ(x)(log x)(e⁰)` with `θ = (t₁, t₂)`, `ρ = (x, 2)`: `t₂` is a new
  constant playing `log 2`.
-/

universe u

namespace Risch.Build

open Risch
open scoped Differential

section Families

variable {L : Type u} [Field L] {m : ℕ}

/-- `Σ kⱼ θⱼ` with integer coefficients, in any field. -/
def zcomb (k : Fin m → ℤ) (θ : Fin m → L) : L := ∑ j, (k j : L) * θ j

/-- `∏ ρⱼ^{kⱼ}` with integer exponents, in any field. -/
def zprod (k : Fin m → ℤ) (ρ : Fin m → L) : L := ∏ j, ρ j ^ k j

theorem zcomb_add (k k' : Fin m → ℤ) (θ : Fin m → L) :
    zcomb (k + k') θ = zcomb k θ + zcomb k' θ := by
  simp only [zcomb, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem zcomb_zero (θ : Fin m → L) : zcomb 0 θ = 0 := by simp [zcomb]

theorem zcomb_sub (k k' : Fin m → ℤ) (θ : Fin m → L) :
    zcomb (k - k') θ = zcomb k θ - zcomb k' θ := by
  simp only [zcomb, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem zprod_ne_zero {ρ : Fin m → L} (hρ : ∀ j, ρ j ≠ 0) (k : Fin m → ℤ) : zprod k ρ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hρ j)

theorem zprod_add {ρ : Fin m → L} (hρ : ∀ j, ρ j ≠ 0) (k k' : Fin m → ℤ) :
    zprod (k + k') ρ = zprod k ρ * zprod k' ρ := by
  simp only [zprod, Pi.add_apply, zpow_add₀ (hρ _), Finset.prod_mul_distrib]

theorem zprod_zero (ρ : Fin m → L) : zprod 0 ρ = 1 := by simp [zprod]

variable [Differential L]

theorem deriv_zcomb (k : Fin m → ℤ) (θ : Fin m → L) :
    (zcomb k θ)′ = zcomb k fun j => (θ j)′ := by
  unfold zcomb
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

/-- The derivative law of a product: `(∏ ρᵏ)′ = (Σ kθ)′·∏ ρᵏ` when `ρⱼ′ = θⱼ′·ρⱼ`. -/
theorem deriv_zprod {θ ρ : Fin m → L} (hρ : ∀ j, ρ j ≠ 0) (hD : ∀ j, (ρ j)′ = (θ j)′ * ρ j)
    (k : Fin m → ℤ) : (zprod k ρ)′ = (zcomb k θ)′ * zprod k ρ := by
  rw [deriv_zcomb]
  unfold zprod zcomb
  have key : ∀ s : Finset (Fin m), (∏ j ∈ s, ρ j ^ k j)′ =
      (∑ j ∈ s, (k j : L) * (θ j)′) * ∏ j ∈ s, ρ j ^ k j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hpow : (ρ a ^ k a)′ = (k a : L) * (θ a)′ * ρ a ^ k a := by
        have := hρ a
        rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ (hρ a), smul_eq_mul, zsmul_eq_mul]
        field_simp
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, ih, hpow, smul_eq_mul,
        smul_eq_mul]
      ring
  exact key _

/-- `k ↦ Σ kθ` is injective if no nonzero `k` has `(Σ kθ)′ = 0`. -/
theorem zcomb_injective_of {θ : Fin m → L} (hw : ∀ k, (zcomb k θ)′ = 0 → k = 0) :
    Function.Injective (zcomb · θ) := by
  intro k k' h
  have := hw (k - k') (by simp only [zcomb_sub, h, sub_self, map_zero])
  exact sub_eq_zero.mp this

/-- `k ↦ ∏ ρᵏ` is injective under the same hypothesis (through the derivative law). -/
theorem zprod_injective_of {θ ρ : Fin m → L} (hρ : ∀ j, ρ j ≠ 0)
    (hD : ∀ j, (ρ j)′ = (θ j)′ * ρ j) (hw : ∀ k, (zcomb k θ)′ = 0 → k = 0) :
    Function.Injective (zprod · ρ) := by
  intro k k' h
  have h1 := deriv_zprod hρ hD k
  have h2 := deriv_zprod hρ hD k'
  simp only at h
  rw [h] at h1
  have h3 : (zcomb k θ)′ = (zcomb k' θ)′ :=
    mul_right_cancel₀ (zprod_ne_zero hρ k') (h1.symm.trans h2)
  exact sub_eq_zero.mp (hw (k - k') (by rw [zcomb_sub, map_sub, h3, sub_self]))

/-- The additive map `k ↦ Σ kθ`. -/
def zcombHom (θ : Fin m → L) : (Fin m → ℤ) →+ L where
  toFun k := zcomb k θ
  map_zero' := zcomb_zero θ
  map_add' k k' := zcomb_add k k' θ

omit [Differential L] in
theorem mem_range_zcombHom {θ : Fin m → L} {a : L} :
    a ∈ (zcombHom θ).range ↔ ∃ k, zcomb k θ = a := Iff.rfl

open Classical in
/-- **The exp/log structure of two families** (`A = ℤ-span θ`, `P = {∏ ρᵏ}`). -/
noncomputable def ofFamilies (θ ρ : Fin m → L) (hρ : ∀ j, ρ j ≠ 0)
    (hD : ∀ j, (ρ j)′ = (θ j)′ * ρ j) (hθi : Function.Injective (zcomb · θ))
    (hρi : Function.Injective (zprod · ρ)) : ExpLog L where
  A := (zcombHom θ).range
  P := Set.range (zprod · ρ)
  E a := if h : ∃ k, zcomb k θ = a then zprod h.choose ρ else 1
  Lg p := if h : ∃ k, zprod k ρ = p then zcomb h.choose θ else 0
  P_ne_zero := by rintro p ⟨k, rfl⟩; exact zprod_ne_zero hρ k
  E_mem := by
    intro a ha
    obtain ⟨k, rfl⟩ := mem_range_zcombHom.mp ha
    have h : ∃ k', zcomb k' θ = zcomb k θ := ⟨k, rfl⟩
    simp only [dif_pos h]
    exact ⟨_, rfl⟩
  Lg_mem := by
    rintro p ⟨k, rfl⟩
    have h : ∃ k', zprod k' ρ = zprod k ρ := ⟨k, rfl⟩
    simp only [dif_pos h]
    exact ⟨_, rfl⟩
  E_add := by
    intro a ha b hb
    obtain ⟨k, rfl⟩ := mem_range_zcombHom.mp ha
    obtain ⟨k', rfl⟩ := mem_range_zcombHom.mp hb
    have ha : ∃ j, zcomb j θ = zcomb k θ := ⟨k, rfl⟩
    have hb : ∃ j, zcomb j θ = zcomb k' θ := ⟨k', rfl⟩
    have hab : ∃ j, zcomb j θ = zcomb k θ + zcomb k' θ := ⟨k + k', zcomb_add k k' θ⟩
    simp only [dif_pos ha, dif_pos hb, dif_pos hab]
    rw [hθi ha.choose_spec, hθi hb.choose_spec,
      hθi (hab.choose_spec.trans (zcomb_add k k' θ).symm), zprod_add hρ]
  E_Lg := by
    rintro p ⟨k, rfl⟩
    have h : ∃ j, zprod j ρ = zprod k ρ := ⟨k, rfl⟩
    have h2 : ∃ j, zcomb j θ = zcomb h.choose θ := ⟨_, rfl⟩
    simp only [dif_pos h, dif_pos h2]
    rw [hθi h2.choose_spec]
    exact h.choose_spec
  Lg_E := by
    intro a ha
    obtain ⟨k, rfl⟩ := mem_range_zcombHom.mp ha
    have h : ∃ j, zcomb j θ = zcomb k θ := ⟨k, rfl⟩
    have h2 : ∃ j, zprod j ρ = zprod h.choose ρ := ⟨_, rfl⟩
    simp only [dif_pos h, dif_pos h2]
    rw [hρi h2.choose_spec]
    exact h.choose_spec
  deriv_E := by
    intro a ha
    obtain ⟨k, rfl⟩ := mem_range_zcombHom.mp ha
    have h : ∃ j, zcomb j θ = zcomb k θ := ⟨k, rfl⟩
    simp only [dif_pos h]
    rw [deriv_zprod hρ hD, hθi h.choose_spec]

section OfFamilies

variable {θ ρ : Fin m → L} {hρ : ∀ j, ρ j ≠ 0} {hD : ∀ j, (ρ j)′ = (θ j)′ * ρ j}
  {hθi : Function.Injective (zcomb · θ)} {hρi : Function.Injective (zprod · ρ)}

theorem ofFamilies_mem_A (k : Fin m → ℤ) : zcomb k θ ∈ (ofFamilies θ ρ hρ hD hθi hρi).A :=
  ⟨k, rfl⟩

theorem ofFamilies_mem_P (k : Fin m → ℤ) : zprod k ρ ∈ (ofFamilies θ ρ hρ hD hθi hρi).P :=
  ⟨k, rfl⟩

theorem ofFamilies_E (k : Fin m → ℤ) : (ofFamilies θ ρ hρ hD hθi hρi).E (zcomb k θ) = zprod k ρ := by
  have h : ∃ j, zcomb j θ = zcomb k θ := ⟨k, rfl⟩
  simp only [ofFamilies, dif_pos h]
  rw [hθi h.choose_spec]

theorem ofFamilies_Lg (k : Fin m → ℤ) :
    (ofFamilies θ ρ hρ hD hθi hρi).Lg (zprod k ρ) = zcomb k θ := by
  have h : ∃ j, zprod j ρ = zprod k ρ := ⟨k, rfl⟩
  simp only [ofFamilies, dif_pos h]
  rw [hρi h.choose_spec]

end OfFamilies

end Families

/-! ## The tower model -/

section TowerModel

/-- `(T.snoc s).w` at the new index is the step's target, lifted. -/
theorem Tower.w_last {n : ℕ} (T : Tower n) (s : Step n) :
    (T.snoc s).w (Fin.last n) = Lvl.up (stepTarget T s) := by
  cases s <;> simp [Tower.w, stepTarget]

theorem Tower.w_castSucc {n : ℕ} (T : Tower n) (s : Step n) (i : Fin n) :
    (T.snoc s).w i.castSucc = Lvl.up (T.w i) := by
  cases s <;> simp [Tower.w]

/-- On a regular `T.snoc s`, the step's target is not a ℚ-combination of the `wᵢ` below. -/
theorem stepTarget_not_mem_span {n : ℕ} (T : Tower n) (s : Step n)
    (hT : IsRegularTower (T.snoc s)) (r : Fin n → ℚ) : combQ r T.w ≠ stepTarget T s := by
  intro hr
  have hs := (stepCheck_spec T (IsRegularTower.of_snoc hT) s).1.mpr hT
  unfold stepCheck at hs
  cases hq : spanQ T.w (stepTarget T s) with
  | none => exact (spanQ_spec T.w (stepTarget T s)).2 hq r hr
  | some r' =>
    obtain ⟨w, hw⟩ := (stepFrom_relation_iff T s r').mpr ((spanQ_spec T.w _).1 r' hq)
    rw [hq, hw] at hs
    exact nomatch hs

/-- **The `wᵢ` are ℚ-independent on a regular tower** (Bronstein's Thm 9.3.1 in the form ADR
0006's `checkTower` decides). -/
theorem w_indep {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (r : Fin n → ℚ)
    (h : combQ r T.w = 0) : r = 0 := by
  induction T with
  | base => funext i; exact i.elim0
  | @snoc k T s ih =>
    have hsplit : combQ r (Tower.w (T.snoc s)) = Lvl.up (combQ (fun i => r i.castSucc) (Tower.w T) +
        (r (Fin.last k) : Lvl k) * stepTarget T s) := by
      unfold combQ
      rw [Fin.sum_univ_castSucc]
      simp only [Tower.w_castSucc, Tower.w_last, map_add, map_sum, map_mul, map_ratCast]
    rw [hsplit, ← map_zero (Lvl.up (n := k))] at h
    have h' := Lvl.up_injective h
    have hlast : r (Fin.last _) = 0 := by
      by_contra hne
      apply stepTarget_not_mem_span T s hT (fun i => -r i.castSucc / r (Fin.last _))
      have hc : ((r (Fin.last k) : ℚ) : Lvl k) ≠ 0 := by exact_mod_cast hne
      have e1 : combQ (fun i => -r i.castSucc / r (Fin.last k)) (Tower.w T) =
          -(combQ (fun i => r i.castSucc) (Tower.w T)) / (r (Fin.last k) : Lvl k) := by
        unfold combQ
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [e1, eq_comm, eq_div_iff hc]
      linear_combination h'
    have hrest : (fun i : Fin k => r i.castSucc) = 0 := by
      refine ih (IsRegularTower.of_snoc hT) _ ?_
      rw [hlast, Rat.cast_zero, zero_mul, add_zero] at h'
      exact h'
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun hrest j

section
variable {n : ℕ} (T : Tower n)

/-- `(Σ kθ)′ = Σ k w` on a tower. -/
theorem D_zcomb_theta (k : Fin n → ℤ) :
    T.D (zcomb k T.theta) = combQ (fun j => (k j : ℚ)) T.w := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  change (zcomb k T.theta)′ = _
  rw [deriv_zcomb]
  unfold zcomb combQ
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.cast_intCast]
  exact congrArg _ (Tower.D_theta T j)

/-- On a regular tower, `(Σ kθ)′ = 0` forces `k = 0`. -/
theorem zcomb_theta_hw (hT : IsRegularTower T) (k : Fin n → ℤ)
    (h : T.D (zcomb k T.theta) = 0) : k = 0 := by
  rw [D_zcomb_theta] at h
  have := w_indep T hT _ h
  funext j
  have hj : ((k j : ℤ) : ℚ) = 0 := congrFun this j
  exact_mod_cast hj

theorem rad_hD (j : Fin n) : T.D (T.rad j) = T.D (T.theta j) * T.rad j := by
  rw [Tower.D_theta]; exact (Tower.rad_spec T j).2

end

/-- **The tower model** (ADR 0008's `towerModel`, S1): on a regular tower, the exp/log structure
`A = ℤ-span θ`, `P = {∏ ρᵏ}`, `E(Σ kθ) = ∏ ρᵏ`, for the tower's own derivation. -/
noncomputable def towerExpLog {n : ℕ} (T : Tower n) (hT : IsRegularTower T) :
    @ExpLog (Lvl n) _ ⟨T.D⟩ :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  ofFamilies T.theta T.rad (fun j => (Tower.rad_spec T j).1) (rad_hD T)
    (zcomb_injective_of (zcomb_theta_hw T hT))
    (zprod_injective_of (fun j => (Tower.rad_spec T j).1) (rad_hD T) (zcomb_theta_hw T hT))

end TowerModel

/-! ## `logTwo_not_forced` -/

section LogTwo

/-- `ℚ(x)(log x)(e⁰)`: `t₂` is a new constant. -/
def towerLogTwo : Tower 2 :=
  (Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0))).snoc (.exp 0)

/-- `θ = (t₁, t₂)`. -/
def thetaLogTwo : Fin 2 → Lvl 2 := ![Lvl.up (Lvl.t 0), Lvl.t 1]

/-- `ρ = (x, 2)`. -/
def rhoLogTwo : Fin 2 → Lvl 2 := ![Lvl.x 2, 2]

theorem towerLogTwo_D_x : towerLogTwo.D (Lvl.x 2) = 1 := by
  simp [towerLogTwo, Lvl.x_succ, Tower.D_up]

theorem towerLogTwo_D_t1 : towerLogTwo.D (Lvl.up (Lvl.t 0)) = 1 / Lvl.x 2 := by
  simp [towerLogTwo, Lvl.x_succ, Tower.D_up, Tower.D_log_t]

theorem towerLogTwo_D_t2 : towerLogTwo.D (Lvl.t 1) = 0 := by
  simp [towerLogTwo, Tower.D_exp_t]

theorem logTwo_hρ (j : Fin 2) : rhoLogTwo j ≠ 0 := by
  fin_cases j
  · exact Lvl.x_ne_zero 2
  · exact two_ne_zero

theorem logTwo_hD (j : Fin 2) :
    towerLogTwo.D (rhoLogTwo j) = towerLogTwo.D (thetaLogTwo j) * rhoLogTwo j := by
  fin_cases j
  · simp only [rhoLogTwo, thetaLogTwo, Fin.zero_eta, Matrix.cons_val_zero]
    rw [towerLogTwo_D_x, towerLogTwo_D_t1, one_div, inv_mul_cancel₀ (Lvl.x_ne_zero 2)]
  · simp only [rhoLogTwo, thetaLogTwo, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [towerLogTwo_D_t2, zero_mul, show (2 : Lvl 2) = ((2 : ℕ) : Lvl 2) by norm_num]
    exact Derivation.map_natCast _ 2

theorem zcomb_logTwo (k : Fin 2 → ℤ) :
    zcomb k thetaLogTwo = (k 0 : Lvl 2) * Lvl.up (Lvl.t 0) + (k 1 : Lvl 2) * Lvl.t 1 := by
  simp [zcomb, Fin.sum_univ_two, thetaLogTwo]

theorem towerLogTwo_D_zmul (z : ℤ) (a : Lvl 2) :
    towerLogTwo.D ((z : Lvl 2) * a) = (z : Lvl 2) * towerLogTwo.D a := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

/-- The first coefficient is read off the derivative: `(Σ kθ)′ = k₀/x`. -/
theorem towerLogTwo_D_zcomb (k : Fin 2 → ℤ) :
    towerLogTwo.D (zcomb k thetaLogTwo) = (k 0 : Lvl 2) * (1 / Lvl.x 2) := by
  rw [zcomb_logTwo, map_add, towerLogTwo_D_zmul, towerLogTwo_D_zmul, towerLogTwo_D_t1,
    towerLogTwo_D_t2, mul_zero, add_zero]

theorem logTwo_coeff0 {k k' : Fin 2 → ℤ}
    (h : towerLogTwo.D (zcomb k thetaLogTwo) = towerLogTwo.D (zcomb k' thetaLogTwo)) :
    k 0 = k' 0 := by
  rw [towerLogTwo_D_zcomb, towerLogTwo_D_zcomb] at h
  have hx : (1 / Lvl.x 2) ≠ 0 := one_div_ne_zero (Lvl.x_ne_zero 2)
  have : (k 0 : Lvl 2) = k' 0 := mul_right_cancel₀ hx h
  exact_mod_cast this

theorem logTwo_θinj : Function.Injective (zcomb · thetaLogTwo) := by
  intro k k' h
  simp only at h
  have h0 := logTwo_coeff0 (congrArg towerLogTwo.D h)
  rw [zcomb_logTwo, zcomb_logTwo, h0, add_right_inj] at h
  have h1 : k 1 = k' 1 := by
    have : (k 1 : Lvl 2) = k' 1 := mul_right_cancel₀ (Lvl.t_ne_zero 1) h
    exact_mod_cast this
  funext j
  fin_cases j
  · exact h0
  · exact h1

theorem zprod_logTwo (k : Fin 2 → ℤ) :
    zprod k rhoLogTwo = Lvl.x 2 ^ k 0 * (((2 : ℚ) ^ k 1 : ℚ) : Lvl 2) := by
  unfold zprod
  rw [Fin.prod_univ_two]
  simp [rhoLogTwo]

theorem logTwo_ρinj : Function.Injective (zprod · rhoLogTwo) := by
  let _ : Differential (Lvl 2) := ⟨towerLogTwo.D⟩
  intro k k' h
  simp only at h
  have h1 := deriv_zprod (θ := thetaLogTwo) logTwo_hρ logTwo_hD k
  have h2 := deriv_zprod (θ := thetaLogTwo) logTwo_hρ logTwo_hD k'
  rw [h] at h1
  have h3 : (zcomb k thetaLogTwo)′ = (zcomb k' thetaLogTwo)′ :=
    mul_right_cancel₀ (zprod_ne_zero logTwo_hρ k') (h1.symm.trans h2)
  have h0 := logTwo_coeff0 h3
  rw [zprod_logTwo, zprod_logTwo, h0] at h
  have h4 := mul_left_cancel₀ (zpow_ne_zero _ (Lvl.x_ne_zero 2)) h
  have h5 : (2 : ℚ) ^ k 1 = (2 : ℚ) ^ k' 1 := Rat.cast_injective h4
  have h1' : k 1 = k' 1 := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h5
  funext j
  fin_cases j
  · exact h0
  · exact h1'

/-- **ADR 0008 (signed off; S1).** The axioms do not force `log(2x) = log x`: an exp/log structure
on `ℚ(x)(log x)(e⁰)` (`θ = (t₁, t₂)`, `ρ = (x, 2)`, so `Lg 2 = t₂`) has `log(2x)` and `log x`
defined with different values. -/
theorem logTwo_not_forced :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : CharZero L) (S : ExpLog L) (X : L),
      X′ = 1 ∧ (Expr.log (.mul (.rat 2) .x)).Defined S X ∧ (Expr.log .x).Defined S X ∧
      (Expr.log (.mul (.rat 2) .x)).eval S X ≠ (Expr.log .x).eval S X := by
  let _ : Differential (Lvl 2) := ⟨towerLogTwo.D⟩
  let S : ExpLog (Lvl 2) := ofFamilies thetaLogTwo rhoLogTwo logTwo_hρ logTwo_hD logTwo_θinj
    logTwo_ρinj
  have h2x : ((2 : ℚ) : Lvl 2) * Lvl.x 2 = zprod ![1, 1] rhoLogTwo := by
    rw [zprod_logTwo]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one]
    push_cast
    ring
  have hx : Lvl.x 2 = zprod ![1, 0] rhoLogTwo := by
    rw [zprod_logTwo]
    simp
  refine ⟨Lvl 2, inferInstance, inferInstance, inferInstance, S, Lvl.x 2, towerLogTwo_D_x,
    ⟨⟨⟨trivial, trivial⟩, ?_⟩, ⟨trivial, ?_⟩, ?_⟩⟩
  · simp only [Expr.eval]; rw [h2x]; exact ofFamilies_mem_P _
  · simp only [Expr.eval]; rw [hx]; exact ofFamilies_mem_P _
  · simp only [Expr.eval]
    rw [h2x, hx]
    have hL : ∀ k, S.Lg (zprod k rhoLogTwo) = zcomb k thetaLogTwo := fun k => ofFamilies_Lg k
    rw [hL, hL, zcomb_logTwo, zcomb_logTwo]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero, one_mul,
      zero_mul, add_zero, ne_eq, add_eq_left]
    exact Lvl.t_ne_zero 1

end LogTwo

end Risch.Build
