import Risch.StructureK.Statements

/-!
# ADR 0051 S2b-P2: the algebra of the witness lemma

`lift0 n` embeds level `0` (`K(x)`) in level `n`. If every exp step's argument lies in level `0`
(`ExpArgsL0`) and `Σ rⱼ θⱼ` lies in level `0`, then `rⱼ = 0` for every log step `j`: a log step's
`θ` is its generator `t`, transcendental over the level below.
-/

namespace Risch.S2b

open Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Level `0` inside level `n`. -/
def lift0 : (n : ℕ) → LvlK K 0 →+* LvlK K n
  | 0 => RingHom.id _
  | n + 1 => LvlK.up.comp (lift0 n)

/-- An element of level `n` from level `0`. -/
def InL0 {n : ℕ} (v : LvlK K n) : Prop := ∃ a, lift0 n a = v

theorem InL0.up {n : ℕ} {v : LvlK K n} (h : InL0 v) : InL0 (LvlK.up v) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨a, rfl⟩

theorem inL0_up_iff {n : ℕ} {v : LvlK K n} : InL0 (LvlK.up v) ↔ InL0 v := by
  refine ⟨fun ⟨a, ha⟩ => ⟨a, LvlK.up_injective ha⟩, InL0.up⟩

theorem InL0.add {n : ℕ} {v w : LvlK K n} (hv : InL0 v) (hw : InL0 w) : InL0 (v + w) := by
  obtain ⟨a, rfl⟩ := hv; obtain ⟨b, rfl⟩ := hw; exact ⟨a + b, map_add _ _ _⟩

theorem InL0.mul {n : ℕ} {v w : LvlK K n} (hv : InL0 v) (hw : InL0 w) : InL0 (v * w) := by
  obtain ⟨a, rfl⟩ := hv; obtain ⟨b, rfl⟩ := hw; exact ⟨a * b, map_mul _ _ _⟩

theorem InL0.neg {n : ℕ} {v : LvlK K n} (hv : InL0 v) : InL0 (-v) := by
  obtain ⟨a, rfl⟩ := hv; exact ⟨-a, map_neg _ _⟩

theorem InL0.sub {n : ℕ} {v w : LvlK K n} (hv : InL0 v) (hw : InL0 w) : InL0 (v - w) := by
  rw [sub_eq_add_neg]; exact hv.add hw.neg

theorem InL0.inv {n : ℕ} {v : LvlK K n} (hv : InL0 v) : InL0 v⁻¹ := by
  obtain ⟨a, rfl⟩ := hv; exact ⟨a⁻¹, map_inv₀ _ _⟩

theorem InL0.zpow {n : ℕ} {v : LvlK K n} (hv : InL0 v) (z : ℤ) : InL0 (v ^ z) := by
  obtain ⟨a, rfl⟩ := hv; exact ⟨a ^ z, map_zpow₀ _ _ _⟩

theorem InL0.div {n : ℕ} {v w : LvlK K n} (hv : InL0 v) (hw : InL0 w) : InL0 (v / w) := by
  rw [div_eq_mul_inv]; exact hv.mul hw.inv

theorem inL0_cst (n : ℕ) (c : K) : InL0 (LvlK.cst n c) := by
  induction n with
  | zero => exact ⟨LvlK.cst 0 c, rfl⟩
  | succ n ih => exact ih.up

theorem inL0_x (n : ℕ) : InL0 (LvlK.x (K := K) n) := by
  induction n with
  | zero => exact ⟨LvlK.x 0, rfl⟩
  | succ n ih => exact ih.up

theorem inL0_ratCast (n : ℕ) (q : ℚ) : InL0 (q : LvlK K n) := ⟨q, map_ratCast _ _⟩

theorem inL0_natCast (n : ℕ) (d : ℕ) : InL0 (d : LvlK K n) := ⟨d, map_natCast _ _⟩

/-- Every exp step's argument lies in level `0`. -/
def ExpArgsL0 : {n : ℕ} → TowerK K n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => ExpArgsL0 T
  | _, .snoc T (.exp b) => ExpArgsL0 T ∧ InL0 b

/-- Whether step `j` is a log step. -/
def isLogStep : {n : ℕ} → TowerK K n → Fin n → Bool
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases true (isLogStep T)
  | _, .snoc T (.exp _) => Fin.lastCases false (isLogStep T)

/-- `q·t` is in level `n` only for `q = 0`: the generator is transcendental. -/
theorem ratCast_mul_t_eq_up {n : ℕ} (q : ℚ) (z : LvlK K n)
    (h : (q : LvlK K (n + 1)) * LvlK.t n = LvlK.up z) : q = 0 := by
  let φ : LvlK K (n + 1) →+* RatFunc (LvlK K n) := Frac.toRFHom
  have hC : ∀ a : LvlK K n, φ (LvlK.up a) = RatFunc.C a := fun a => Frac.toRF_C a
  have hX : φ (LvlK.t n) = RatFunc.X := Frac.toRF_X
  have h1 := congrArg φ h
  rw [map_mul, map_ratCast, hX, hC, ← map_ratCast (RatFunc.C (K := LvlK K n)) q,
    ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← map_mul] at h1
  have h2 := congrArg (fun p => Polynomial.coeff p 1) (RatFunc.algebraMap_injective _ h1)
  simp only [Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h2
  simp only [if_true, one_ne_zero, if_false] at h2
  exact_mod_cast h2


theorem combQK_snoc {n : ℕ} (T : TowerK K n) (st : StepK K n) (r : Fin (n + 1) → ℚ) :
    combQK r (T.snoc st).theta = LvlK.up (combQK (fun i => r i.castSucc) T.theta) +
      (r (Fin.last n) : LvlK K (n + 1)) * (T.snoc st).theta (Fin.last n) := by
  unfold combQK
  rw [Fin.sum_univ_castSucc, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases st <;> simp [TowerK.theta, map_mul, map_ratCast]

/-- **If `Σ rⱼ θⱼ` lies in level `0` and every exp step's argument does, every log step's
coefficient is `0`.** -/
theorem log_coeffs_zero : ∀ {n : ℕ} (T : TowerK K n), ExpArgsL0 T → ∀ r : Fin n → ℚ,
    InL0 (combQK r T.theta) → ∀ j, isLogStep T j = true → r j = 0
  | 0, .base, _, _, _, j, _ => j.elim0
  | n + 1, .snoc T (.log u hu), hT, r, h, j, hj => by
    rw [combQK_snoc] at h
    obtain ⟨a, ha⟩ := h
    have hl : (r (Fin.last _) : LvlK K _) * LvlK.t _ =
        LvlK.up (lift0 _ a - combQK (fun i => r i.castSucc) T.theta) := by
      rw [map_sub]
      have e : LvlK.up (lift0 n a) = (lift0 (n + 1) a : LvlK K (n + 1)) := rfl
      rw [e, ha]; simp [TowerK.theta]
    have h0 := ratCast_mul_t_eq_up _ _ hl
    have hS : InL0 (combQK (fun i => r i.castSucc) T.theta) := by
      refine ⟨a, LvlK.up_injective ?_⟩
      have e : LvlK.up (lift0 n a) = (lift0 (n + 1) a : LvlK K (n + 1)) := rfl
      rw [e, ha]; simp [TowerK.theta, h0]
    refine Fin.lastCases (fun _ => h0) (fun i hi => ?_) j hj
    simp only [isLogStep, Fin.lastCases_castSucc] at hi
    exact log_coeffs_zero T hT _ hS i hi
  | _, .snoc T (.exp b), hT, r, h, j, hj => by
    obtain ⟨hT, hb⟩ := hT
    rw [combQK_snoc] at h
    have h' : InL0 (LvlK.up (combQK (fun i => r i.castSucc) T.theta +
        (r (Fin.last _) : LvlK K _) * b)) := by
      convert h using 1
      simp [TowerK.theta, map_add, map_mul, map_ratCast]
    have hS : InL0 (combQK (fun i => r i.castSucc) T.theta) := by
      have := (inL0_up_iff.1 h').sub ((inL0_ratCast _ (r (Fin.last _))).mul hb)
      simpa using this
    refine Fin.lastCases (fun hl => by simp [isLogStep] at hl) (fun i hi => ?_) j hj
    simp only [isLogStep, Fin.lastCases_castSucc] at hi
    exact log_coeffs_zero T hT _ hS i hi


/-- **The exp step's span relation.** On a regular tower whose exp steps' arguments lie in level
`0`, a relation `D v = Σ rⱼ wⱼ` with `v` in level `0` has `rⱼ = 0` at every log step. -/
theorem log_coeffs_zero_of_span {n : ℕ} (T : TowerK K n) (hreg : IsRegularTowerK T)
    (hT : ExpArgsL0 T) {v : LvlK K n} (hv : InL0 v) (r : Fin n → ℚ) (h : combQK r T.w = T.D v) :
    ∀ j, isLogStep T j = true → r j = 0 := by
  have hD : T.D (combQK r T.theta - v) = 0 := by
    rw [map_sub, D_combQK]
    simp only [TowerK.D_theta]
    rw [h, sub_self]
  obtain ⟨c, hc⟩ := hreg _ hD
  refine log_coeffs_zero T hT r ?_
  have : combQK r T.theta = v + LvlK.cst n c := by rw [← hc]; ring
  rw [this]
  exact hv.add (inL0_cst n c)

end Risch.S2b
