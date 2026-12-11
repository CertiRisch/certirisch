import Risch.TB.BaseChange
import Risch.TB.L17

/-!
# ADR 0055 stage 2b: TB-S8a, the tower of an `sfIn` input is symbol-free

* `TLift φ T₀ T`: the towers have the same step kinds and, step by step, the new generator's
  derivative coefficient (`D u / u`, `D b`) of `T` is the image of `T₀`'s. Then the derivation
  commutes with the coefficient map (`TLift.D`) and every `wⱼ` of `T` lifts (`TLift.w`).
-/

namespace Risch.TB.SF

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly

section TLift

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] (φ : K₀ →+* K)

theorem mapRH_cst (n : ℕ) (c : K₀) : LvlK.mapRH φ n (LvlK.cst n c) = LvlK.cst n (φ c) := by
  obtain ⟨ψ, hψ, -, hc⟩ := LvlK.mapF_hom φ n
  rw [LvlK.mapRH_coe, ← hψ, hc]

theorem mapRH_up (n : ℕ) (a : LvlK K₀ n) :
    LvlK.mapRH φ (n + 1) (LvlK.up a) = LvlK.up (LvlK.mapRH φ n a) := by
  rw [LvlK.mapRH_coe, LvlK.mapRH_coe, LvlK.mapF_up]

theorem mapRH_t (n : ℕ) : LvlK.mapRH φ (n + 1) (LvlK.t n) = LvlK.t n := by
  rw [LvlK.mapRH_coe, LvlK.mapF_t]

/-- `T` is `T₀`'s image up to constants in the steps' data: a log step's `u` is a nonzero constant
times the image of `T₀`'s, an exp step's `b` is the image of `T₀`'s plus a constant. -/
inductive TLift : {n : ℕ} → TowerK K₀ n → TowerK K n → Prop
  | base : TLift .base .base
  | log {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} {u₀ : LvlK K₀ n} {u : LvlK K n}
      (hu₀ : u₀ ≠ 0) (hu : u ≠ 0) (k : K) :
      TLift T₀ T → u = LvlK.cst n k * LvlK.mapRH φ n u₀ →
      TLift (T₀.snoc (.log u₀ hu₀)) (T.snoc (.log u hu))
  | exp {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} {b₀ : LvlK K₀ n} {b : LvlK K n} (c : K) :
      TLift T₀ T → b = LvlK.mapRH φ n b₀ + LvlK.cst n c →
      TLift (T₀.snoc (.exp b₀)) (T.snoc (.exp b))

variable {φ}

/-- **The derivation commutes with the coefficient map** along `TLift`. -/
theorem TLift.D {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (h : TLift φ T₀ T) :
    ∀ a, LvlK.mapRH φ n (T₀.D a) = T.D (LvlK.mapRH φ n a) := by
  induction h with
  | base =>
    intro a
    let _ : Differential K₀ := ⟨0⟩
    let _ : Differential K := ⟨0⟩
    show Frac.mapF φ (Frac.derivation (CompPoly.CPolynomial.C 1) a) =
      Frac.derivation (CompPoly.CPolynomial.C 1) (Frac.mapF φ a)
    refine Frac.mapF_derivation φ (fun c => ?_) _ _ ?_ a
    · show φ ((0 : Derivation ℤ K₀ K₀) c) = (0 : Derivation ℤ K K) (φ c)
      simp
    · simp [Frac.tpRF]
  | @log n T₀ T u₀ u hu₀ hu k _ hw ih =>
    intro a
    have hk : LvlK.cst n k ≠ 0 := fun h0 => hu (by rw [hw, h0, zero_mul])
    have hcoef : LvlK.mapRH φ n (T₀.D u₀ / u₀) = T.D u / u := by
      rw [map_div₀, ih, hw, Derivation.leibniz, Risch.StructureK.D_cst, smul_zero, add_zero,
        smul_eq_mul, mul_div_mul_left _ _ hk]
    let _ : Differential (LvlK K₀ n) := ⟨T₀.D⟩
    let _ : Differential (LvlK K n) := ⟨T.D⟩
    show Frac.mapF (LvlK.mapRH φ n) _ = _
    refine Frac.mapF_derivation (LvlK.mapRH φ n) ih _ _ ?_ a
    simp only [Frac.tpRF, CompPoly.CPolynomial.C_toPoly, ratFuncMap_algebraMap, Polynomial.map_C]
    rw [hcoef]
  | @exp n T₀ T b₀ b c _ hw ih =>
    intro a
    have hcoef : LvlK.mapRH φ n (T₀.D b₀) = T.D b := by
      rw [ih, hw, Derivation.map_add, Risch.StructureK.D_cst, add_zero]
    let _ : Differential (LvlK K₀ n) := ⟨T₀.D⟩
    let _ : Differential (LvlK K n) := ⟨T.D⟩
    show Frac.mapF (LvlK.mapRH φ n) _ = _
    refine Frac.mapF_derivation (LvlK.mapRH φ n) ih _ _ ?_ a
    simp only [Frac.tpRF, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.X_toPoly, ratFuncMap_algebraMap, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
    rw [hcoef]

/-- **Every `wⱼ` lifts** along `TLift`. -/
theorem TLift.w {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (h : TLift φ T₀ T) :
    ∀ j, T.w j = LvlK.mapRH φ n (T₀.w j) := by
  have hD := h.D
  induction h with
  | base => intro j; exact Fin.elim0 j
  | @log n T₀ T u₀ u hu₀ hu k hT hw ih =>
    intro j
    have hk : LvlK.cst n k ≠ 0 := fun h0 => hu (by rw [hw, h0, zero_mul])
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hcoef : LvlK.mapRH φ n (T₀.D u₀ / u₀) = T.D u / u := by
        rw [map_div₀, hT.D, hw, Derivation.leibniz, Risch.StructureK.D_cst, smul_zero, add_zero,
          smul_eq_mul, mul_div_mul_left _ _ hk]
      simp only [TowerK.w, Fin.lastCases_last]
      rw [mapRH_up, hcoef]
    · simp only [TowerK.w, Fin.lastCases_castSucc]
      rw [mapRH_up, ih hT.D i]
  | @exp n T₀ T b₀ b c hT hw ih =>
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.w, Fin.lastCases_last]
      rw [mapRH_up, hT.D, hw, Derivation.map_add, Risch.StructureK.D_cst, add_zero]
    · simp only [TowerK.w, Fin.lastCases_castSucc]
      rw [mapRH_up, ih hT.D i]

/-- The generators' logarithms lift up to constants. -/
theorem TLift.theta {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (h : TLift φ T₀ T) :
    ∃ c : Fin n → K, ∀ j, T.theta j = LvlK.mapRH φ n (T₀.theta j) + LvlK.cst n (c j) := by
  induction h with
  | base => exact ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  | @log n T₀ T u₀ u hu₀ hu k _ _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨Fin.lastCases 0 c, fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · simp [TowerK.theta, mapRH_t]
    · simp only [TowerK.theta, Fin.lastCases_castSucc]
      rw [hc i, map_add, mapRH_up, LvlK.up_cst]
  | @exp n T₀ T b₀ b c' _ hw ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨Fin.lastCases c' c, fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · simp only [TowerK.theta, Fin.lastCases_last]
      rw [hw, map_add, mapRH_up, LvlK.up_cst]
    · simp only [TowerK.theta, Fin.lastCases_castSucc]
      rw [hc i, map_add, mapRH_up, LvlK.up_cst]

/-- The radicals lift up to nonzero constant factors. -/
theorem TLift.rad {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (h : TLift φ T₀ T) :
    ∃ k : Fin n → K, (∀ j, k j ≠ 0) ∧ ∀ j, T.rad j = LvlK.cst n (k j) * LvlK.mapRH φ n (T₀.rad j) := by
  induction h with
  | base => exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | @log n T₀ T u₀ u hu₀ hu k' _ hw ih =>
    obtain ⟨k, hk0, hk⟩ := ih
    have hk' : k' ≠ 0 := fun h0 => hu (by rw [hw, h0, map_zero, zero_mul])
    refine ⟨Fin.lastCases k' k, fun j => Fin.lastCases (by simpa using hk') (fun i => by simpa using hk0 i) j,
      fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · simp only [TowerK.rad, Fin.lastCases_last]
      rw [hw, map_mul, mapRH_up, LvlK.up_cst]
    · simp only [TowerK.rad, Fin.lastCases_castSucc]
      rw [hk i, map_mul, mapRH_up, LvlK.up_cst]
  | @exp n T₀ T b₀ b c' _ hw ih =>
    obtain ⟨k, hk0, hk⟩ := ih
    refine ⟨Fin.lastCases 1 k, fun j => Fin.lastCases (by simp) (fun i => by simpa using hk0 i) j,
      fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · simp [TowerK.rad, mapRH_t]
    · simp only [TowerK.rad, Fin.lastCases_castSucc]
      rw [hk i, map_mul, mapRH_up, LvlK.up_cst]

end TLift

section Classes

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] (φ : K₀ →+* K)

/-- **The value invariant of TB-S8a**, by the subterm's `sfShape` class: an `x`-free value is a
constant (from `K₀` when it has no exp or log); otherwise `P` lifts, `S` lifts up to an added
constant, `F` up to a constant factor. -/
def ValOK (e : ExprK K) {n : ℕ} (v : LvlK K n) : Prop :=
  if xFreeE e = true then
    (if hasELE e = true then ∃ c : K, v = LvlK.cst n c else ∃ c₀ : K₀, v = LvlK.cst n (φ c₀))
  else match (sfShape e).1 with
    | .P => ∃ v₀, v = LvlK.mapRH φ n v₀
    | .S => ∃ v₀ c, v = LvlK.mapRH φ n v₀ + LvlK.cst n c
    | .F => ∃ v₀ c, v = LvlK.cst n c * LvlK.mapRH φ n v₀
    | .C => ∃ c, v = LvlK.cst n c
    | .T => True

theorem sfShape_xfree {e : ExprK K} (h : xFreeE e = true) :
    (sfShape e).1 = if hasELE e = true then .C else .P := by
  cases e <;> simp_all [sfShape, xFreeE, hasELE]

variable {φ}

theorem ValOK.up {e : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ e v) : ValOK φ e (LvlK.up v) := by
  unfold ValOK at h ⊢
  split_ifs at h ⊢
  · obtain ⟨c, rfl⟩ := h; exact ⟨c, LvlK.up_cst n c⟩
  · obtain ⟨c, rfl⟩ := h; exact ⟨c, LvlK.up_cst n _⟩
  · revert h
    cases (sfShape e).1
    · rintro ⟨v₀, rfl⟩; exact ⟨LvlK.up v₀, (mapRH_up φ n v₀).symm⟩
    · rintro ⟨v₀, c, rfl⟩; exact ⟨LvlK.up v₀, c, by rw [map_add, mapRH_up, LvlK.up_cst]⟩
    · rintro ⟨v₀, c, rfl⟩; exact ⟨LvlK.up v₀, c, by rw [map_mul, mapRH_up, LvlK.up_cst]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, LvlK.up_cst n c⟩
    · intro; trivial

/-- An `x`-free value is a constant. -/
theorem ValOK.const {e : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ e v) (hx : xFreeE e = true) :
    ∃ c, v = LvlK.cst n c := by
  unfold ValOK at h
  rw [if_pos hx] at h
  split_ifs at h
  · exact h
  · obtain ⟨c₀, rfl⟩ := h; exact ⟨_, rfl⟩

/-- The `P` view. -/
theorem ValOK.P {e : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ e v) (hP : (sfShape e).1 = .P) :
    ∃ v₀, v = LvlK.mapRH φ n v₀ := by
  unfold ValOK at h
  split_ifs at h with hx hE
  · rw [sfShape_xfree hx, if_pos hE] at hP; cases hP
  · obtain ⟨c₀, rfl⟩ := h; exact ⟨LvlK.cst n c₀, (mapRH_cst φ n c₀).symm⟩
  · rw [hP] at h; exact h

/-- The `S` view (`P`, `S`, `C`). -/
theorem ValOK.S {e : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ e v)
    (hS : (sfShape e).1 = .P ∨ (sfShape e).1 = .S ∨ (sfShape e).1 = .C) :
    ∃ v₀ c, v = LvlK.mapRH φ n v₀ + LvlK.cst n c := by
  unfold ValOK at h
  split_ifs at h with hx hE
  · obtain ⟨c, rfl⟩ := h; exact ⟨0, c, by rw [map_zero, zero_add]⟩
  · obtain ⟨c₀, rfl⟩ := h; exact ⟨0, φ c₀, by rw [map_zero, zero_add]⟩
  · rcases hS with hS | hS | hS <;> rw [hS] at h
    · obtain ⟨v₀, rfl⟩ := h; exact ⟨v₀, 0, by rw [map_zero, add_zero]⟩
    · exact h
    · obtain ⟨c, rfl⟩ := h; exact ⟨0, c, by rw [map_zero, zero_add]⟩

/-- The `F` view (`P`, `F`, `C`). -/
theorem ValOK.F {e : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ e v)
    (hF : (sfShape e).1 = .P ∨ (sfShape e).1 = .F ∨ (sfShape e).1 = .C) :
    ∃ v₀ c, v = LvlK.cst n c * LvlK.mapRH φ n v₀ := by
  unfold ValOK at h
  split_ifs at h with hx hE
  · obtain ⟨c, rfl⟩ := h; exact ⟨1, c, by rw [map_one, mul_one]⟩
  · obtain ⟨c₀, rfl⟩ := h; exact ⟨1, φ c₀, by rw [map_one, mul_one]⟩
  · rcases hF with hF | hF | hF <;> rw [hF] at h
    · obtain ⟨v₀, rfl⟩ := h; exact ⟨v₀, 1, by rw [map_one, one_mul]⟩
    · exact h
    · obtain ⟨c, rfl⟩ := h; exact ⟨1, c, by rw [map_one, mul_one]⟩

end Classes

section Nodes

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem ValOK.const0 {e : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ e v) (hx : xFreeE e = true)
    (hE : hasELE e = false) : ∃ c₀, v = LvlK.cst n (φ c₀) := by
  unfold ValOK at h; rw [if_pos hx, if_neg (by simp [hE])] at h; exact h

/-- Constants in `x`-free subterms, by whether an exp or log occurs. -/
theorem valOK_of_xfree {e : ExprK K} {n : ℕ} {v : LvlK K n} (hx : xFreeE e = true)
    (h : if hasELE e = true then ∃ c : K, v = LvlK.cst n c else ∃ c₀ : K₀, v = LvlK.cst n (φ c₀)) :
    ValOK φ e v := by
  unfold ValOK; rw [if_pos hx]; exact h

theorem valOK_of_shape {e : ExprK K} {n : ℕ} {v : LvlK K n} (hx : xFreeE e = false)
    (h : match (sfShape e).1 with
      | .P => ∃ v₀, v = LvlK.mapRH φ n v₀
      | .S => ∃ v₀ c, v = LvlK.mapRH φ n v₀ + LvlK.cst n c
      | .F => ∃ v₀ c, v = LvlK.cst n c * LvlK.mapRH φ n v₀
      | .C => ∃ c, v = LvlK.cst n c
      | .T => True) : ValOK φ e v := by
  unfold ValOK; rw [if_neg (by simp [hx])]; exact h

theorem ok_x (n : ℕ) : ValOK φ (.x : ExprK K) (LvlK.x n) :=
  valOK_of_shape (by rfl) (by
    show ∃ v₀, LvlK.x n = LvlK.mapRH φ n v₀
    refine ⟨LvlK.x n, ?_⟩
    obtain ⟨ψ, hψ, hx, -⟩ := LvlK.mapF_hom φ n
    rw [LvlK.mapRH_coe, ← hψ, hx])

theorem ok_cst (n : ℕ) (c : K₀) : ValOK φ (.cst (φ c) : ExprK K) (LvlK.cst n (φ c)) :=
  valOK_of_xfree (by rfl) (by simp only [hasELE, Bool.false_eq_true, if_false]; exact ⟨c, rfl⟩)

/-- A sum. -/
theorem ok_add {b c : ExprK K} {n : ℕ} {v₁ v₂ : LvlK K n} (h₁ : ValOK φ b v₁) (h₂ : ValOK φ c v₂) :
    ValOK φ (.add b c) (v₁ + v₂) := by
  by_cases hx : xFreeE (ExprK.add b c) = true
  · have hb : xFreeE b = true := by simp [xFreeE] at hx; exact hx.1
    have hc : xFreeE c = true := by simp [xFreeE] at hx; exact hx.2
    refine valOK_of_xfree hx ?_
    split_ifs with hE
    · obtain ⟨c₁, rfl⟩ := h₁.const hb
      obtain ⟨c₂, rfl⟩ := h₂.const hc
      exact ⟨c₁ + c₂, by rw [map_add]⟩
    · simp only [hasELE, Bool.or_eq_true, not_or, Bool.not_eq_true] at hE
      obtain ⟨c₁, rfl⟩ := h₁.const0 hb hE.1
      obtain ⟨c₂, rfl⟩ := h₂.const0 hc hE.2
      exact ⟨c₁ + c₂, by rw [map_add, map_add]⟩
  · simp only [Bool.not_eq_true] at hx
    refine valOK_of_shape hx ?_
    simp only [sfShape, hx, Bool.false_eq_true, if_false]
    split_ifs with hP hS
    · obtain ⟨a₁, rfl⟩ := h₁.P hP.1
      obtain ⟨a₂, rfl⟩ := h₂.P hP.2
      exact ⟨a₁ + a₂, by rw [map_add]⟩
    · obtain ⟨a₁, c₁, rfl⟩ := h₁.S hS.1
      obtain ⟨a₂, c₂, rfl⟩ := h₂.S hS.2
      exact ⟨a₁ + a₂, c₁ + c₂, by rw [map_add, map_add]; ring⟩
    · trivial

/-- A product. -/
theorem ok_mul {b c : ExprK K} {n : ℕ} {v₁ v₂ : LvlK K n} (h₁ : ValOK φ b v₁) (h₂ : ValOK φ c v₂) :
    ValOK φ (.mul b c) (v₁ * v₂) := by
  by_cases hx : xFreeE (ExprK.mul b c) = true
  · have hb : xFreeE b = true := by simp [xFreeE] at hx; exact hx.1
    have hc : xFreeE c = true := by simp [xFreeE] at hx; exact hx.2
    refine valOK_of_xfree hx ?_
    split_ifs with hE
    · obtain ⟨c₁, rfl⟩ := h₁.const hb
      obtain ⟨c₂, rfl⟩ := h₂.const hc
      exact ⟨c₁ * c₂, by rw [map_mul]⟩
    · simp only [hasELE, Bool.or_eq_true, not_or, Bool.not_eq_true] at hE
      obtain ⟨c₁, rfl⟩ := h₁.const0 hb hE.1
      obtain ⟨c₂, rfl⟩ := h₂.const0 hc hE.2
      exact ⟨c₁ * c₂, by rw [map_mul, map_mul]⟩
  · simp only [Bool.not_eq_true] at hx
    refine valOK_of_shape hx ?_
    simp only [sfShape, hx, Bool.false_eq_true, if_false]
    split_ifs with hP hF hS
    · obtain ⟨a₁, rfl⟩ := h₁.P hP.1
      obtain ⟨a₂, rfl⟩ := h₂.P hP.2
      exact ⟨a₁ * a₂, by rw [map_mul]⟩
    · obtain ⟨a₁, c₁, rfl⟩ := h₁.F hF.1
      obtain ⟨a₂, c₂, rfl⟩ := h₂.F hF.2
      exact ⟨a₁ * a₂, c₁ * c₂, by rw [map_mul, map_mul]; ring⟩
    · rcases hS with ⟨hS1, hP2, hxc⟩ | ⟨hS2, hP1, hxb⟩
      · obtain ⟨a₁, c₁, rfl⟩ := h₁.S (Or.inr (Or.inl hS1))
        have hE : hasELE c = false := by
          by_contra hE
          simp only [Bool.not_eq_false] at hE
          rw [sfShape_xfree hxc, if_pos hE] at hP2
          cases hP2
        obtain ⟨d, rfl⟩ := h₂.const0 hxc hE
        exact ⟨a₁ * LvlK.cst n d, c₁ * φ d, by rw [map_mul, mapRH_cst, map_mul]; ring⟩
      · obtain ⟨a₂, c₂, rfl⟩ := h₂.S (Or.inr (Or.inl hS2))
        have hE : hasELE b = false := by
          by_contra hE
          simp only [Bool.not_eq_false] at hE
          rw [sfShape_xfree hxb, if_pos hE] at hP1
          cases hP1
        obtain ⟨d, rfl⟩ := h₁.const0 hxb hE
        exact ⟨LvlK.cst n d * a₂, φ d * c₂, by rw [map_mul, mapRH_cst, map_mul]; ring⟩
    · trivial

/-- A negation. -/
theorem ok_neg {b : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ b v) : ValOK φ (.neg b) (-v) := by
  by_cases hx : xFreeE (ExprK.neg b) = true
  · have hb : xFreeE b = true := hx
    refine valOK_of_xfree hx ?_
    split_ifs with hE
    · obtain ⟨c, rfl⟩ := h.const hb; exact ⟨-c, by rw [map_neg]⟩
    · obtain ⟨c, rfl⟩ := h.const0 hb (by simpa [hasELE] using hE); exact ⟨-c, by rw [map_neg, map_neg]⟩
  · simp only [Bool.not_eq_true] at hx
    have hb : xFreeE b = false := hx
    refine valOK_of_shape hx ?_
    simp only [sfShape, hx, Bool.false_eq_true, if_false]
    unfold ValOK at h
    rw [if_neg (by simp [hb])] at h
    revert h
    cases (sfShape b).1
    · rintro ⟨a, rfl⟩; exact ⟨-a, by rw [map_neg]⟩
    · rintro ⟨a, c, rfl⟩; exact ⟨-a, -c, by rw [map_neg, map_neg]; ring⟩
    · rintro ⟨a, c, rfl⟩; exact ⟨a, -c, by rw [map_neg]; ring⟩
    · rintro ⟨c, rfl⟩; exact ⟨-c, by rw [map_neg]⟩
    · intro; trivial

/-- An inverse. -/
theorem ok_inv {b : ExprK K} {n : ℕ} {v : LvlK K n} (h : ValOK φ b v) : ValOK φ (.inv b) v⁻¹ := by
  by_cases hx : xFreeE (ExprK.inv b) = true
  · have hb : xFreeE b = true := hx
    refine valOK_of_xfree hx ?_
    split_ifs with hE
    · obtain ⟨c, rfl⟩ := h.const hb; exact ⟨c⁻¹, by rw [map_inv₀]⟩
    · obtain ⟨c, rfl⟩ := h.const0 hb (by simpa [hasELE] using hE)
      exact ⟨c⁻¹, by rw [map_inv₀, map_inv₀]⟩
  · simp only [Bool.not_eq_true] at hx
    have hb : xFreeE b = false := hx
    refine valOK_of_shape hx ?_
    simp only [sfShape, hx, Bool.false_eq_true, if_false]
    unfold ValOK at h
    rw [if_neg (by simp [hb])] at h
    revert h
    cases (sfShape b).1
    · rintro ⟨a, rfl⟩; exact ⟨a⁻¹, by rw [map_inv₀]⟩
    · intro; trivial
    · rintro ⟨a, c, rfl⟩; exact ⟨a⁻¹, c⁻¹, by rw [map_inv₀, mul_inv, map_inv₀]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c⁻¹, by rw [map_inv₀]⟩
    · intro; trivial

/-- An integer power. -/
theorem ok_zpow {b : ExprK K} {n : ℕ} {v : LvlK K n} (z : ℤ) (h : ValOK φ b v) :
    ValOK φ (.zpow b z) (v ^ z) := by
  by_cases hx : xFreeE (ExprK.zpow b z) = true
  · have hb : xFreeE b = true := hx
    refine valOK_of_xfree hx ?_
    split_ifs with hE
    · obtain ⟨c, rfl⟩ := h.const hb; exact ⟨c ^ z, by rw [map_zpow₀]⟩
    · obtain ⟨c, rfl⟩ := h.const0 hb (by simpa [hasELE] using hE)
      exact ⟨c ^ z, by rw [map_zpow₀, map_zpow₀]⟩
  · simp only [Bool.not_eq_true] at hx
    have hb : xFreeE b = false := hx
    refine valOK_of_shape hx ?_
    simp only [sfShape, hx, Bool.false_eq_true, if_false]
    unfold ValOK at h
    rw [if_neg (by simp [hb])] at h
    revert h
    cases (sfShape b).1
    · rintro ⟨a, rfl⟩; exact ⟨a ^ z, by rw [map_zpow₀]⟩
    · intro; trivial
    · rintro ⟨a, c, rfl⟩; exact ⟨a ^ z, c ^ z, by rw [map_zpow₀, mul_zpow, map_zpow₀]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c ^ z, by rw [map_zpow₀]⟩
    · intro; trivial

end Nodes

section Combos

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] {φ : K₀ →+* K}

theorem combQK_lift {n m : ℕ} (r : Fin m → ℚ) {g : Fin m → LvlK K n} {g₀ : Fin m → LvlK K₀ n}
    {c : Fin m → K} (hg : ∀ j, g j = LvlK.mapRH φ n (g₀ j) + LvlK.cst n (c j)) :
    combQK r g = LvlK.mapRH φ n (combQK r g₀) + LvlK.cst n (∑ j, (r j : K) * c j) := by
  unfold combQK
  simp only [hg, map_sum, map_mul, map_ratCast, mul_add, Finset.sum_add_distrib]

theorem radProdK_lift {n m : ℕ} (e : Fin m → ℤ) {g : Fin m → LvlK K n} {g₀ : Fin m → LvlK K₀ n}
    {κ : Fin m → K} (hg : ∀ j, g j = LvlK.cst n (κ j) * LvlK.mapRH φ n (g₀ j)) :
    radProdK e g = LvlK.cst n (∏ j, κ j ^ e j) * LvlK.mapRH φ n (radProdK e g₀) := by
  unfold radProdK
  simp only [hg, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]

end Combos

section State

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] (φ : K₀ →+* K)

/-- **TB-S8a's state invariant**: a `K₀` tower the checked tower lifts (`TLift`), and every
visited value has its class's form (`ValOK`). -/
def SInv (sub : List (ExprK K)) (s : StC K) : Prop :=
  (∃ T₀ : TowerK K₀ s.n, TLift φ T₀ s.T) ∧ ∀ pv ∈ s.val, ValOK φ (sub.getD pv.1 .x) pv.2

variable {φ}

theorem SInv.get {sub : List (ExprK K)} {s : StC K} (h : SInv φ sub s) {q : ℕ} {v : LvlK K s.n}
    (hg : s.get q = some v) : ValOK φ (sub.getD q .x) v := by
  unfold StC.get at hg
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hm := List.mem_of_find?_eq_some hpv
  have hq : pv.1 = q := by simpa using List.find?_some hpv
  rw [← hq]; exact h.2 pv hm

theorem getD_posOf {sub : List (ExprK K)} {c : ExprK K} (hc : c ∈ sub) :
    sub.getD (posOf sub c) .x = c := by
  rw [List.getD_eq_getElem?_getD, posOf, List.getElem?_idxOf hc]; rfl

theorem SInv.child {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {s : StC K}
    (h : SInv φ sub s) {p : ℕ} {node c : ExprK K} (hn : sub[p]? = some node) (hc : c ∈ node.children)
    {v : LvlK K s.n} (hg : s.get (posOf sub c) = some v) : ValOK φ c v := by
  have hmem : c ∈ sub := by
    subst hsub
    exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc
  have := h.get hg
  rwa [getD_posOf hmem] at this

theorem SInv.set {sub : List (ExprK K)} {s : StC K} (h : SInv φ sub s) {p : ℕ} {v : LvlK K s.n}
    (hv : ValOK φ (sub.getD p .x) v) : SInv φ sub (s.set p v) := by
  refine ⟨h.1, fun pv hpv => ?_⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2 pv hpv
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem SInv.push {sub : List (ExprK K)} {s : StC K} (h : SInv φ sub s) {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)}
    (hT : ∀ T₀, TLift φ T₀ s.T → ∃ T₀', TLift φ T₀' (s.T.snoc st))
    (hv : ValOK φ (sub.getD p .x) (f (LvlK.t s.n))) : SInv φ sub (s.push st p hh f) := by
  obtain ⟨⟨T₀, hT₀⟩, hval⟩ := h
  refine ⟨hT T₀ hT₀, fun pv hpv => ?_⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact (hval pv' hpv').up
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem SInv.pushW {sub : List (ExprK K)} {s : StC K} (h : SInv φ sub s) {st : StepK K s.n} {hh : K}
    (hT : ∀ T₀, TLift φ T₀ s.T → ∃ T₀', TLift φ T₀' (s.T.snoc st)) : SInv φ sub (s.pushW st hh) := by
  obtain ⟨⟨T₀, hT₀⟩, hval⟩ := h
  refine ⟨hT T₀ hT₀, fun pv hpv => ?_⟩
  obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
  exact (hval pv' hpv').up

end State

section Shapes

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

theorem shape_exp {b : ExprK K} (hx : xFreeE (ExprK.exp b) = false) :
    (sfShape (ExprK.exp b)).1 = .F ∧ ((sfShape (ExprK.exp b)).2 = true →
      (sfShape b).1 = .P ∨ (sfShape b).1 = .S ∨ (sfShape b).1 = .C) := by
  simp only [sfShape, hx, Bool.false_eq_true, if_false, true_and]
  intro h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with (h | h) | h <;> simp [h]

theorem shape_log {b : ExprK K} (hx : xFreeE (ExprK.log b) = false) :
    (sfShape (ExprK.log b)).1 = .S ∧ ((sfShape (ExprK.log b)).2 = true →
      (sfShape b).1 = .P ∨ (sfShape b).1 = .F ∨ (sfShape b).1 = .C) := by
  simp only [sfShape, hx, Bool.false_eq_true, if_false, true_and]
  intro h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with (h | h) | h <;> simp [h]

theorem hasELE_exp (b : ExprK K) : hasELE (ExprK.exp b) = true := rfl
theorem hasELE_log (b : ExprK K) : hasELE (ExprK.log b) = true := rfl

end Shapes

section PieceLift

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem frac_mapF_ofP {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (ψ : A →+* B)
    (a : CPolynomial A) : Frac.mapF ψ (Frac.ofP a) = Frac.ofP (polyMapF ψ a) := by
  apply Frac.toRF_injective
  rw [Frac.toRF_mapF, Frac.toRF_ofP, Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, RatFn.toRatFunc_ofPoly,
    ratFuncMap_algebraMap, polyMapF_toPoly]

/-- A lifted piece's value at its own level lifts. -/
theorem val_lift {j : ℕ} {a : PolyLv K j} (h : BC.LiftsLv φ j a) :
    ∃ a₀ : LvlK K₀ j, PolyLv.val j a = LvlK.mapRH φ j a₀ := by
  cases j with
  | zero =>
    obtain ⟨a₀, ha⟩ := h
    refine ⟨Frac.ofP a₀, ?_⟩
    show Frac.ofP (show Poly K from a) = Frac.mapF φ (Frac.ofP a₀)
    rw [frac_mapF_ofP, ha]
  | succ j =>
    obtain ⟨a₀, ha⟩ := h
    refine ⟨Frac.ofP a₀, ?_⟩
    show Frac.ofP (show Poly (LvlK K j) from a) = Frac.mapF (LvlK.mapRH φ j) (Frac.ofP a₀)
    rw [frac_mapF_ofP, ha]

/-- **A lifted piece's witness value lifts** at every level above it. -/
theorem pieceLW_eval_lift {j : ℕ} {a : PolyLv K j} (h : BC.LiftsLv φ j a) :
    ∀ n, j ≤ n → ∃ a₀ : LvlK K₀ n, (pieceLW j a).eval n = LvlK.mapRH φ n a₀ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨a₀, ha⟩ := val_lift h
    exact ⟨a₀, by rw [pieceLW_eval_self, ha]⟩
  | succ n hjn ih =>
    obtain ⟨a₀, ha⟩ := ih
    exact ⟨LvlK.up a₀, by rw [pieceLW_eval_up hjn, ha, mapRH_up]⟩

end PieceLift

section Visit

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- The builder's annotations at an `x`-free position: `plain`, or a rewrite with zero exponents. -/
def AnnXF : AnnC K → Prop
  | .plain => True
  | .rwE k _ => ∀ z ∈ k, z = 0
  | .rwL _ k _ => ∀ z ∈ k, z = 0
  | .genW _ _ => True
  | _ => False

theorem vecOf_zero {k : List ℤ} (h : ∀ z ∈ k, z = 0) (n : ℕ) : vecOf k n = 0 := by
  funext j
  show k.getD j 0 = 0
  rw [List.getD_eq_getElem?_getD]
  cases hj : k[j]? with
  | none => rfl
  | some z => exact h z (List.mem_of_getElem? hj)

theorem getD_of_get {sub : List (ExprK K)} {p : ℕ} {node : ExprK K} (hn : sub[p]? = some node) :
    sub.getD p .x = node := by
  rw [List.getD_eq_getElem?_getD, hn]; rfl

/-- The exp generator's new argument lifts up to a constant. -/
theorem genE_arg_lift {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n} (hT : TLift φ T₀ T)
    {vb : LvlK K n} {v₀ : LvlK K₀ n} {c₁ : K} (hvb : vb = LvlK.mapRH φ n v₀ + LvlK.cst n c₁)
    (d : ℕ) (hd : d ≠ 0) (c : Fin n → ℤ) (q : K) :
    ∃ b₀ : LvlK K₀ n, ∃ c' : K, (vb - LvlK.cst n q + combZ c T.theta) / ((d : ℕ) : LvlK K n) =
      LvlK.mapRH φ n b₀ + LvlK.cst n c' := by
  obtain ⟨cθ, hθ⟩ := hT.theta
  have hz := combQK_lift (φ := φ) (fun j => (c j : ℚ)) hθ
  refine ⟨(v₀ + combQK (fun j => (c j : ℚ)) T₀.theta) / (d : LvlK K₀ n),
    (c₁ - q + ∑ j, ((c j : ℚ) : K) * cθ j) / (d : K), ?_⟩
  have hdK : ((d : ℕ) : LvlK K n) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold combZ
  rw [hz, hvb, map_div₀, map_add, map_natCast, map_div₀, map_natCast, map_add (LvlK.cst n),
    map_sub (LvlK.cst n)]
  field_simp
  ring

/-- **One checker visit keeps TB-S8a's invariant**, given `sfIn`'s shapes, the builder's
annotations at `x`-free positions, and witnesses that are lifted pieces. -/
theorem visit_SInv {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : SInv φ sub s) (hv : visitC σ L sub s p a = .ok s')
    (hxf : ∀ node, sub[p]? = some node → xFreeE node = true → AnnXF a)
    (hW : ∀ u hh, a = .genW u hh → ∃ j a', u = pieceLW j a' ∧ j ≤ s.n ∧ BC.LiftsLv φ j a') :
    SInv φ sub s' := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨j, a', rfl, hj, hl⟩ := hW u hh rfl
    obtain ⟨u₀, hu₀⟩ := pieceLW_eval_lift hl s.n hj
    simp only [visitC] at hv
    by_cases h0 : (pieceLW j a').eval s.n = 0
    · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · simp only [h0, dite_false, pure, Except.pure, Except.ok.injEq] at hv
      subst hv
      have hu₀0 : u₀ ≠ 0 := fun h' => h0 (by rw [hu₀, h', map_zero])
      exact h.pushW fun T₀ hT => ⟨_, TLift.log hu₀0 h0 1 hT (by rw [hu₀, map_one, one_mul])⟩
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  obtain ⟨T₀, hT₀⟩ := h.1
  cases hV with
  | x hn => exact h.set (by rw [getD_of_get hn]; exact ok_x s.n)
  | cst c hn =>
    obtain ⟨c₀, rfl⟩ := hcst c (List.mem_of_getElem? hn)
    exact h.set (by rw [getD_of_get hn]; exact ok_cst s.n c₀)
  | add b c vb vc hn hb hc =>
    exact h.set (by
      rw [getD_of_get hn]
      exact ok_add (h.child hsub hn (by simp [ExprK.children]) hb)
        (h.child hsub hn (by simp [ExprK.children]) hc))
  | mul b c vb vc hn hb hc =>
    exact h.set (by
      rw [getD_of_get hn]
      exact ok_mul (h.child hsub hn (by simp [ExprK.children]) hb)
        (h.child hsub hn (by simp [ExprK.children]) hc))
  | neg b vb hn hb =>
    exact h.set (by rw [getD_of_get hn]; exact ok_neg (h.child hsub hn (by simp [ExprK.children]) hb))
  | inv b vb hn hb _ =>
    exact h.set (by rw [getD_of_get hn]; exact ok_inv (h.child hsub hn (by simp [ExprK.children]) hb))
  | zpow b z vb hn hb _ =>
    exact h.set (by
      rw [getD_of_get hn]; exact ok_zpow z (h.child hsub hn (by simp [ExprK.children]) hb))
  | genL b vb hv0 hh hn hb =>
    by_cases hx : xFreeE (ExprK.log b) = true
    · exact (hxf _ hn hx).elim
    simp only [Bool.not_eq_true] at hx
    have hsh := shape_log hx
    have hcb := hsh.2 (hsf _ (List.mem_of_getElem? hn))
    obtain ⟨v₀, c, hvb⟩ := (h.child hsub hn (by simp [ExprK.children]) hb).F hcb
    have hv₀ : v₀ ≠ 0 := fun h' => hv0 (by rw [hvb, h', map_zero, mul_zero])
    refine h.push (fun T₀ hT => ⟨_, TLift.log hv₀ hv0 c hT hvb⟩) ?_
    rw [getD_of_get hn]
    refine valOK_of_shape hx ?_
    rw [hsh.1]
    exact ⟨LvlK.t s.n, -hh, by rw [mapRH_t, map_neg, sub_eq_add_neg]⟩
  | genE b vb d c q m hn hb hd _ _ =>
    by_cases hx : xFreeE (ExprK.exp b) = true
    · exact (hxf _ hn hx).elim
    simp only [Bool.not_eq_true] at hx
    have hsh := shape_exp hx
    have hcb := hsh.2 (hsf _ (List.mem_of_getElem? hn))
    obtain ⟨v₀, c₁, hvb⟩ := (h.child hsub hn (by simp [ExprK.children]) hb).S hcb
    refine h.push (fun T₀ hT => ?_) ?_
    · obtain ⟨b₀, c', hb₀⟩ := genE_arg_lift hT hvb d hd (vecOf c s.n) q
      exact ⟨_, TLift.exp c' hT hb₀⟩
    · rw [getD_of_get hn]
      refine valOK_of_shape hx ?_
      rw [hsh.1]
      obtain ⟨κ, -, hκ⟩ := hT₀.rad
      have hR := radProdK_lift (φ := φ) (fun j => - vecOf c s.n j) hκ
      refine ⟨LvlK.t s.n ^ d * LvlK.up (radProdK (fun j => - vecOf c s.n j) T₀.rad),
        (∏ j, κ j ^ (- vecOf c s.n j)) * combB σ L m, ?_⟩
      rw [npowB_eq, hR]
      simp only [map_mul, map_pow, mapRH_t, mapRH_up, LvlK.up_cst]
      ring
  | rwE b vb k m q hn hb _ _ _ =>
    refine h.set ?_
    rw [getD_of_get hn]
    by_cases hx : xFreeE (ExprK.exp b) = true
    · have hk := hxf _ hn hx
      refine valOK_of_xfree hx ?_
      rw [if_pos (hasELE_exp b)]
      refine ⟨combB σ L m, ?_⟩
      simp only [AnnXF] at hk
      rw [vecOf_zero hk]
      simp [radProdK]
    simp only [Bool.not_eq_true] at hx
    refine valOK_of_shape hx ?_
    rw [(shape_exp hx).1]
    obtain ⟨κ, -, hκ⟩ := hT₀.rad
    rw [radProdK_lift (φ := φ) (vecOf k s.n) hκ]
    exact ⟨radProdK (vecOf k s.n) T₀.rad, (∏ j, κ j ^ (vecOf k s.n j)) * combB σ L m,
      by rw [map_mul]; ring⟩
  | rwL b vb N k m hn hb _ _ _ _ =>
    refine h.set ?_
    rw [getD_of_get hn]
    by_cases hx : xFreeE (ExprK.log b) = true
    · have hk := hxf _ hn hx
      refine valOK_of_xfree hx ?_
      rw [if_pos (hasELE_log b)]
      simp only [AnnXF] at hk
      refine ⟨(combA σ L m - s.shK k) / (N : K), ?_⟩
      rw [vecOf_zero hk]
      simp [combQK]
    simp only [Bool.not_eq_true] at hx
    refine valOK_of_shape hx ?_
    rw [(shape_log hx).1]
    obtain ⟨cθ, hθ⟩ := hT₀.theta
    rw [combQK_lift (φ := φ) _ hθ]
    exact ⟨_, _, by rw [add_assoc, ← map_add]⟩

end Visit

section StepHelpers

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem apply_sinv {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hI : SInv φ sub b.s)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b')
    (hxf : ∀ node, sub[p]? = some node → xFreeE node = true → AnnXF a)
    (hW : ∀ u hh, a = .genW u hh → ∃ j a', u = pieceLW j a' ∧ j ≤ b.s.n ∧ BC.LiftsLv φ j a') :
    SInv φ sub b'.s :=
  visit_SInv hsub hsf hcst hI (apply_fields h).1 hxf hW

theorem child_D_zero {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {s : StC K}
    (hI : SInv φ sub s) {p : ℕ} {node c : ExprK K} (hn : sub[p]? = some node) (hc : c ∈ node.children)
    (hx : xFreeE c = true) {v : LvlK K s.n} (hg : s.get (posOf sub c) = some v) : s.T.D v = 0 := by
  obtain ⟨k, rfl⟩ := (hI.child hsub hn hc hg).const hx
  exact Risch.StructureK.D_cst _ _

theorem xf_exp_none {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {s : StC K}
    (hI : SInv φ sub s) {p : ℕ} {c : ExprK K} (hn : sub[p]? = some (.exp c)) {v : LvlK K s.n}
    (hg : s.get (posOf sub c) = some v) (hs : spanQS s.T.w (s.T.D v) = none) :
    ∀ node, sub[p]? = some node → xFreeE node = true → False := by
  intro node hn' hx
  rw [hn] at hn'; cases hn'
  rw [child_D_zero (c := c) hsub hI hn (by simp [ExprK.children]) (by simpa [xFreeE] using hx) hg, spanQS_zero] at hs
  cases hs

theorem xf_log_none {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {s : StC K}
    (hI : SInv φ sub s) {p : ℕ} {c : ExprK K} (hn : sub[p]? = some (.log c)) {v : LvlK K s.n}
    (hg : s.get (posOf sub c) = some v) (hs : spanQS s.T.w (s.T.D v / v) = none) :
    ∀ node, sub[p]? = some node → xFreeE node = true → False := by
  intro node hn' hx
  rw [hn] at hn'; cases hn'
  rw [child_D_zero (c := c) hsub hI hn (by simp [ExprK.children]) (by simpa [xFreeE] using hx) hg, zero_div, spanQS_zero] at hs
  cases hs

theorem xf_exp_some {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {s : StC K}
    (hI : SInv φ sub s) {p : ℕ} {c : ExprK K} (hn : sub[p]? = some (.exp c)) {v : LvlK K s.n}
    (hg : s.get (posOf sub c) = some v) {r : Fin s.n → ℚ} (hs : spanQS s.T.w (s.T.D v) = some r)
    (m : List ℤ) :
    ∀ node, sub[p]? = some node → xFreeE node = true →
      AnnXF (AnnC.rwE (K := K) ((List.finRange s.n).map fun j => (r j).num) m) := by
  intro node hn' hx
  rw [hn] at hn'; cases hn'
  rw [child_D_zero (c := c) hsub hI hn (by simp [ExprK.children]) (by simpa [xFreeE] using hx) hg, spanQS_zero] at hs
  cases hs
  simp [AnnXF]

theorem logConstAnn_xf {cf : BCfg K₀ K} {b : BSt K₀ K} {N : ℕ} {k : List ℤ} {κ : K} {a : AnnC K}
    {L' : List (LedgerE K)} {isNew : Bool} (h : logConstAnn cf b N k κ = .ok (a, L', isNew))
    (hk : ∀ z ∈ k, z = 0) : AnnXF a := by
  unfold logConstAnn at h
  dsimp only at h
  repeat' (split at h)
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -, -⟩ := h
       simp only [AnnXF, List.mem_map]
       first
         | exact hk
         | (rintro z ⟨y, hy, rfl⟩; rw [hk y hy]; ring))
    | (cases h; done)
    | skip

theorem xf_logRw {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms) {cf : BCfg K₀ K}
    {b : BSt K₀ K} (hI : SInv φ sub b.s) {p : ℕ} {c : ExprK K} (hn : sub[p]? = some (.log c))
    {v : LvlK K b.s.n} (hg : b.s.get (posOf sub c) = some v) {r : Fin b.s.n → ℚ}
    (hs : spanQS b.s.T.w (b.s.T.D v / v) = some r) {κ : K} {a : AnnC K} {L' : List (LedgerE K)}
    {isNew : Bool}
    (hl : logConstAnn cf b (denL r) ((List.finRange b.s.n).map fun j => ((denL r : ℚ) * r j).num) κ =
      .ok (a, L', isNew)) :
    ∀ node, sub[p]? = some node → xFreeE node = true → AnnXF a := by
  intro node hn' hx
  rw [hn] at hn'; cases hn'
  rw [child_D_zero (c := c) hsub hI hn (by simp [ExprK.children]) (by simpa [xFreeE] using hx) hg, zero_div, spanQS_zero] at hs
  cases hs
  exact logConstAnn_xf hl (by simp)

end StepHelpers

section Fold

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem pushF_fold_nongo (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (p : ℕ)
    (rn : BRun K) : ∀ (ws : List (LW K)) (r : BR K₀ K), (∀ bb, r ≠ .go bb) →
      ws.foldl (pushF cf sub sub0 p rn) r = r
  | [], _, _ => rfl
  | u :: ws, r, hr => by
    rw [List.foldl_cons]
    have : pushF cf sub sub0 p rn r u = r := by
      cases r with
      | go bb => exact absurd rfl (hr bb)
      | _ => rfl
    rw [this]; exact pushF_fold_nongo cf sub sub0 p rn ws r hr

/-- One witness push keeps TB-S8a's invariant and the base. -/
theorem pushF_step_sinv {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {p : ℕ} {rn : BRun K} {u : LW K} {bb0 bb1 : BSt K₀ K}
    (hu : ∃ j a, u = pieceLW j a ∧ j ≤ bb0.s.n ∧ BC.LiftsLv φ j a) (hI : SInv φ sub bb0.s)
    (h : pushF cf sub sub0 p rn (.go bb0) u = .go bb1) :
    SInv φ sub bb1.s ∧ bb1.base = bb0.base ∧ bb0.s.n ≤ bb1.s.n := by
  unfold pushF at h
  dsimp only at h
  split_ifs at h with h0
  · cases h; exact ⟨hI, rfl, le_rfl⟩
  split at h
  · cases h; exact ⟨hI, rfl, le_rfl⟩
  split at h
  · rename_i s' hv
    cases h
    have hn := visitC_genW hv
    refine ⟨visit_SInv hsub hsf hcst hI hv (fun _ _ _ => by simp [AnnXF]) (fun u' hh hu' => ?_), rfl,
      by show bb0.s.n ≤ s'.n; omega⟩
    cases hu'
    exact hu
  · cases h

/-- **The split's witness pushes keep TB-S8a's invariant**, the base, and raise the level. -/
theorem pushF_fold_sinv {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {p : ℕ} {rn : BRun K} (N : ℕ) :
    ∀ (ws : List (LW K)) (bb0 bb : BSt K₀ K),
      (∀ u ∈ ws, ∃ j a, u = pieceLW j a ∧ j ≤ N ∧ BC.LiftsLv φ j a) → N ≤ bb0.s.n →
      SInv φ sub bb0.s → ws.foldl (pushF cf sub sub0 p rn) (.go bb0) = .go bb →
      SInv φ sub bb.s ∧ bb.base = bb0.base ∧ bb0.s.n ≤ bb.s.n
  | [], bb0, bb, _, _, hI, h => by cases h; exact ⟨hI, rfl, le_rfl⟩
  | u :: ws, bb0, bb, hws, hN, hI, h => by
    rw [List.foldl_cons] at h
    have hws' : ∀ u ∈ ws, ∃ j a, u = pieceLW j a ∧ j ≤ N ∧ BC.LiftsLv φ j a :=
      fun u hu => hws u (List.mem_cons_of_mem _ hu)
    cases hst : pushF cf sub sub0 p rn (.go bb0) u with
    | go bb1 =>
      rw [hst] at h
      obtain ⟨j, a, rfl, hj, hl⟩ := hws u (List.mem_cons_self ..)
      obtain ⟨h1, h2, h3⟩ := pushF_step_sinv hsub hsf hcst ⟨j, a, rfl, hj.trans hN, hl⟩ hI hst
      obtain ⟨g1, g2, g3⟩ := pushF_fold_sinv hsub hsf hcst N ws bb1 bb hws' (hN.trans h3) h1 h
      exact ⟨g1, g2.trans h2, h3.trans g3⟩
    | _ =>
      rw [hst, pushF_fold_nongo cf sub sub0 p rn ws _ (fun bb h' => by cases h')] at h
      cases h

end Fold

section Step

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] (φ : K₀ →+* K)

/-- The base invariant: every piece is at a level of the tower and lifts. -/
def BL (b : BSt K₀ K) : Prop := ∀ e ∈ b.base, e.1.1 ≤ b.s.n ∧ BC.LiftsLv φ e.1.1 e.1.2

variable {φ}

theorem BL.mono {b b' : BSt K₀ K} (h : BL φ b) (hn : b.s.n ≤ b'.s.n) (hb : b'.base = b.base) :
    BL φ b' := fun e he => by
  rw [hb] at he
  exact ⟨(h e he).1.trans hn, (h e he).2⟩

theorem apply_n_ge {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b') : b.s.n ≤ b'.s.n := by
  rw [visitC_n (apply_fields h).1]; omega

theorem logRw_sinv {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K} (hn : sub[p]? = some (.log c))
    (hI : SInv φ sub b.s) (hB : BL φ b) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    SInv φ sub b'.s ∧ BL φ b' := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    refine ⟨apply_sinv hsub hsf hcst hI h
      (xf_logRw hsub hI hn ‹b.s.get (posOf sub c) = some _› ‹spanQS _ (_ / _) = some _›
        ‹logConstAnn _ _ _ _ _ = Except.ok _›)
      (fun u hh ha => by
        obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
        rw [hrw] at ha
        cases ha),
      hB.mono (apply_n_ge h) (apply_base h)⟩

theorem liftsLv_X (n : ℕ) : BC.LiftsLv φ (n + 1) (CPolynomial.X : Poly (LvlK K n)) :=
  ⟨CPolynomial.X, by
    apply CPolynomial.toPoly_injective
    rw [polyMapF_toPoly, CPolynomial.X_toPoly, CPolynomial.X_toPoly, Polynomial.map_X]⟩

end Step

section SplitStep

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- A log argument off the span (so not `x`-free) is a nonzero constant times a lift. -/
theorem log_arg_F {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ x ∈ sub, (sfShape x).2 = true) {s : StC K} (hI : SInv φ sub s) {p : ℕ} {c : ExprK K}
    (hn : sub[p]? = some (.log c)) {v : LvlK K s.n} (hg : s.get (posOf sub c) = some v)
    (hs : spanQS s.T.w (s.T.D v / v) = none) (hv : v ≠ 0) :
    ∃ v₀ k, k ≠ 0 ∧ v = LvlK.cst s.n k * LvlK.mapRH φ s.n v₀ := by
  by_cases hx : xFreeE (ExprK.log c) = true
  · exact (xf_log_none hsub hI hn hg hs _ hn hx).elim
  simp only [Bool.not_eq_true] at hx
  have hcb := (shape_log hx).2 (hsf _ (List.mem_of_getElem? hn))
  obtain ⟨v₀, k, hvk⟩ := (hI.child hsub hn (by simp [ExprK.children]) hg).F hcb
  exact ⟨v₀, k, fun hk => hv (by rw [hvk, hk, map_zero, zero_mul]), hvk⟩

/-- **The split of such an argument over a lifted base** keeps the base lifted (and at levels of the
tower), and its witnesses are lifted pieces at those levels. -/
theorem split_lifts {b : BSt K₀ K} (hB : BL φ b) {v : LvlK K b.s.n} (hv : v ≠ 0) {v₀ : LvlK K₀ b.s.n}
    {k : K} (hk : k ≠ 0) (hvk : v = LvlK.cst b.s.n k * LvlK.mapRH φ b.s.n v₀) :
    (∀ e ∈ (splitIn b.base (decompLv b.s.n v).1).1, e.1.1 ≤ b.s.n ∧ BC.LiftsLv φ e.1.1 e.1.2) ∧
      ∃ wsP : List (Piece K), (splitIn b.base (decompLv b.s.n v).1).2 =
        wsP.map (fun pc => pieceLW pc.1 pc.2) ∧ ∀ pc ∈ wsP, pc.1 ≤ b.s.n ∧ BC.LiftsLv φ pc.1 pc.2 := by
  have hl := BC.decompLv_lifts φ b.s.n k hk v₀
  rw [← LvlK.mapRH_coe, ← hvk] at hl
  have hlev := (decompLv_spec b.s.n v hv).1
  refine BC.splitIn_closed (fun j a => j ≤ b.s.n ∧ BC.LiftsLv φ j a)
    (fun j B q hB' hq => ?_) _ _ hB (fun x hx => ⟨(hlev x hx).1, hl x hx⟩)
  obtain ⟨g1, g2, g3⟩ := BC.insertLv_lifts φ j B q (fun e he => (hB' e he).2) hq.2
  exact ⟨fun e he => ⟨hq.1, g1 e he⟩, fun x hx => ⟨hq.1, g2 x hx⟩, fun x hx => ⟨hq.1, g3 x hx⟩⟩

end SplitStep

section StepMain

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- **Every builder step keeps TB-S8a's invariant** (`SInv`, `BL`). -/
theorem bstep_go_sinv {cf : BCfg K₀ K} {rn : BRun K} {e : ExprK K} {sub : List (ExprK K)}
    (hsub : sub = e.subterms) (hsf : ∀ x ∈ sub, (sfShape x).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀) {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} (hI : SInv φ sub b.s) (hB : BL φ b) (h : bstep cf rn sub sub0 b p = .go b') :
    SInv φ sub b'.s ∧ BL φ b' := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals try have hfold := ‹List.foldl _ _ _ = BR.go _›
  all_goals first
    | exact ⟨apply_sinv hsub hsf hcst hI h (fun _ _ _ => trivial) (fun _ _ ha => nomatch ha),
        hB.mono (apply_n_ge h) (apply_base h)⟩
    | exact logRw_sinv hsub hsf hcst ‹sub[p]? = some (.log _)› hI hB h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact ⟨apply_sinv hsub hsf hcst hI h
        (fun nd hn hx => (xf_log_none hsub hI ‹sub[p]? = some (.log _)› ‹b.s.get (posOf sub _) = some _›
          ‹spanQS _ (_ / _) = none› nd hn hx).elim) (fun _ _ ha => nomatch ha),
        hB.mono (apply_n_ge h) (apply_base h)⟩
    | exact ⟨apply_sinv hsub hsf hcst hI h
        (xf_exp_some hsub hI ‹sub[p]? = some (.exp _)› ‹b.s.get (posOf sub _) = some _›
          ‹spanQS _ (b.s.T.D _) = some _› _) (fun _ _ ha => nomatch ha),
        hB.mono (apply_n_ge h) (apply_base h)⟩
    | (cases h
       have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
       have hn1 : _ = _ := visitC_n (apply_fields hap).1
       have hS := apply_sinv hsub hsf hcst hI hap
          (fun nd hn hx => (xf_exp_none hsub hI ‹sub[p]? = some (.exp _)›
            ‹b.s.get (posOf sub _) = some _› ‹spanQS _ _ = none› nd hn hx).elim)
          (fun u hh ha => by
            rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> (rw [hm] at ha; cases ha))
       have hn2 := apply_n_ge hap
       have hb2 := apply_base hap
       refine ⟨hS, fun x hx => ?_⟩
       · rw [show _ = _ from hb2] at hx
         rcases List.mem_append.mp hx with hx | hx
         · exact ⟨(hB x hx).1.trans hn2, (hB x hx).2⟩
         · rw [List.mem_singleton] at hx
           subst hx
           refine ⟨?_, liftsLv_X _⟩
           show b.s.n + 1 ≤ _
           rw [hn1]
           rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;> simp [hm, AnnC.pushes])
    | skip
  -- the single-piece split
  all_goals first
    | (obtain ⟨v₀, k, hk, hvk⟩ := log_arg_F hsub hsf hI ‹sub[p]? = some (.log _)›
         ‹b.s.get (posOf sub _) = some _› ‹spanQS _ (_ / _) = none› (by assumption)
       obtain ⟨g1, -⟩ := split_lifts hB (by assumption) hk hvk
       refine ⟨apply_sinv hsub hsf hcst hI h
          (fun nd hn hx => (xf_log_none hsub hI ‹sub[p]? = some (.log _)›
            ‹b.s.get (posOf sub _) = some _› ‹spanQS _ (_ / _) = none› nd hn hx).elim)
          (fun _ _ ha => nomatch ha), fun x hx => ?_⟩
       rw [apply_base h] at hx
       exact ⟨(g1 x hx).1.trans (apply_n_ge h), (g1 x hx).2⟩)
    | skip
  -- the split's pushes, then the rewrite
  all_goals
    obtain ⟨v₀, k, hk, hvk⟩ := log_arg_F hsub hsf hI ‹sub[p]? = some (.log _)›
      ‹b.s.get (posOf sub _) = some _› ‹spanQS _ (_ / _) = none› (by assumption)
    obtain ⟨g1, wsP, hws, g2⟩ := split_lifts hB (by assumption) hk hvk
    have hfold' : List.foldl (pushF cf sub sub0 p rn) _ _ = _ := hfold
    rw [hws] at hfold'
    obtain ⟨f1, f2, f3⟩ := pushF_fold_sinv hsub hsf hcst b.s.n _ _ _
      (fun u hu => by
        obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hu
        exact ⟨pc.1, pc.2, rfl, (g2 pc hpc).1, (g2 pc hpc).2⟩) (by exact le_rfl) (by exact hI) hfold'
    refine logRw_sinv hsub hsf hcst ‹sub[p]? = some (.log _)› f1 (fun x hx => ?_) h
    rw [f2] at hx
    exact ⟨(g1 x hx).1.trans f3, (g1 x hx).2⟩

end StepMain

section Assembly

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- The checked tower is the walk's; with a descent, it is the image of the descent's tower. -/
theorem repOfC_tower {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) :
    ∃ s, walkC σ c.ledger e.subterms c.visit = .ok s ∧
      (⟨o.n, o.T⟩ : Σ n, TowerK K n) = ⟨s.n, s.T⟩ ∧
      (c.descent = none ∨ ∃ T₀ : TowerK K₀ s.n, towEq (TowerK.mapF ι T₀) s.T = true) := by
  unfold repOfC at h
  by_cases h1 : σ.length = J
  swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2 : ledgerOK J c.ledger = true
  swap; · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2' : exactOK c.ledger c.visit = true
  swap; · simp [h1, h2, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  cases hw : walkC σ c.ledger e.subterms c.visit with
  | error m => simp [h1, h2, h2', hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  | ok s =>
    by_cases h3 : s.val.length = e.subterms.length
    swap; · simp [h1, h2, h2', hw, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    cases hv : s.get (e.subterms.length - 1) with
    | none => simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    | some v =>
      simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure, StC.getE] at h
      split at h
      · rename_i hdc
        split_ifs at h; cases h; exact ⟨s, rfl, rfl, .inl hdc⟩
      · rename_i d hdc
        split_ifs at h with hn h4
        cases h
        refine ⟨s, rfl, rfl, .inr ⟨hn ▸ d.T₀, by simpa using h4⟩⟩

/-- `towEq` with a coefficient image: every `wⱼ` lifts. -/
theorem towEq_lift (φ : K₀ →+* K) {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n}
    (h : towEq (TowerK.mapF φ T₀) T = true) : ∀ j, ∃ w₀, LvlK.mapF φ n w₀ = T.w j := by
  intro j
  refine ⟨T₀.w j, ?_⟩
  rw [← TowerK.mapF_w, (towEq_spec h).2 j]

theorem pickC_mem {cf : BCfg K₀ K} {e₀ : ExprK K₀} :
    ∀ (cs : List (RepCertC K₀ K)) (i : ℕ) (m : Option String) (c : RepCertC K₀ K),
      (pickC cf e₀ cs i m).1 = .ok c → c ∈ cs
  | [], i, m, c, h => by simp [pickC] at h
  | c' :: cs, i, m, c, h => by
    unfold pickC at h
    cases hr : repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c' with
    | ok o => rw [hr] at h; simp only [Except.ok.injEq] at h; subst h; exact List.mem_cons_self ..
    | error m' => rw [hr] at h; exact List.mem_cons_of_mem _ (pickC_mem cs _ _ c h)

end Assembly

section Transfer

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

theorem xFreeE_mapC (φ : K₀ → K) (e : ExprK K₀) : xFreeE (e.mapC φ) = xFreeE e := by
  induction e <;> simp_all [ExprK.mapC, xFreeE]

theorem hasELE_mapC (φ : K₀ → K) (e : ExprK K₀) : hasELE (e.mapC φ) = hasELE e := by
  induction e <;> simp_all [ExprK.mapC, hasELE]

/-- `sfShape` ignores the constants. -/
theorem sfShape_mapC (φ : K₀ → K) (e : ExprK K₀) : sfShape (e.mapC φ) = sfShape e := by
  induction e with
  | x => rfl
  | cst c => rfl
  | add a b iha ihb => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, iha, ihb] <;> rfl
  | mul a b iha ihb => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, iha, ihb] <;> rfl
  | neg a ih => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, ih] <;> rfl
  | inv a ih => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, ih] <;> rfl
  | zpow a z ih => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, ih] <;> rfl
  | exp a ih => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, ih] <;> rfl
  | log a ih => simp only [ExprK.mapC, sfShape, xFreeE, hasELE, xFreeE_mapC, hasELE_mapC, ih] <;> rfl

theorem sfShape_xfree_snd {e : ExprK K} (h : xFreeE e = true) : (sfShape e).2 = true := by
  cases e <;> simp_all [sfShape, xFreeE]

theorem xFreeE_sub {e : ExprK K} (h : xFreeE e = true) : ∀ x ∈ e.subterms, xFreeE x = true := by
  induction e with
  | x => simp [xFreeE] at h
  | cst c => intro x hx; simp [ExprK.mem_subterms, ExprK.allSub] at hx; subst hx; rfl
  | add a b iha ihb =>
    simp only [xFreeE, Bool.and_eq_true] at h
    intro x hx
    rcases ExprK.mem_subterms_add.mp hx with rfl | hx | hx
    · simp [xFreeE, h.1, h.2]
    · exact iha h.1 x hx
    · exact ihb h.2 x hx
  | mul a b iha ihb =>
    simp only [xFreeE, Bool.and_eq_true] at h
    intro x hx
    rcases ExprK.mem_subterms_mul.mp hx with rfl | hx | hx
    · simp [xFreeE, h.1, h.2]
    · exact iha h.1 x hx
    · exact ihb h.2 x hx
  | zpow a z ih =>
    intro x hx
    rcases (ExprK.mem_subterms_unary (f := fun y => ExprK.zpow y z) rfl).mp hx with rfl | hx
    · exact h
    · exact ih h x hx
  | neg a ih | inv a ih | exp a ih | log a ih =>
    intro x hx
    rcases (ExprK.mem_subterms_unary rfl).mp hx with rfl | hx
    · exact h
    · exact ih h x hx

/-- **`sfIn` holds at every subterm.** -/
theorem sfIn_sub {e : ExprK K} (h : (sfShape e).2 = true) : ∀ x ∈ e.subterms, (sfShape x).2 = true := by
  by_cases hx : xFreeE e = true
  · exact fun x hm => sfShape_xfree_snd (xFreeE_sub hx x hm)
  simp only [Bool.not_eq_true] at hx
  induction e with
  | x => intro y hy; simp [ExprK.mem_subterms, ExprK.allSub] at hy; subst hy; rfl
  | cst c => simp [xFreeE] at hx
  | add a b iha ihb =>
    have h' := h
    simp only [sfShape, hx, Bool.false_eq_true, if_false, Bool.and_eq_true] at h'
    intro y hy
    rcases ExprK.mem_subterms_add.mp hy with rfl | hy | hy
    · exact h
    · by_cases hxa : xFreeE a = true
      · exact sfShape_xfree_snd (xFreeE_sub hxa y hy)
      · exact iha h'.1 (by simpa using hxa) y hy
    · by_cases hxb : xFreeE b = true
      · exact sfShape_xfree_snd (xFreeE_sub hxb y hy)
      · exact ihb h'.2 (by simpa using hxb) y hy
  | mul a b iha ihb =>
    have h' := h
    simp only [sfShape, hx, Bool.false_eq_true, if_false, Bool.and_eq_true] at h'
    intro y hy
    rcases ExprK.mem_subterms_mul.mp hy with rfl | hy | hy
    · exact h
    · by_cases hxa : xFreeE a = true
      · exact sfShape_xfree_snd (xFreeE_sub hxa y hy)
      · exact iha h'.1 (by simpa using hxa) y hy
    · by_cases hxb : xFreeE b = true
      · exact sfShape_xfree_snd (xFreeE_sub hxb y hy)
      · exact ihb h'.2 (by simpa using hxb) y hy
  | zpow a z ih =>
    have h' := h
    simp only [sfShape, hx, Bool.false_eq_true, if_false] at h'
    intro y hy
    rcases (ExprK.mem_subterms_unary (f := fun w => ExprK.zpow w z) rfl).mp hy with rfl | hy
    · exact h
    · by_cases hxa : xFreeE a = true
      · exact sfShape_xfree_snd (xFreeE_sub hxa y hy)
      · exact ih h' (by simpa using hxa) y hy
  | neg a ih | inv a ih | exp a ih | log a ih =>
    have h' := h
    simp only [sfShape, hx, Bool.false_eq_true, if_false, Bool.and_eq_true] at h'
    have ha : (sfShape a).2 = true := by
      first
        | exact h'
        | exact h'.1
    intro y hy
    rcases (ExprK.mem_subterms_unary rfl).mp hy with rfl | hy
    · exact h
    · by_cases hxa : xFreeE a = true
      · exact sfShape_xfree_snd (xFreeE_sub hxa y hy)
      · exact ih ha (by simpa using hxa) y hy

end Transfer

section Theorem

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- **The invariant along a pass.** -/
theorem bpass_go_sinv {cf : BCfg K₀ K} {rn : BRun K} {e : ExprK K} {sub : List (ExprK K)}
    (hsub : sub = e.subterms) (hsf : ∀ x ∈ sub, (sfShape x).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀) {sub0 : List (ExprK K₀)} :
    ∀ (ps : List ℕ) (b b' : BSt K₀ K), SInv φ sub b.s → BL φ b →
      bpass.go cf rn sub sub0 ps b = .go b' → SInv φ sub b'.s ∧ BL φ b'
  | [], b, b', hI, hB, h => by rw [bpass.go] at h; cases h; exact ⟨hI, hB⟩
  | p :: ps, b, b', hI, hB, h => by
    rw [bpass.go] at h
    cases hst : bstep cf rn sub sub0 b p with
    | go b1 =>
      rw [hst] at h
      obtain ⟨h1, h2⟩ := bstep_go_sinv hsub hsf hcst hI hB hst
      exact bpass_go_sinv hsub hsf hcst ps b1 b' h1 h2 h
    | _ => rw [hst] at h; cases h

/-- Pass 1's ledger flags are its own, and its walk replays to its state. -/
theorem pass1_replay (cf : BCfg K₀ K) (rn : BRun K) (e₀ : ExprK K₀) {b1 : BSt K₀ K}
    (h : bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []) = .go b1) :
    setFlags b1.L b1.anns b1.L = b1.L ∧
      walkC cf.σ b1.L (e₀.mapC cf.ι).subterms b1.anns = .ok b1.s := by
  set sub := (e₀.mapC cf.ι).subterms
  have h0 : P1Inv cf sub [] (⟨StC.init, [], [], [], [], [], [], (some [] : Option (List (LedgerE K₀))).map
      fun L0 => (StC.init, [], L0), []⟩ : BSt K₀ K) :=
    ⟨rfl, ⟨Nat.zero_le _, fun i e he => by simp at he, fun e he => by simp at he,
      fun i hi => by simp at hi⟩, IsRegularTowerK.base, rfl⟩
  unfold bpass at h
  obtain ⟨hw, ⟨-, -, hdat, hlone⟩, -, -⟩ := bpass_go_p1 cf rn sub e₀.subterms _ [] _ _ h0 h
  refine ⟨setFlags_self fun i e he j c bb ab hab => ?_, hw⟩
  subst hab
  have hmem : LedgerE.logK j c bb ab ∈ b1.L := List.mem_of_getElem? he
  have hi : i < b1.L.length := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨(hdat _ hmem j c bb ab rfl).1, oddLone_of_loneAt (hlone i hi (by simp [isLogAt, he]))⟩

theorem cst_mem_mapC {φ' : K₀ → K} (hφ : Function.Injective φ') {e₀ : ExprK K₀} {c : K}
    (h : ExprK.cst c ∈ (e₀.mapC φ').subterms) : ∃ c₀, c = φ' c₀ := by
  rw [subterms_mapC hφ] at h
  obtain ⟨x, -, hx⟩ := List.mem_map.mp h
  cases x <;> simp [ExprK.mapC] at hx
  exact ⟨_, hx.symm⟩

end Theorem

end Risch.TB.SF

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I SF

/-- **TB-S8a's core (ADR 0063 step 2: factored out of TB-S8a).** If every `go` end of pass 1 from a
reached choice has a tower lifting from `K₀`, every built certificate's checked tower does: a
certificate with a descent passes `towEq` against the descent's image (`repOfC_tower`, `towEq_lift`);
one without is pass 1's (the fallback's candidates), whose checked tower is pass 1's
(`pass1_replay`). -/
theorem towerSF_of_pass (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hP : ∀ rn b1, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn →
      bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms [] [] (some [])
        = .go b1 →
      ∀ j : Fin b1.s.n, ∃ w₀ : LvlK (FQ k) b1.s.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι b1.s.n w₀ = b1.s.T.w j)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j := by
  obtain ⟨s, hw, hT, hd⟩ := repOfC_tower h
  suffices hs : ∀ j : Fin s.n, ∃ w₀ : LvlK (FQ k) s.n,
      LvlK.mapF (cfFQ rep k (nEL e₀)).ι s.n w₀ = s.T.w j by
    have key : ∀ x : Σ n, TowerK (FQ (k + nEL e₀)) n, x = ⟨s.n, s.T⟩ →
        ∀ j : Fin x.1, ∃ w₀ : LvlK (FQ k) x.1, LvlK.mapF (cfFQ rep k (nEL e₀)).ι x.1 w₀ = x.2.w j := by
      rintro x rfl; exact hs
    exact key ⟨o.n, o.T⟩ hT
  rcases hd with hd | ⟨T₀, htow⟩
  swap
  · exact towEq_lift (liftHom k (nEL e₀)) htow
  set sub := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms with hsubdef
  unfold buildFQ buildC buildCT at hb
  dsimp only at hb
  rcases loopA_spec (cf := cfFQ rep k (nEL e₀)) (sub := sub) (sub0 := e₀.subterms) (fuelOf e₀) {} false
      BSt.init .init with ⟨bb, hf⟩ | ⟨bb, hf⟩ | ⟨hrn, hbp, hgf⟩
  · split at hb
    · rename_i hla; rw [hla] at hf; cases hf; split_ifs at hb <;> simp at hb
    all_goals (rename_i hla; rw [hla] at hf; cases hf)
  · split at hb
    · rename_i hla; rw [hla] at hf; cases hf; split_ifs at hb <;> simp at hb
    all_goals (rename_i hla; rw [hla] at hf; cases hf)
  split at hb
  · split_ifs at hb <;> simp at hb
  all_goals first
    | (rename_i hla; rw [hla] at hgf; exact hgf.elim)
    | skip
  rename_i b1 rn tw hla
  rw [hla] at hbp hrn
  have hcand : c.visit = b1.anns ∧ c.ledger = setFlags b1.L b1.anns b1.L := by
    have hmem : c ∈ [b1.cert (cfFQ rep k (nEL e₀)) sub,
        { b1.cert (cfFQ rep k (nEL e₀)) sub with descent := none }] ∨
        ∃ c2 : RepCertC (FQ k) (FQ (k + nEL e₀)), c2.descent.isSome ∧
          c ∈ [c2, b1.cert (cfFQ rep k (nEL e₀)) sub,
            { b1.cert (cfFQ rep k (nEL e₀)) sub with descent := none }] := by
      split_ifs at hb
      · exact .inl (pickC_mem _ _ _ _ hb)
      · split at hb
        · split_ifs at hb with hds
          · exact .inr ⟨_, (Bool.and_eq_true _ _ ▸ hds).1, pickC_mem _ _ _ _ hb⟩
          · exact .inl (pickC_mem _ _ _ _ hb)
        · exact .inl (pickC_mem _ _ _ _ hb)
    rcases hmem with hmem | ⟨c2, hc2, hmem⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · rw [hd] at hc2; cases hc2
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  obtain ⟨hfl, hrep⟩ := pass1_replay (cfFQ rep k (nEL e₀)) rn e₀ hbp
  rw [hcand.1, hcand.2, hfl] at hw
  rw [hrep] at hw
  cases hw
  exact hP rn b1 hrn hbp

/-- **TB-S8a on `sfIn` inputs** (the ADR 0055 statement's proof; ADR 0063 S2-S2 widens the class in
`Risch.TB.NL.TowerSF`): every builder step keeps a lifting `K₀` tower (`bstep_go_sinv`: the `sfShape`
classes of the walk's values, the split's witnesses lifted by base change). -/
theorem sfIn_towerSF_sf (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (hsf : sfIn e₀ = true)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j := by
  refine towerSF_of_pass rep k e₀ (fun rn b1 _ hbp => ?_) c hb o h
  have hι : Function.Injective (cfFQ rep k (nEL e₀)).ι := (liftHom k (nEL e₀)).injective
  set sub := (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms with hsubdef
  have hsf' : ∀ x ∈ sub, (sfShape x).2 = true :=
    sfIn_sub (by rw [sfShape_mapC]; exact hsf)
  have hcst : ∀ cc, ExprK.cst cc ∈ sub → ∃ c₀, cc = liftHom k (nEL e₀) c₀ :=
    fun cc hm => cst_mem_mapC hι hm
  have hinit : SInv (liftHom k (nEL e₀)) sub (StC.init : StC (FQ (k + nEL e₀))) :=
    ⟨⟨.base, .base⟩, fun pv hpv => absurd hpv (List.not_mem_nil)⟩
  unfold bpass at hbp
  obtain ⟨⟨T₀, hT₀⟩, -⟩ := (bpass_go_sinv hsubdef hsf' hcst _ _ _ hinit
    (fun x hx => by simp at hx) hbp).1
  intro j
  exact ⟨T₀.w j, by rw [hT₀.w j, LvlK.mapRH_coe]; rfl⟩

end Risch.TB
