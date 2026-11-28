import Risch.TB.BaseChange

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

end Risch.TB.SF
