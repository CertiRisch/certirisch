import Risch.QLog.Basic
import Risch.P11b.Exec
import Risch.TowerK.Check
import Risch.Exp.Spec.OracleNo

/-!
# E1b-K (ADR 0051, K1 over `K₀`): the drivers' questions over `K₀`, the level facts

Ports over `TowerK K₀` of the ℚ support lemmas K1 uses: the questions each exp-level stage asks
(`Risch.P11b`'s S5a–c, S8c), `liFromParam`'s questions, and regularity's two consequences at a
level (no new constants in the model; `Db` is not a radical's log-derivative). With `PLDQ.K0Log`
(E1b-K-D1, signed off 2026-12-02) and its behaviour under `liftK` and `askAtK`.
-/

namespace Risch.S2b.K1

open Risch Risch.Run Risch.Exp Risch.P11b Risch.QLog Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false


section D1
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **E1b-K-D1** (K1-D2 over `K₀`; signed off 2026-12-02). A question's `α` is in `K₀`-log form in
the level of its step. -/
def _root_.Risch.PLDQ.K0Log {n : ℕ} {T : TowerK K₀ n} (q : PLDQ T) : Prop :=
  letI : Differential (LvlK K₀ q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsK₀LogForm (LvlK.cst q.j) q.α

end D1

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

theorem k0log_liftK {n : ℕ} {T : TowerK K₀ n} (s : StepK K₀ n) (q : PLDQ T) :
    (q.liftK s).K0Log ↔ q.K0Log := by
  unfold PLDQ.K0Log PLDQ.liftK
  simp only
  rw [TowerK.prefix_snoc_of_le T s q.j (by have := q.hj; omega)]

theorem k0log_askAtK {n : ℕ} (T : TowerK K₀ n) (b α : LvlK K₀ n) (site : Site) (bound : ℤ)
    (inst : Option (Poly (LvlK K₀ n) × Poly (LvlK K₀ n) × Poly (LvlK K₀ n))) :
    (askAtK T b α site bound inst).K0Log ↔
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) := by
  unfold PLDQ.K0Log askAtK
  simp only
  rw [TowerK.prefix_snoc_of_le T (.exp b) n le_rfl, TowerK.prefix_self]

/-! ## The questions of the exp-level stages (S5a–c, S8c over `K₀`) -/

section ExpTop
variable {n : ℕ} (orc : ElemOracleFamK K₀) (T' : TowerK K₀ n) (b0 : LvlK K₀ n)

theorem sdStageK_questions {m : ℕ} (F : ExpNDK K₀ n m) {nS : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : sdStageK orc T' b0 F = some (nS, qs)) :
    ∀ q ∈ qs, ∃ α, F.alphaSD = some α ∧ orc T' (T'.D b0) α = .undecided ∧
      q = askAtK T' b0 α .pSpecialDenom F.n0 := by
  intro q hq
  unfold sdStageK at h
  split at h
  · rename_i α hα
    split at h
    · split_ifs at h; cases h; simp at hq
    · cases h; simp at hq
    · rename_i hu
      cases h
      exact ⟨α, hα, hu, List.mem_singleton.mp hq⟩
  · cases h; simp at hq

theorem bdStageK_questions {m : ℕ} (E : ExpBDK K₀ n m) {nD : ℤ}
    {qs : List (PLDQ (T'.snoc (.exp b0)))} (h : bdStageK orc T' b0 E = some (nD, qs)) :
    ∀ q ∈ qs, ∃ α, E.alphaDB = some α ∧ orc T' (T'.D b0) α = .undecided ∧
      q = askAtK T' b0 α .pDegreeBound E.nD0 := by
  intro q hq
  unfold bdStageK at h
  split at h
  · rename_i α hα
    split at h
    · split_ifs at h; cases h; simp at hq
    · cases h; simp at hq
    · rename_i hu
      cases h
      exact ⟨α, hα, hu, List.mem_singleton.mp hq⟩
  · cases h; simp at hq

end ExpTop

theorem logDeriv3K_exp_questions {n : ℕ} (orc : ElemOracleFamK K₀) (T' : TowerK K₀ n)
    (b0 : LvlK K₀ n) (α : LvlK K₀ (n + 1)) (r : LogDerivAns (LvlK K₀ (n + 1)))
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : logDeriv3K orc (T'.snoc (.exp b0)) α = some (r, qs)) :
    ∀ q ∈ qs, ∃ α₀, ldAlpha0K T' b0 α = some α₀ ∧ orc T' (T'.D b0) α₀ = .undecided ∧
      q = askAtK T' b0 α₀ .logDeriv 0 := by
  intro q hq
  simp only [logDeriv3K] at h
  unfold ldAlpha0K
  split at h
  · rename_i z₁ rp hs
    rw [hs]
    dsimp only
    split_ifs at h with hd
    · cases h; simp at hq
    · split at h
      · split_ifs at h; cases h; simp at hq
      · cases h; simp at hq
      · rename_i hu
        cases h
        exact ⟨rp.coeff 0, by simp [hd], hu, List.mem_singleton.mp hq⟩
  · cases h; simp at hq
  · cases h

/-- `liFromParamK`'s questions are the parametric answer's (or none). -/
theorem liFromParamK_qs {K : Type} [Field K] [DecidableEq K] [CharZero K] (rd : K → Option ℚ)
    {Q : Type} (ans : Option (ParamRdeAns K 2 × List Q)) (r : LIAnswer K) (qs : List Q)
    (h : liFromParamK rd ans = some (r, qs)) : qs = [] ∨ ∃ a, ans = some (a, qs) := by
  unfold liFromParamK at h
  split at h
  · cases h
  rename_i a qs'
  split at h
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr ⟨a, rfl⟩

/-! ## Regularity at a level -/

/-- **No new constants in the model** from a regular tower over `K₀`: `Dt = tp` at the top. -/
theorem hnc_of_regularK {n : ℕ} (T' : TowerK K₀ n) (s : StepK K₀ n)
    (hreg : IsRegularTowerK (T'.snoc s)) (tp : Poly (LvlK K₀ n))
    (htp : ∀ f : LvlK K₀ (n + 1), (T'.snoc s).D f =
      (letI : Differential (LvlK K₀ n) := ⟨T'.D⟩; toLK (Frac.derivation tp (ofLK f)))) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    ModelNoNewConstants (CompPoly.CPolynomial.toPoly tp) := by
  let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
  intro y hy
  obtain ⟨f, rfl⟩ := Frac.toRF_surjective y
  have hD : (T'.snoc s).D (toLK f) = 0 := by
    rw [htp]
    show toLK (Frac.derivation tp f) = toLK 0
    congr 1
    apply Frac.toRF_injective
    show Frac.toRF (Frac.derivation tp f) = Frac.toRF (0 : Frac (LvlK K₀ n))
    rw [Frac.toRF_derivation, Frac.toRF_zero, Frac.tpRF, ← monomialDerivation_apply]
    exact hy
  obtain ⟨c, hc⟩ := hreg _ hD
  refine ⟨LvlK.cst n c, ?_⟩
  have : f = Frac.C (LvlK.cst n c) := hc
  rw [this, Frac.toRF_C, RatFunc.algebraMap_eq_C]

/-- An exp step of a regular tower over `K₀`: `Db` is not a radical's logarithmic derivative
(the port of `not_radical_of_regular_exp`). -/
theorem not_radical_of_regular_expK {n : ℕ} (T' : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg : IsRegularTowerK (T'.snoc (.exp b))) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    ¬ IsLogDerivRadical (T'.D b) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  rintro ⟨N, v, hN, hv, h⟩
  -- WLOG `N > 0`: replace `(N, v)` by `(−N, v⁻¹)`
  obtain ⟨M, w, hM, hw, hMw⟩ : ∃ (M : ℕ) (w : LvlK K₀ n), 0 < M ∧ w ≠ 0 ∧
      (M : LvlK K₀ n) * T'.D b = T'.D w / w := by
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · refine ⟨N.natAbs, v⁻¹, by omega, inv_ne_zero hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : LvlK K₀ n) = -(N : LvlK K₀ n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = -N := by omega
        rw [← Int.cast_natCast, e, Int.cast_neg]
      have h2 := Risch.Exp.OracleSpec.logDeriv_inv' v
      simp only [Differential.logDeriv] at h2 h
      rw [h1, neg_mul, h]; exact h2.symm
    · refine ⟨N.natAbs, v, by omega, hv, ?_⟩
      have h1 : ((N.natAbs : ℕ) : LvlK K₀ n) = (N : LvlK K₀ n) := by
        have e : ((N.natAbs : ℕ) : ℤ) = N := by omega
        rw [← Int.cast_natCast, e]
      rw [h1]; exact h
  -- `W = θᴹ/w` is a constant
  letI : Differential (Frac (LvlK K₀ n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b) * CompPoly.CPolynomial.X)⟩
  have hX : (Frac.X : Frac (LvlK K₀ n)) ≠ 0 := Frac.X_ne_zero
  have hCw : (Frac.C w⁻¹ : Frac (LvlK K₀ n)) ≠ 0 := (_root_.map_ne_zero _).mpr (inv_ne_zero hw)
  have hW0 : Differential.logDeriv (Frac.X ^ M * Frac.C w⁻¹ : Frac (LvlK K₀ n)) = 0 := by
    have hm := Differential.logDeriv_mul _ _ (pow_ne_zero M hX) hCw
    have hp := Differential.logDeriv_pow M (Frac.X : Frac (LvlK K₀ n))
    rw [hm, hp]
    have e1 : Differential.logDeriv (Frac.X : Frac (LvlK K₀ n)) = Frac.C (T'.D b) := by
      show Frac.derivation _ Frac.X / Frac.X = _
      rw [Frac.derivation_X_of_C_mul_X, mul_div_cancel_right₀ _ hX]
    have e2 : Differential.logDeriv (Frac.C w⁻¹ : Frac (LvlK K₀ n)) = Frac.C (T'.D w⁻¹ / w⁻¹) := by
      show Frac.derivation _ (Frac.C w⁻¹) / Frac.C w⁻¹ = _
      rw [Frac.derivation_C, map_div₀]; rfl
    have e3 : T'.D w⁻¹ / w⁻¹ = -(T'.D w / w) := by
      have := Risch.Exp.OracleSpec.logDeriv_inv' (F := LvlK K₀ n) w
      simp only [Differential.logDeriv] at this
      exact this
    rw [e1, e2, e3, ← hMw, map_neg, map_mul, map_natCast]
    ring
  have hDW : (T'.snoc (.exp b)).D (toLK (Frac.X ^ M * Frac.C w⁻¹)) = 0 := (Differential.logDeriv_eq_zero _).mp hW0
  obtain ⟨q, hq⟩ := hreg _ hDW
  -- `θᴹ = q·w`, a constant: impossible
  have hq' : (Frac.X ^ M : Frac (LvlK K₀ n)) = Frac.C (LvlK.cst n q * w) := by
    have : (Frac.X ^ M * Frac.C w⁻¹ : Frac (LvlK K₀ n)) * Frac.C w = Frac.C (LvlK.cst n q * w) := by
      rw [map_mul]; exact congrArg (· * Frac.C w) hq
    rw [← this, mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, mul_one]
  have h3 := congrArg Frac.toRF hq'
  rw [Frac.toRF_npow, Frac.toRF_X, Frac.toRF_C, ← RatFunc.algebraMap_X, ← map_pow,
    ← RatFunc.algebraMap_C] at h3
  have h4 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ h3)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h4
  omega


end Risch.S2b.K1
