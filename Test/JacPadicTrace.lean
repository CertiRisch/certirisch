import Risch

-- ADR 0023 stage J1–J4: controls ported from the spike (`spike/jacobian` `1791087`, `lean/TinyAbel/TraceTests.lean`).

/-!
# Controls for the residue theorem (`residue_one_disc`)

All controls use `p = 3`, `f = 1`, `Y = Yinv = 1` (`Y² = f`), `D = t`, `e = j = 1`. The lemma
does not need `f` squarefree or of odd degree, so `f = 1` keeps the branch explicit. Each control
violates exactly one hypothesis, and the residue is nonzero.

| control | `g` | `H` | `a` | `b` | violated | residue |
|---|---|---|---|---|---|---|
| `rH` | 0 | 1 | `t + 1` | 1 | `hH` (`ω` not holomorphic at `∞`) | 2 |
| `rB` | 1 | 1 | `t + 1` | 1 | `hab` (`φ` has a pole at `∞`: `deg b > e - g - 1`) | 2 |
| `rι` | 1 | 1 | 1 | 0 | `hι` (`φ = 1/t` also has a pole on `ιU`) | 1 |
-/

open Polynomial Risch.Jac.Padic

lemma dist_X3' : Dist (X : ℤ_[3][X]) := by simpa using dist_X_sub_C (p := 3) (a := 0) (zero_mem _)

lemma res_X_ps (N : ℤ_[3][X]) :
    res (X ^ 1) (ps N) = ((N.coeff 0 : ℤ_[3]) : ℚ_[3]) := by
  rw [pow_one, res_ps dist_X3', resP_def, natDegree_X, modByMonic_X, coeff_C_zero,
    ← coeff_zero_eq_eval_zero]

lemma lhs_eq (H a b : ℤ_[3][X]) :
    toQ ((H : PowerSeries ℤ_[3]) * 1) * toQ ((a : PowerSeries ℤ_[3]) + (b : PowerSeries ℤ_[3]) * 1) ^ 1 =
      ps (H * (a + b)) := by
  rw [mul_one, mul_one, pow_one, ← Polynomial.coe_add, toQ_coe, toQ_coe, ← map_mul]

/-- `rH`: every hypothesis but `hH`. -/
lemma rH_hyps : Dle (1 : ℤ_[3][X]) (2 * 0 + 1) ∧ Bnd 0 1 (X + 1 : ℤ_[3][X]) 1 ∧
    ((X + 1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) - ((1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1 =
      ((X : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1 ∧ ¬ Dle (1 : ℤ_[3][X]) ((0 : ℕ) - 1) := by
  refine ⟨dle_one.mono (by norm_num), ⟨dle_of_natDegree_le (by compute_degree!) |>.mono le_rfl,
    dle_one.mono (by norm_num)⟩, by simp, fun h => by simpa using h 0 (by norm_num)⟩

lemma rH_res : res (X ^ 1) (toQ (((1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1) *
    toQ (((X + 1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) + ((1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1) ^ 1)
    = 2 := by
  rw [lhs_eq, res_X_ps _]
  simp; norm_num

/-- `rB`: every hypothesis but `hab.2`. -/
lemma rB_hyps : Dle (1 : ℤ_[3][X]) (2 * 1 + 1) ∧ Dle (X + 1 : ℤ_[3][X]) 1 ∧
    ¬ Dle (1 : ℤ_[3][X]) ((1 : ℤ) - 1 - 1) ∧ Dle (1 : ℤ_[3][X]) ((1 : ℕ) - 1) := by
  refine ⟨dle_one.mono (by norm_num), dle_of_natDegree_le (by compute_degree!) |>.mono le_rfl,
    fun h => by simpa using h 0 (by norm_num), dle_one.mono (by norm_num)⟩

/-- `rι`: every hypothesis but `hι`. -/
lemma rι_hyps : Bnd 1 1 (1 : ℤ_[3][X]) 0 ∧
    ¬ ∃ v : PowerSeries ℤ_[3], ((1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) - ((0 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1 =
      ((X : ℤ_[3][X]) : PowerSeries ℤ_[3]) * v := by
  refine ⟨⟨dle_one.mono (by norm_num), dle_zero _⟩, ?_⟩
  rintro ⟨v, hv⟩
  have := congrArg (PowerSeries.coeff 0) hv
  simp at this

lemma rι_res : res (X ^ 1) (toQ (((1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1) *
    toQ (((1 : ℤ_[3][X]) : PowerSeries ℤ_[3]) + ((0 : ℤ_[3][X]) : PowerSeries ℤ_[3]) * 1) ^ 1)
    = 1 := by
  rw [lhs_eq, res_X_ps _]
  simp

#print axioms residue_one_disc
#print axioms tiny_abel_one_disc
#print axioms rH_res
#print axioms rι_res
