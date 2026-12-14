import Risch.GC.TraceNil

/-! ADR 0065 C1, T5 (`Risch/GC/TraceNil.lean`): instances, and a control. -/

open Risch.GC.TraceNil Polynomial

/-- A 2×2 nilpotent matrix over ℚ: traces of `M`, `M²` vanish, and the theorem gives `M² = 0`. -/
def Mnil : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

example : Mnil ^ 2 = 0 := pow_eq_zero_of_trace_pow Mnil fun j hj hjn => by
  interval_cases j <;> simp [Mnil, Matrix.trace, Fin.sum_univ_two, pow_two, Matrix.mul_apply]

/-- Control: `!![1, 0; 0, -1]` has trace 0 but `tr(M²) = 2 ≠ 0`, and indeed `M² ≠ 0` (only `j = 1` is not enough). -/
def Mctl : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
example : Mctl.trace = 0 := by simp [Mctl, Matrix.trace, Fin.sum_univ_two]
example : (Mctl ^ 2).trace = 2 := by
  simp [Mctl, Matrix.trace, Fin.sum_univ_two, pow_two, Matrix.mul_apply]; norm_num
example : Mctl ^ 2 ≠ 0 := by
  intro h; have := congrFun (congrFun h 0) 0
  simp [Mctl, pow_two, Matrix.mul_apply, Fin.sum_univ_two] at this

#print axioms pow_eq_zero_of_trace_pow
#print axioms dvd_pow_of_dvd_trace_pow
#print axioms pow_mem_of_mem_traceRadP
#print axioms prod_mem_of_traceRadP
