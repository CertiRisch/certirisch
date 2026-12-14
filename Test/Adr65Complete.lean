import Risch.GC.R2InfFacts
import Risch.GC.R2T6
import Risch.GC.R2AcceptStep
import Risch.GC.R2InfRel
import Risch.GC.R2HOne
import Risch.GC.R2Complete

/-! ADR 0065 C1, T8/T9 (partial): the proved pieces, their axioms, and an instance check of `leftKernel`. -/

open Risch.GC Risch.GC.R2

-- `leftKernel` on a singular and a nonsingular 2×2 matrix over ℚ
#guard (leftKernel [[(1 : ℚ), 2], [2, 4]] 2).isSome
#guard (leftKernel [[(1 : ℚ), 2], [3, 4]] 2).isNone
-- the returned vector is a left-kernel vector: c₀·(1,2) + c₁·(2,4) = 0
#guard match leftKernel [[(1 : ℚ), 2], [2, 4]] 2 with
  | some c => c.getD 0 0 * 1 + c.getD 1 0 * 2 == 0 && c.getD 0 0 * 2 + c.getD 1 0 * 4 == 0 && c != [0, 0]
  | none => false

#print axioms absIrrDecide_ne_notSquarefree
#print axioms absIrrDecide_rounds
#print axioms absIrrDecide_eq_decideFrom
#print axioms leftKernel_none
#print axioms leftKernel_some
#print axioms trager_step
#print axioms LB_det
#print axioms TF.ls_order
#print axioms kRow_spec
#print axioms finrank_eq_one_of_const

#print axioms Risch.GC.R2.const_of_integral
#print axioms Risch.GC.R2.finrank_subalgebra_eq_one
#print axioms Risch.GC.R2.exists_cElt
#print axioms Risch.GC.R2.evalAtCoords_zero_of_aeval
#print axioms Risch.GC.R2.discDeg_mono
#print axioms Risch.GC.R2.round_stop_of_max
#print axioms Risch.GC.R2.round2_of_max

#print axioms Risch.GC.R2.round_stop_of_max_loc
#print axioms Risch.GC.R2.round2_of_max_loc
#print axioms Risch.GC.R2.preInf_rel
#print axioms Risch.GC.R2.infElt_rel
#print axioms Risch.GC.R2.acceptStep_spec
#print axioms Risch.GC.R2.find_of_hOfK
#print axioms Risch.GC.R2.decideFrom_spec
#print axioms Risch.GC.R2.absIrrDecide_complete_of
#print axioms Risch.GC.R2.trager_length
#print axioms Risch.GC.R2.infFacts
#print axioms Risch.GC.R2.absIrrDecide_complete
