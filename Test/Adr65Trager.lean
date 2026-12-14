import Risch.GC.R2Trager

/-! ADR 0065 C1 T8: Trager's normalization terminates within the producer's fuel (`trager_T8`), keeps the span
(`trager_span`), and the starting determinant is nonzero (`det_RM_eltsOf_ne_zero`); semantics of the producer's
coordinates at infinity (`rv_locCoords`) and of its combinations (`eltComb_spec`, `eltVal_eltComb`). -/

#print axioms Risch.GC.R2.trager_T8
#print axioms Risch.GC.R2.trager_run
#print axioms Risch.GC.R2.trager_span
#print axioms Risch.GC.R2.trager_step_spec
#print axioms Risch.GC.R2.order_det_RM
#print axioms Risch.GC.R2.det_RM_eltsOf_ne_zero
#print axioms Risch.GC.R2.rv_locCoords
#print axioms Risch.GC.R2.solver_chain
#print axioms Risch.GC.R2.eltComb_spec
