import Risch.GC.R2Inv

/-!
# C1 (ADR 0065 §11.4): the interface between the producer's tables and the order facts

`c0Of C B` is the partial certificate holding the producer's `tables` (coordinates of `1` and the structure
constants). The bridge lemma (to be proved: `R2Inv C B p → KR.BasisFacts C B (c0Of C B)`) says these are the true
coordinates; the enlarge lemma (P5) and the stop-case soundness (P6) consume it.
-/

namespace Risch.GC.R2

variable {K : Type} [Field K] [DecidableEq K]

/-- The producer's tables as a (partial) certificate. -/
def c0Of (C : Curve K) (B : OrderBasis K) : MaxCert K :=
  { (default : MaxCert K) with one := (tables C B).1, m := (tables C B).2 }

end Risch.GC.R2
