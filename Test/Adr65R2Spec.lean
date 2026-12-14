import Risch.GC.R2Spec

/-! ADR 0065 C1, P1 and P3: sanity checks of the producer helpers whose specifications `Risch/GC/R2Spec.lean`
proves (`gcdB_spec`, `gcdB_bezout_one`, `sqfree_spec`, `splitAW_spec`, `expOf_spec`, `stopPR_spec`). -/

open Risch.GC Risch.GC.R2 CompPoly

def x' : PQ := ofList [(0 : ℚ), 1]
def c (q : ℚ) : PQ := ofList [q]

-- gcdB: monic gcd with Bézout, including degenerate inputs
#guard (gcdB (x' * x' - c 1) (x' - c 1)).1 == x' - c 1
#guard let g := gcdB (x' * x' - c 1) (x' - c 1); g.2.1 * (x' * x' - c 1) + g.2.2 * (x' - c 1) == g.1
#guard (gcdB (0 : PQ) 0).1 == 0
#guard (gcdB (c 3) 0).1 == 1
#guard (gcdB 0 (x' * c 2)).1 == x'
#guard let g := gcdB (x' + c 1) (x' - c 1); g.1 == 1 && g.2.1 * (x' + c 1) + g.2.2 * (x' - c 1) == 1
-- sqfree: Δ = x³(x − 1)² ↦ x(x − 1); a nonzero constant ↦ 1; a squarefree input unchanged (monic)
#guard sqfree (x' ^ 3 * (x' - c 1) ^ 2) == x' * (x' - c 1)
#guard sqfree (c 5) == 1
#guard sqfree (c 2 * x' * (x' + c 1)) == x' * (x' + c 1)
-- splitAW: dT = x²(x + 1), p = x ↦ a = x², w = x + 1; p = 1 ↦ a = 1
#guard splitAW x' (3 + 1) 1 (x' ^ 2 * (x' + c 1)) == (x' ^ 2, x' + c 1)
#guard splitAW (c 1) (3 + 1) 1 (x' ^ 2 * (x' + c 1)) == (1, x' ^ 2 * (x' + c 1))
-- expOf: a = x², p = x(x − 1) ↦ e = 2; a = 1 ↦ e = 0
#guard expOf (x' * (x' - c 1)) (x' ^ 2) == 2
#guard expOf (x' * (x' - c 1)) 1 == 0
#guard let p := x' * (x' - c 1); x' ^ 2 * ((p ^ expOf p (x' ^ 2)) / x' ^ 2) == p ^ expOf p (x' ^ 2)

#print axioms gcdB_spec
#print axioms gcdB_bezout_one
#print axioms sqfree_spec
#print axioms splitAW_spec
#print axioms expOf_spec
#print axioms stopPR_spec
#print axioms stopPR_meq
