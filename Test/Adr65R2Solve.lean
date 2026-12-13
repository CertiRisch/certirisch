import Risch.GC.R2Solve

/-! ADR 0065 C1, P2: the producer's solver (`Solver.solve`) returns the true coordinates (`solve_spec`), here
checked numerically on a small instance; and the axioms of `solve_spec`, `tables_one_spec`, `tables_m_spec`. -/

open Risch.GC Risch.GC.R2 CompPoly

-- N = [[x, 1], [0, x+1]], scale = (1, x), true solution c = (2, x²): N·(c ⊘ scale) = (2x + x, (x+1)·x)
def N0 : Mat ℚ := [[ofList [(0 : ℚ), 1], ofList [(1 : ℚ)]], [0, ofList [(1 : ℚ), 1]]]
def sc0 : List PQ := [ofList [(1 : ℚ)], ofList [(0 : ℚ), 1]]
def c0 : List PQ := [ofList [(2 : ℚ)], ofList [(0 : ℚ), 0, 1]]
def v0 : List PQ := [ofList [(0 : ℚ), 3], ofList [(0 : ℚ), 1, 1]]
#guard (mkSolver N0 2).solve sc0 v0 1 == c0
-- with dv = 2 the same v gives c / 2 (a control: a different right-hand side, a different answer)
#guard (mkSolver N0 2).solve sc0 v0 (ofList [(2 : ℚ)]) == c0.map (· * ofList [(1/2 : ℚ)])
#guard (mkSolver N0 2).solve sc0 v0 1 != c0.map (· * ofList [(1/2 : ℚ)])

#print axioms solve_spec
#print axioms tables_one_spec
#print axioms tables_m_spec
