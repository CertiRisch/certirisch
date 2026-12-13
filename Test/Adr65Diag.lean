import Risch.GC.DiagPoly

/-! ADR 0065 C1, D1: `diagT`/`diag` against the checker's identities (`checkMaxAt` (c3) form), on the
nodal quartic's trace matrix, a rectangular matrix, degenerate inputs, and negative controls. -/

namespace Risch.GC
open CompPoly Risch.Diag

/-- The trace matrix of the power basis of `y⁴ + x³y + 2x⁴ + 3y² − 3x² + x³` (ADR 0065 §10.9a), from
PARI (`~/scratch/adr65/c1/build/diag/t.gp`); `det = x²·q`, `deg 12`. -/
def T4 : Mat ℚ := [[ofList [(4 : ℚ)], 0, ofList [(-6 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ)]], [0, ofList [(-6 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ)], ofList [(18 : ℚ), (0 : ℚ), (12 : ℚ), (-4 : ℚ), (-8 : ℚ)]], [ofList [(-6 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ)], ofList [(18 : ℚ), (0 : ℚ), (12 : ℚ), (-4 : ℚ), (-8 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (15 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ)], ofList [(18 : ℚ), (0 : ℚ), (12 : ℚ), (-4 : ℚ), (-8 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (15 : ℚ)], ofList [(-54 : ℚ), (0 : ℚ), (-54 : ℚ), (18 : ℚ), (36 : ℚ), (0 : ℚ), (3 : ℚ)]]]

/-- The (c3) identities for `diagT`. -/
def c3ok (T : Mat ℚ) (n : ℕ) : Bool :=
  let r := diagT T n
  meq (mmul (mmul r.1 T n n n) r.2.1 n n n)
      ((List.range n).map fun i => (List.range n).map fun j => if i = j then lget r.2.2.2 i else 0) n n &&
    meq (mmul r.2.2.1 r.2.1 n n n) (mid n) n n

#guard c3ok T4 4
-- the diagonal's product is the determinant up to a unit: its degree is 12
#guard ((diagT T4 4).2.2.2.foldl (· * ·) 1).natDegree == 12

def xx : Poly ℚ := ofList [(0 : ℚ), (1 : ℚ)]
def o : Poly ℚ := ofList [(1 : ℚ)]
-- degenerate inputs
#guard c3ok [[0, 0], [0, 0]] 2                              -- zero matrix
#guard c3ok [[xx]] 1                                        -- 1×1
#guard c3ok [[o, 0], [0, xx]] 2                             -- already diagonal
#guard c3ok [[xx, o, xx], [0, 0, 0], [o, xx * xx, o]] 3     -- a zero row
#guard c3ok [] 0                                            -- empty

-- a rectangular 6×3 matrix (the shape of `[Φ mod p ; p·I]`): `diag` on `Matrix`
def R63 : Matrix (Fin 6) (Fin 3) (Poly ℚ) := Matrix.of fun i j =>
  ofList [((i.1 * 3 + j.1) % 5 : ℚ), ((i.1 + 2 * j.1) % 3 : ℚ), (if i.1 = j.1 then 1 else 0 : ℚ)]
#guard let s := diag eucPoly R63
  decide (s.U * R63 * s.V = s.A) && decide (s.Vi * s.V = 1) &&
  (List.finRange 6).all fun i => (List.finRange 3).all fun j => i.1 == j.1 || s.A i j == 0

-- negative controls: a corrupted U, V or d fails (c3)
#guard let r := diagT T4 4
  !(meq (mmul (mmul (r.1.set 0 ((r.1.getD 0 []).set 0 (mget r.1 0 0 + 1))) T4 4 4 4) r.2.1 4 4 4)
      ((List.range 4).map fun i => (List.range 4).map fun j => if i = j then lget r.2.2.2 i else 0) 4 4)
#guard let r := diagT T4 4
  !(meq (mmul (mmul r.1 T4 4 4 4) r.2.1 4 4 4)
      ((List.range 4).map fun i => (List.range 4).map fun j => if i = j then lget (r.2.2.2.set 1 0) i else 0) 4 4)
#guard let r := diagT T4 4
  !(meq (mmul r.2.2.1 (r.2.1.set 0 ((r.2.1.getD 0 []).set 1 xx)) 4 4 4) (mid 4) 4 4)

#print axioms diag_spec
#print axioms diagT_spec

end Risch.GC
