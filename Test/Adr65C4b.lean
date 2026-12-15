import Risch.GC.C4b.Iff
import Risch.GC.R2Decide

/-!
# ADR 0065 C4b: the residue-free system, run on C1's acceptance basis

The draft's tests (§16.6), against the library: `(xⁱ b_j)′` is found (honest inputs on `y² = x³ + 1`, the cusp, the
node); `dx/y` and `x·dx/y` on `y² = x³ + 1` are residue-free and inconsistent; `r = 0`; the system's shape (number of
unknowns) and that every returned solution satisfies it.

Negative control (rule 9): a guard with a wrong expected value fails (checked when this file was written).
-/

namespace Adr65C4b
open CompPoly Risch.GC Risch.GCInt Risch.GC.C3 Risch.GC.C4 Risch.GC.C4b

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))
def Cell : Curve := ⟨2, [oz [-1, 0, 0, -1], 0]⟩
def Ccusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def Cnode : Curve := ⟨2, [oz [0, 0, -1, -1], 0]⟩

/-- The run on an integrand `g`: C1's certificate, `derivC`, `hermC`, `resZeroC`, `sysC`.
Returns `(δ, K, resZeroC, solved?)`. -/
def run (C : Curve) (g : BElt) : Option (List ℤ × ℕ × Bool × Bool) :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc _ _ δ =>
    let D := derivC C B
    let r := (hermC C B g).r
    let (w, _) := sysC C.n D r δ
    some (δ, kC C.n r δ, resZeroC C B mc r, match w with | .sol _ => true | .incons _ => false)
  | _ => none

/-- `(xⁱ b_j)′` as an integrand on C1's acceptance basis. -/
def dXB (C : Curve) (i j : ℕ) : BElt :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B _ _ _ _ => let D := derivC C B
      ⟨(List.range C.n).map fun k => pC (i : ℚ) * pX ^ (i - 1) * D.E * (if k = j then 1 else 0) +
        pX ^ i * mget D.M j k, D.E⟩
  | _ => ⟨[], 1⟩

/-- The number of unknowns, and whether a returned solution satisfies the system. -/
def check (C : Curve) (g : BElt) : Option (ℕ × Bool) :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B _ _ _ δ =>
    let D := derivC C B
    let r := (hermC C B g).r
    let (w, us) := sysC C.n D r δ
    let cols := us.map (Risch.AlgC.M4.P5.colP C.n r.d D)
    let rhs := (List.range C.n).map fun l => D.E * lget r.c l
    some (us.length, match w with
      | .sol cs => (List.range C.n).all fun l =>
          ((cols.zip cs).map fun (col, c) => pC c * lget col l).sum == lget rhs l
      | .incons _ => true)
  | _ => none

-- honest inputs: derivatives are found (y, x·y, x²·y, x, on the elliptic curve; b₁ on the cusp and the node)
#guard run Cell (dXB Cell 0 1) == some ([0, 2], 2, true, true)
#guard (run Cell (dXB Cell 1 1)).map (·.2.2.2) == some true
#guard (run Cell (dXB Cell 2 1)).map (·.2.2.2) == some true
#guard (run Cell (dXB Cell 1 0)).map (·.2.2.2) == some true
#guard run Ccusp (dXB Ccusp 0 1) == some ([0, 1], 1, true, true)
#guard run Cnode (dXB Cnode 0 1) == some ([0, 1], 1, true, true)
#guard (run Ccusp (dXB Ccusp 2 1)).map (·.2.2.2) == some true
-- degenerate: r = 0
#guard run Cell ⟨[0, 0], 1⟩ == some ([0, 2], 0, true, true)
-- no: dx/y on y² = x³ + 1 (holomorphic, residue-free, not exact)
#guard run Cell ⟨[0, 1], oz [1, 0, 0, 1]⟩ == some ([0, 2], 0, true, false)
-- no: x·dx/y (second kind at infinity, residue-free, not exact)
#guard (run Cell ⟨[0, oz [0, 1]], oz [1, 0, 0, 1]⟩).map (fun t => (t.2.2.1, t.2.2.2)) == some (true, false)
-- the system's shape: (y)′ has 3 + 1 unknowns (i ≤ 2 for b₀, i ≤ 0 for b₁), and solutions satisfy it
#guard check Cell (dXB Cell 0 1) == some (4, true)
#guard (check Cell (dXB Cell 2 1)).map (·.2) == some true
#guard (check Ccusp (dXB Ccusp 2 1)).map (·.2) == some true
end Adr65C4b
