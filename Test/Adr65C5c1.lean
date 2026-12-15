import Risch.GC.C5.Defs
import Risch.GC.K.SepCert
import Risch.GC.K.DivDefs

/-!
# ADR 0065 C5c-1: GC/K over perfect fields with a separable function field (D-C5c-1, §19.2–§19.4)

* **Instances.** Over `ℚ` separability is found by instance search (`sep_of_charZero`), for `C` and for `C.atInf`
  (`sep_atInf`). Over `ZMod 5`, GC/K's places, divisors and `PrincipalRel` elaborate once separability is supplied, and
  instance search does **not** find separability there (no `CharZero`): a negative control.
* **§19.3 (question 1).** `goodRedC` rejects four curves at their inseparable primes and accepts them at two others.
* **§19.3's forgery (rule 9b).** For `y³ − x` over `ZMod 3` the checker's trace matrix of the power basis has
  determinant `0`, so `checkMax`'s `det T = a·w` cannot hold with `a, w ≠ 0`; a certificate with that table and
  `a = w = 1` is rejected. Honest-input control: over `ZMod 5` the same table's determinant is nonzero.
-/

namespace Adr65C5c1Tests

open CompPoly Risch.GC Risch.GC.C5

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ## Instances -/

section Inst
variable (C : Curve ℚ) [Fact (Irreducible C.toPolyK)]
example : Algebra.IsSeparable (RatFunc ℚ) (FF C) := inferInstance
example : Algebra.IsSeparable (RatFunc ℚ) (FF C.atInf) := inferInstance
end Inst

section CharP
variable (C : Curve (ZMod 5)) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod 5)) (FF C)]
example : Algebra.IsSeparable (RatFunc (ZMod 5)) (FF C.atInf) := inferInstance
example (D : Risch.GC.K.Divisor C) : Prop := ∃ φ, Risch.GC.K.PrincipalRel C D 0 φ
end CharP

-- negative control: no separability instance in characteristic 5 without the hypothesis
/-- error: failed to synthesize instance of type class
  Algebra.IsSeparable (RatFunc (ZMod 5)) (FF C)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (C : Curve (ZMod 5)) [Fact (Irreducible C.toPolyK)] : Algebra.IsSeparable (RatFunc (ZMod 5)) (FF C) :=
  inferInstance

/-! ## §19.3: the good-reduction test at inseparable primes -/

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

def good (q : ℕ) [Fact q.Prime] (C : Curve) : Bool :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc Bi mci δ => goodRedC q C B mc Bi mci δ
  | _ => false


def C3 : Curve := ⟨3, [oz [0, -1], 0, 0]⟩          -- y³ = x
def C5 : Curve := ⟨5, [oz [0, -1], 0, 0, 0, 0]⟩    -- y⁵ = x
def C3b : Curve := ⟨3, [oz [-1, 0, -1], 0, 0]⟩     -- y³ = x² + 1
def C5b : Curve := ⟨5, [oz [0, -1, -1], 0, 0, 0, 0]⟩ -- y⁵ = x² + x

#guard !good 3 C3 && good 5 C3 && good 7 C3
#guard !good 5 C5 && good 3 C5 && good 7 C5
#guard !good 3 C3b && good 5 C3b && good 7 C3b
#guard !good 5 C5b && good 3 C5b && good 7 C5b

/-! ## §19.3's forgery: the power basis of `y³ − x` in characteristic 3 -/

/-- The table of `1, y, y²` with `y³ = x`, over any ring. -/
def tab3 (R : Type) [Field R] [DecidableEq R] : List (List (List (CPolynomial R))) :=
  let e (k : ℕ) (q : CPolynomial R) : List (CPolynomial R) := (List.range 3).map fun t => if t = k then q else 0
  (List.range 3).map fun i => (List.range 3).map fun j =>
    if i + j < 3 then e (i + j) 1 else e (i + j - 3) (CPolynomial.X)

def forged (R : Type) [Field R] [DecidableEq R] : MaxCert R :=
  { (default : MaxCert R) with one := [1, 0, 0], m := tab3 R, p := 1, e := 0, a := 1, a₂ := 1, w := 1, s := 1 }

def Cy3 (R : Type) [Field R] [DecidableEq R] : Curve R := ⟨3, [-CPolynomial.X, 0, 0]⟩

def pow3 (R : Type) [Field R] [DecidableEq R] : OrderBasis R := ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [1, 1, 1]⟩

-- the trace matrix's determinant vanishes in characteristic 3 (so no certificate passes), not in characteristic 5
#guard mdet (Risch.GC.KR.Tlist (forged (ZMod 3)) 3) 3 == 0
#guard (mdet (Risch.GC.KR.Tlist (forged (ZMod 5)) 3) 3) != 0
-- the forged certificate is rejected
#guard !checkMax (Cy3 (ZMod 3)) (pow3 (ZMod 3)) (forged (ZMod 3))

end Adr65C5c1Tests
