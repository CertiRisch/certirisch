import Risch.FF.Field

/-!
# fastpow F1: `FQ`'s compiled power by repeated squaring (the lead, 2026-12-22)

`FQ.instPowNat_eq_instPowSq` and `FQ.instPowInt_eq_instPowIntSq` (`@[csimp]`) make compiled code raise by repeated
squaring with Henrici's `FQpair.mul`. They are proved equalities in `FQ` (a quotient), so the value cannot change; the
representative could. This file compares the compiled powers with a verbatim copy of the old compiled power
(`FQpair.npow`, linear, through `Quotient.map`), on values and on representatives (numerator and denominator equal as
polynomials: the zero test of their differences, complete on well-formed polynomials, P-S6), through the instances
and through generic `Monoid`/`DivisionRing` code (which calls `FQ.instField`'s `npow`/`zpow`).
Controls: a power one short and a reciprocal not taken differ.
-/

namespace Risch.Test.FastPowFQ
open Risch.FF

abbrev F1 := FQ 1
def c0 : F1 := FQ.fvar 1 0
def c1 : F1 := FQ.fvar 1 1

/-- The old compiled `ℕ` power, verbatim: `Quotient.map (FQpair.npow m)`. -/
def npowOld (x : F1) (m : ℕ) : F1 :=
  Quotient.map (FQpair.npow m) (fun a b h => by
    induction m with
    | zero => exact (FQpair.setoid 1).iseqv.refl _
    | succ m ih => exact FQpair.mul_resp h ih) x
/-- The old compiled `ℤ` power, verbatim, over `npowOld`. -/
def zpowOld (x : F1) (z : ℤ) : F1 := if 0 ≤ z then npowOld x z.toNat else (npowOld x z.natAbs)⁻¹

/-- Wrong versions (controls). -/
def npowShort (x : F1) (m : ℕ) : F1 := npowOld x (m - 1)
def zpowNoInv (x : F1) (z : ℤ) : F1 := npowOld x z.natAbs

/-- A value's stored representative (not a function of the value: test code only). -/
unsafe def repOf (x : F1) : FQpair 1 := Quot.unquot x

/-- Same representative: numerators and denominators equal as polynomials. -/
unsafe def sameRep (x y : F1) : Bool :=
  let a := repOf x; let b := repOf y
  (SP.sub a.n.val b.n.val).isZero && (SP.sub a.d.val b.d.val).isZero

def samples : List F1 :=
  [0, 1, (-2/3 : ℚ), c0, 1 - c0, (1 - c0) / (1 + c1 * c1), (c0 * c1 - 2) / (3 * c0 ^ 3 + c1 - (5/7 : ℚ)),
   (c0 / 2 + 3) / ((c1 - 1) * (c1 - 1))]
def ns : List ℕ := List.range 10
def zs : List ℤ := (List.range 7).map Int.ofNat ++ (List.range 6).map fun n => -((n : ℤ) + 1)

def viaMonoid {M : Type} [Monoid M] (x : M) (n : ℕ) : M := x ^ n
def viaDivRing {M : Type} [DivisionRing M] (x : M) (z : ℤ) : M := x ^ z

unsafe def allN (f : F1 → ℕ → F1) : Bool :=
  samples.all fun x => ns.all fun n => f x n = npowOld x n && sameRep (f x n) (npowOld x n)
unsafe def allZ (f : F1 → ℤ → F1) : Bool :=
  samples.all fun x => zs.all fun z => f x z = zpowOld x z && sameRep (f x z) (zpowOld x z)

-- through the instances
/-- info: true -/
#guard_msgs in #eval allN (fun x n => x ^ n)
/-- info: true -/
#guard_msgs in #eval allZ (fun x z => x ^ z)
-- through the field
/-- info: true -/
#guard_msgs in #eval allN viaMonoid
/-- info: true -/
#guard_msgs in #eval allZ viaDivRing
-- a larger power, value and representative
/-- info: true -/
#guard_msgs in #eval ((1 - c0) / (1 + c1)) ^ (37 : ℕ) = npowOld ((1 - c0) / (1 + c1)) 37
/-- info: true -/
#guard_msgs in #eval sameRep (((1 - c0) / (1 + c1)) ^ (37 : ℕ)) (npowOld ((1 - c0) / (1 + c1)) 37)

/-! ### Controls -/
/-- info: false -/
#guard_msgs in #eval allN npowShort
/-- info: false -/
#guard_msgs in #eval allZ zpowNoInv
-- `sameRep` can fail: `2/2` and `1/1` are equal values with different representatives
/-- info: false -/
#guard_msgs in #eval sameRep (FQ.mk ⟨⟨SP.c 2, trivial, trivial⟩, ⟨SP.c 2, trivial, trivial⟩, rfl⟩) 1

end Risch.Test.FastPowFQ
