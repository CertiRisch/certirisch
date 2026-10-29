import Risch.Rational.Derivation
import Risch.Rational.Poly

/-!
# Executable rational functions

`Risch.RatFn K` is an executable pair `num / den` of `Risch.Poly`s with
`den ≠ 0` (ADR 0003 §2). It is the data the integrator computes with; its
meaning is `RatFn.toRatFunc : RatFn K → RatFunc K`.

* `den ≠ 0` is a proof field: it is all that `toRatFunc` and the soundness of
  a derivative check need.
* Reducedness (monic denominator, coprime to the numerator) is the decidable
  predicate `RatFn.IsReduced`, so untrusted producer code may skip
  normalizing. `RatFn.normalize` produces reduced representatives.
* Equality of `RatFn`s is equality of representatives. Semantic equality is
  the decidable `RatFn.Equiv` (cross-multiplication).
* The operations are executable; each is meant to commute with `toRatFunc`.
  The arithmetic instances exist for notation only: `RatFn K` is not a field,
  because `1/2` and `2/4` are different representatives.
-/

namespace Risch

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- A nonzero product of nonzero executable polynomials, via `toPoly`. -/
lemma Poly.mul_ne_zero {p q : Poly K} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro h
  have h' := congrArg CPolynomial.toPoly h
  rw [toPoly_mul, toPoly_zero] at h'
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact hp (toPoly_injective (h0.trans toPoly_zero.symm))
  · exact hq (toPoly_injective (h0.trans toPoly_zero.symm))

/-- An executable rational function `num / den` with `den ≠ 0`, not
necessarily reduced. -/
structure RatFn (K : Type*) [Field K] [DecidableEq K] where
  /-- The numerator. -/
  num : Poly K
  /-- The denominator. -/
  den : Poly K
  den_ne_zero : den ≠ 0

namespace RatFn

/-- Equality of representatives (not semantic equality; see `Equiv`). -/
instance : DecidableEq (RatFn K) := fun f g =>
  if h : f.num = g.num ∧ f.den = g.den then
    isTrue (by cases f; cases g; obtain ⟨rfl, rfl⟩ := h; rfl)
  else
    isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

/-- The rational function `f` denotes. -/
noncomputable def toRatFunc (f : RatFn K) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) f.num.toPoly /
    algebraMap (Polynomial K) (RatFunc K) f.den.toPoly

/-- Reduced: the denominator is monic and coprime to the numerator. -/
def IsReduced (f : RatFn K) : Prop :=
  f.den.monic = true ∧ gcdMonic f.num f.den = 1

instance : DecidablePred (IsReduced (K := K)) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Semantic equality of representatives: `f.num * g.den = g.num * f.den`. -/
def Equiv (f g : RatFn K) : Prop :=
  f.num * g.den = g.num * f.den

instance : DecidableRel (Equiv (K := K)) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- A polynomial, as `p / 1`. -/
def ofPoly (p : Poly K) : RatFn K := ⟨p, 1, one_ne_zero⟩

instance : Zero (RatFn K) := ⟨ofPoly 0⟩
instance : One (RatFn K) := ⟨ofPoly 1⟩

/-- `num₁/den₁ + num₂/den₂ = (num₁·den₂ + num₂·den₁) / (den₁·den₂)`. -/
instance : Add (RatFn K) :=
  ⟨fun f g => ⟨f.num * g.den + g.num * f.den, f.den * g.den,
    Poly.mul_ne_zero f.den_ne_zero g.den_ne_zero⟩⟩

instance : Neg (RatFn K) := ⟨fun f => ⟨-f.num, f.den, f.den_ne_zero⟩⟩

instance : Sub (RatFn K) := ⟨fun f g => f + -g⟩

instance : Mul (RatFn K) :=
  ⟨fun f g => ⟨f.num * g.num, f.den * g.den,
    Poly.mul_ne_zero f.den_ne_zero g.den_ne_zero⟩⟩

/-- `(num/den)⁻¹ = den/num`, and `0⁻¹ = 0` as in `RatFunc`. -/
instance : Inv (RatFn K) :=
  ⟨fun f => if h : f.num = 0 then 0 else ⟨f.den, f.num, h⟩⟩

/-- The quotient rule: `(num/den)′ = (num′·den − num·den′) / den²`. -/
def deriv (f : RatFn K) : RatFn K :=
  ⟨derivative f.num * f.den - f.num * derivative f.den, f.den * f.den,
    Poly.mul_ne_zero f.den_ne_zero f.den_ne_zero⟩

/-- Divide numerator and denominator by their monic gcd, then make the
denominator monic. The fallback branch (`d = 0`) is unreachable for valid
input; proving that is part of `normalize_isReduced`. -/
def normalize (f : RatFn K) : RatFn K :=
  let g := gcdMonic f.num f.den
  let c := C (f.den / g).leadingCoeff⁻¹
  let d := c * (f.den / g)
  if h : d = 0 then f else ⟨c * (f.num / g), d, h⟩

end RatFn

end Risch
