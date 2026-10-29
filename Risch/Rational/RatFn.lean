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

/-- Coprime polynomials have `gcdMonic = 1`. -/
lemma Poly.gcdMonic_eq_one_of_isCoprime {p q : Poly K}
    (h : IsCoprime (p : Polynomial K) (q : Polynomial K)) : gcdMonic p q = 1 := by
  apply toPoly_injective
  rw [gcdMonic_toPoly_eq_normalize_gcd, toPoly_one, normalize_eq_one]
  exact h.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)

/-- A Bézout certificate `u·p + v·q = 1` gives `gcdMonic p q = 1`. Checking the
certificate needs only multiplication; no gcd is computed (ADR 0003 §6). -/
lemma Poly.gcdMonic_eq_one_of_bezout {p q u v : Poly K} (h : u * p + v * q = 1) :
    gcdMonic p q = 1 :=
  Poly.gcdMonic_eq_one_of_isCoprime ⟨u, v, by
    have := congrArg CPolynomial.toPoly h
    rwa [toPoly_add, toPoly_mul, toPoly_mul, toPoly_one] at this⟩

/-- An executable rational function `num / den` with `den ≠ 0`, not
necessarily reduced. -/
structure RatFn (K : Type*) [Field K] [DecidableEq K] where
  /-- The numerator. -/
  num : Poly K
  /-- The denominator. -/
  den : Poly K
  den_ne_zero : den ≠ 0

namespace RatFn

/-- **Representational** equality: the same `num` and the same `den`. It is
*not* semantic equality: `1/2` and `2/4` are different here. Checkers and
soundness statements compare `RatFn` values with `Equiv`, or with `=` only
after `normalize` (CLAUDE.md). -/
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

/-! ## Correspondence with `RatFunc` -/

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

lemma ι_ne_zero {p : Poly K} (hp : p ≠ 0) : ι (p : Polynomial K) ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun h0 => hp (toPoly_injective (h0.trans toPoly_zero.symm))

lemma toRatFunc_def (f : RatFn K) : f.toRatFunc = ι f.num / ι f.den := rfl

@[simp] lemma toRatFunc_ofPoly (p : Poly K) : (ofPoly p).toRatFunc = ι p := by
  simp [toRatFunc, ofPoly, toPoly_one]

@[simp] lemma toRatFunc_zero : (0 : RatFn K).toRatFunc = 0 := by
  change (ofPoly 0).toRatFunc = 0
  simp [toPoly_zero]

@[simp] lemma toRatFunc_one : (1 : RatFn K).toRatFunc = 1 := by
  change (ofPoly 1).toRatFunc = 1
  simp [toPoly_one]

@[simp] lemma toRatFunc_add (f g : RatFn K) :
    (f + g).toRatFunc = f.toRatFunc + g.toRatFunc := by
  change ι (f.num * g.den + g.num * f.den : Poly K) / ι (f.den * g.den : Poly K) = _
  rw [toRatFunc, toRatFunc, div_add_div _ _ (ι_ne_zero f.den_ne_zero) (ι_ne_zero g.den_ne_zero)]
  simp only [toPoly_add, toPoly_mul, map_add, map_mul]
  ring

@[simp] lemma toRatFunc_neg (f : RatFn K) : (-f).toRatFunc = -f.toRatFunc := by
  change ι (-f.num : Poly K) / ι f.den = _
  rw [toRatFunc, toPoly_neg, map_neg, neg_div]

@[simp] lemma toRatFunc_sub (f g : RatFn K) :
    (f - g).toRatFunc = f.toRatFunc - g.toRatFunc := by
  change (f + -g).toRatFunc = _
  rw [toRatFunc_add, toRatFunc_neg, sub_eq_add_neg]

@[simp] lemma toRatFunc_mul (f g : RatFn K) :
    (f * g).toRatFunc = f.toRatFunc * g.toRatFunc := by
  change ι (f.num * g.num : Poly K) / ι (f.den * g.den : Poly K) = _
  rw [toRatFunc, toRatFunc, toPoly_mul, toPoly_mul, map_mul, map_mul, mul_div_mul_comm]

@[simp] lemma toRatFunc_inv (f : RatFn K) : f⁻¹.toRatFunc = f.toRatFunc⁻¹ := by
  by_cases h : f.num = 0
  · have : f⁻¹ = 0 := dite_eq_left h
    rw [this, toRatFunc_zero, toRatFunc, h, toPoly_zero, map_zero, zero_div, inv_zero]
  · have : f⁻¹ = ⟨f.den, f.num, h⟩ := dite_eq_right h
    rw [this, toRatFunc, toRatFunc, inv_div]

/-- `Equiv` is semantic equality. -/
lemma equiv_iff (f g : RatFn K) : f.Equiv g ↔ f.toRatFunc = g.toRatFunc := by
  rw [toRatFunc, toRatFunc, div_eq_div_iff (ι_ne_zero f.den_ne_zero) (ι_ne_zero g.den_ne_zero),
    ← map_mul, ← map_mul, (RatFunc.algebraMap_injective K).eq_iff, ← toPoly_mul, ← toPoly_mul]
  exact ⟨fun h => h ▸ rfl, fun h => toPoly_injective h⟩

/-! ### `normalize` -/

/-- The data `normalize` works with, at the `Polynomial` level: with
`G = normalize (gcd N D)`, `N = G·n'`, `D = G·d'` and `d' ≠ 0`. -/
private lemma normalize_facts (f : RatFn K) :
    ∃ n' d' : Polynomial K,
      ((f.num / gcdMonic f.num f.den : Poly K) : Polynomial K) = n' ∧
      ((f.den / gcdMonic f.num f.den : Poly K) : Polynomial K) = d' ∧
      (f.num : Polynomial K) = (gcdMonic f.num f.den : Polynomial K) * n' ∧
      (f.den : Polynomial K) = (gcdMonic f.num f.den : Polynomial K) * d' ∧
      (gcdMonic f.num f.den : Polynomial K) ≠ 0 ∧ d' ≠ 0 ∧ IsCoprime n' d' := by
  set g := gcdMonic f.num f.den
  have hD : (f.den : Polynomial K) ≠ 0 := fun h0 =>
    f.den_ne_zero (toPoly_injective (h0.trans toPoly_zero.symm))
  have hg : (g : Polynomial K) = _root_.normalize (EuclideanDomain.gcd (f.num : Polynomial K) f.den) :=
    gcdMonic_toPoly_eq_normalize_gcd _ _
  have hG0 : (g : Polynomial K) ≠ 0 := by
    rw [hg, Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]; exact fun h => hD h.2
  obtain ⟨n', hn'⟩ : (g : Polynomial K) ∣ f.num := by
    rw [hg, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨d', hd'⟩ : (g : Polynomial K) ∣ f.den := by
    rw [hg, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_right _ _
  have hdiv (p : Poly K) (q : Polynomial K) (hq : (p : Polynomial K) = g * q) :
      ((p / g : Poly K) : Polynomial K) = q := by
    rw [show p / g = p.div g from rfl, div_toPoly_eq_div, hq, mul_div_cancel_left₀ _ hG0]
  refine ⟨n', d', hdiv _ _ hn', hdiv _ _ hd', hn', hd', hG0, ?_, ?_⟩
  · rintro rfl; exact hD (by rw [hd', MulZeroClass.mul_zero])
  · -- `G = (N·s + D·t)·w` with `w` a unit, so `n'·(s·w) + d'·(t·w) = 1`.
    set s := EuclideanDomain.gcdA (f.num : Polynomial K) f.den
    set t := EuclideanDomain.gcdB (f.num : Polynomial K) f.den
    set w : Polynomial K := ↑(normUnit (EuclideanDomain.gcd (f.num : Polynomial K) f.den))
    have hgE : (g : Polynomial K) = ((f.num : Polynomial K) * s + f.den * t) * w := by
      rw [hg, normalize_apply, ← EuclideanDomain.gcd_eq_gcd_ab]
    rw [hn', hd'] at hgE
    refine ⟨s * w, t * w, ?_⟩
    apply mul_left_cancel₀ hG0
    rw [mul_one]
    conv_rhs => rw [hgE]
    ring

lemma normalize_eq (f : RatFn K) :
    ∃ h, f.normalize =
      ⟨C (f.den / gcdMonic f.num f.den).leadingCoeff⁻¹ * (f.num / gcdMonic f.num f.den),
        C (f.den / gcdMonic f.num f.den).leadingCoeff⁻¹ * (f.den / gcdMonic f.num f.den), h⟩ := by
  obtain ⟨n', d', -, hd, -, -, -, hd0, -⟩ := normalize_facts f
  have hne : C (f.den / gcdMonic f.num f.den).leadingCoeff⁻¹ *
      (f.den / gcdMonic f.num f.den) ≠ 0 := by
    intro h0
    have := congrArg CPolynomial.toPoly h0
    rw [toPoly_mul, C_toPoly, leadingCoeff_toPoly, hd, toPoly_zero, mul_eq_zero,
      Polynomial.C_eq_zero, inv_eq_zero, Polynomial.leadingCoeff_eq_zero] at this
    exact this.elim hd0 hd0
  exact ⟨hne, dite_eq_right hne⟩

/-- `normalize` does not change the rational function. -/
@[simp] lemma toRatFunc_normalize (f : RatFn K) : f.normalize.toRatFunc = f.toRatFunc := by
  obtain ⟨n', d', hn, hd, hN, hD, hG0, hd0, -⟩ := normalize_facts f
  obtain ⟨h, hf⟩ := normalize_eq f
  have hD0 : (f.den : Polynomial K) ≠ 0 := by rw [hD]; exact mul_ne_zero hG0 hd0
  rw [hf, toRatFunc, toRatFunc, div_eq_div_iff (ι_ne_zero h) (ι_ne_zero f.den_ne_zero),
    ← map_mul, ← map_mul, (RatFunc.algebraMap_injective K).eq_iff]
  simp only [toPoly_mul, C_toPoly, leadingCoeff_toPoly, hn, hd]
  rw [hN, hD]
  ring

/-- `normalize` produces reduced representatives. -/
theorem normalize_isReduced (f : RatFn K) : f.normalize.IsReduced := by
  obtain ⟨n', d', hn, hd, -, -, -, hd0, hcop⟩ := normalize_facts f
  obtain ⟨h, hf⟩ := normalize_eq f
  have ha : (d'.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hd0)
  rw [hf]
  refine ⟨?_, Poly.gcdMonic_eq_one_of_isCoprime ?_⟩
  · rw [monic_toPoly_iff, toPoly_mul, C_toPoly, leadingCoeff_toPoly, hd]
    exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hd0))
  · simp only [toPoly_mul, C_toPoly, leadingCoeff_toPoly, hn, hd]
    exact (isCoprime_mul_unit_left (Polynomial.isUnit_C.mpr (Ne.isUnit ha)) _ _).mpr hcop

open scoped Differential Risch in
/-- `deriv` is the derivation `d/dx` of `K(x)` (`Risch.instDifferentialRatFunc`). -/
lemma toRatFunc_deriv [Differential K] [Fact (∀ c : K, c′ = 0)] (f : RatFn K) :
    f.deriv.toRatFunc = f.toRatFunc′ := by
  change _ = ratDeriv (ι f.num / ι f.den)
  rw [← RatFunc.mk_eq_div, ratDeriv_mk _ _ (fun h0 =>
    f.den_ne_zero (toPoly_injective (h0.trans toPoly_zero.symm)))]
  change ι (derivative f.num * f.den - f.num * derivative f.den : Poly K) /
    ι (f.den * f.den : Poly K) = _
  simp only [ratDerivAux, toPoly_sub, toPoly_mul, derivative_toPoly, map_sub, map_mul, sq]

end RatFn

end Risch
