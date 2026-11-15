import Risch.JacK.UnramDisc

/-!
# ADR 0027 K6 (F1, F1′): orders of `A + B·y` on `y² = P` over a field (Mumford level)

Over a field `k` with `2 ≠ 0` (for T19, `k = 𝓀[ℚ̄_p]`), `φ = A + B·y` on `y² = P`:
* at a point `(a, b)`, `b ≠ 0`: `ord = order_t (A(a + t) + B(a + t)·Y)`, with `Y` **the** branch
  (`Y² = P(a + t)`, `Y(0) = b`; unique: `branch_unique`);
* at a Weierstrass point `(a, 0)`: `ord = order_t N(φ)(a + t)`, `N(φ) = A² − B²P` (by parity this is
  `min(2·ord A, 1 + 2·ord B)` when `a` is a simple root of `P`, `ordW_eq_min`);
* `ord_{(a,b)} + ord_{(a,−b)} = ord_a N(φ)` (`ordAt_add_neg`), and the orders are multiplicative
  (`ordAt_mul`; at Weierstrass points through `N`'s multiplicativity).
No characteristic-`p` divisor language beyond `A + B·y` (stop trigger S12).
-/

open Polynomial

namespace Risch.JacK.Mum

variable {k : Type*} [Field k]

/-- `A(a + t)` as a power series. -/
noncomputable abbrev sh (a : k) (A : k[X]) : PowerSeries k := (A.comp (X + C a) : PowerSeries k)

lemma sh_add (a : k) (A B : k[X]) : sh a (A + B) = sh a A + sh a B := by
  simp only [sh, add_comp, Polynomial.coe_add]
lemma sh_sub (a : k) (A B : k[X]) : sh a (A - B) = sh a A - sh a B := by
  simp only [sh, sub_comp, Polynomial.coe_sub]
lemma sh_mul (a : k) (A B : k[X]) : sh a (A * B) = sh a A * sh a B := by
  simp only [sh, mul_comp, Polynomial.coe_mul]
lemma sh_pow (a : k) (A : k[X]) (n : ℕ) : sh a (A ^ n) = sh a A ^ n := by
  simp only [sh, pow_comp, Polynomial.coe_pow]

/-- The norm `A² − B²P`. -/
noncomputable def nrm (P A B : k[X]) : k[X] := A ^ 2 - B ^ 2 * P

/-- **Branches are unique** given the constant term (`2 ≠ 0`). -/
lemma branch_unique (h2 : (2 : k) ≠ 0) {F Y Y' : PowerSeries k} (hY : Y ^ 2 = F) (hY' : Y' ^ 2 = F)
    (h0 : PowerSeries.constantCoeff Y = PowerSeries.constantCoeff Y')
    (hu : PowerSeries.constantCoeff Y ≠ 0) : Y = Y' := by
  have hprod : (Y - Y') * (Y + Y') = 0 := by
    rw [show (Y - Y') * (Y + Y') = Y ^ 2 - Y' ^ 2 by ring, hY, hY', sub_self]
  have hne : Y + Y' ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, ← h0, map_zero, ← two_mul] at this
    exact hu ((mul_eq_zero.1 this).resolve_left h2)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right hne)

lemma branch_exists (h2 : (2 : k) ≠ 0) (P : k[X]) {a b : k} (hb : b ≠ 0)
    (hab : b ^ 2 = P.eval a) : ∃ Y : PowerSeries k, Y ^ 2 = sh a P ∧ PowerSeries.constantCoeff Y = b :=
  Risch.JacK.Unram.exists_branch_gen (sh a P) b (by
    rw [sh, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hab])
    (isUnit_iff_ne_zero.2 (mul_ne_zero h2 hb))

open Classical in
/-- **The branch** at `(a, b)` (`0` if there is none). -/
noncomputable def br (P : k[X]) (a b : k) : PowerSeries k :=
  if h : ∃ Y : PowerSeries k, Y ^ 2 = sh a P ∧ PowerSeries.constantCoeff Y = b then
    Classical.choose h else 0

lemma br_spec (h2 : (2 : k) ≠ 0) (P : k[X]) {a b : k} (hb : b ≠ 0) (hab : b ^ 2 = P.eval a) :
    br P a b ^ 2 = sh a P ∧ PowerSeries.constantCoeff (br P a b) = b := by
  have h := branch_exists h2 P hb hab
  simp only [br, h, ↓reduceDIte]; exact Classical.choose_spec h

lemma br_neg (h2 : (2 : k) ≠ 0) (P : k[X]) {a b : k} (hb : b ≠ 0) (hab : b ^ 2 = P.eval a) :
    br P a (-b) = -br P a b := by
  have h1 := br_spec h2 P hb hab
  have h2' := br_spec h2 P (neg_ne_zero.2 hb) (by rw [neg_sq, hab])
  exact branch_unique h2 h2'.1 (by rw [neg_sq, h1.1]) (by rw [h2'.2, map_neg, h1.2])
    (by rw [h2'.2]; exact neg_ne_zero.2 hb)

open Classical in
/-- **The order of `A + B·y` at the point `(a, b)`.** -/
noncomputable def ordAt (P A B : k[X]) (a b : k) : ℕ∞ :=
  if b = 0 then (sh a (nrm P A B)).order else (sh a A + sh a B * br P a b).order

/-- **F1: the two points over `a` add up to the norm's order.** -/
theorem ordAt_add_neg (h2 : (2 : k) ≠ 0) (P A B : k[X]) {a b : k} (hb : b ≠ 0)
    (hab : b ^ 2 = P.eval a) :
    ordAt P A B a b + ordAt P A B a (-b) = (sh a (nrm P A B)).order := by
  have hs := br_spec h2 P hb hab
  simp only [ordAt, hb, neg_eq_zero, ↓reduceIte]
  rw [br_neg h2 P hb hab, ← PowerSeries.order_mul]
  congr 1
  rw [nrm, sh_sub, sh_mul, sh_pow, sh_pow, ← hs.1]; ring

/-- The product `(A₁ + B₁y)(A₂ + B₂y) = (A₁A₂ + B₁B₂P) + (A₁B₂ + A₂B₁)y`. -/
noncomputable def mulA (P A₁ B₁ A₂ B₂ : k[X]) : k[X] := A₁ * A₂ + B₁ * B₂ * P
noncomputable def mulB (A₁ B₁ A₂ B₂ : k[X]) : k[X] := A₁ * B₂ + A₂ * B₁

lemma nrm_mul (P A₁ B₁ A₂ B₂ : k[X]) :
    nrm P (mulA P A₁ B₁ A₂ B₂) (mulB A₁ B₁ A₂ B₂) = nrm P A₁ B₁ * nrm P A₂ B₂ := by
  simp only [nrm, mulA, mulB]; ring

/-- **F1′: multiplicativity.** -/
theorem ordAt_mul (h2 : (2 : k) ≠ 0) (P A₁ B₁ A₂ B₂ : k[X]) (a b : k)
    (hab : b ≠ 0 → b ^ 2 = P.eval a) :
    ordAt P (mulA P A₁ B₁ A₂ B₂) (mulB A₁ B₁ A₂ B₂) a b =
      ordAt P A₁ B₁ a b + ordAt P A₂ B₂ a b := by
  by_cases hb : b = 0
  · simp only [ordAt, hb, ↓reduceIte, nrm_mul, sh_mul, PowerSeries.order_mul]
  · have hs := br_spec h2 P hb (hab hb)
    simp only [ordAt, hb, ↓reduceIte, ← PowerSeries.order_mul]
    congr 1
    simp only [mulA, mulB, sh_add, sh_mul]
    rw [← hs.1]; ring

end Risch.JacK.Mum
