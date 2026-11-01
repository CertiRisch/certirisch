import Risch.DifferentialAlgebra.MonomialDerivation

/-!
# Normal and special polynomials, simple and reduced elements (ADR 0005, S23)

For a differential field `k` and the monomial derivation `D` of `k[t]` with `Dt = η`
(Mathlib's `Differential.implicitDeriv η`; on `k(t)` it is `monomialDerivation η`):

* `IsNormalPoly η p`: `gcd(p, Dp) = 1`; `IsSpecialPoly η p`: `p ∣ Dp`
  (Bronstein, *Symbolic Integration I*, 2nd ed., Def. 3.4.2, p.92).
* `IsSimpleElt η f`, `IsReducedElt η f`: the denominator of `f ∈ k(t)` is normal,
  resp. special (Def. 3.5.2, p.103).

Signed off 2026-11-01 (ADR 0005, "P4 design").

Basic facts used by the Hermite reduction (P4), proved without irreducible
factorizations where possible:
* `IsNormalPoly.mul` (coprime factors) and `IsNormalPoly.of_dvd` (Thm 3.4.1(i), p.93);
* `IsSpecialPoly.mul`, `IsSpecialPoly.of_dvd` (Thm 3.4.1(ii)–(iii), p.93; the latter
  needs characteristic 0);
* `split_squarefree`: for squarefree `q = s·n` with `s` a gcd of `q` and `Dq`, `s` is
  special and `n` normal (Thm 3.5.1(ii), p.99).
-/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **S23.** `p` is normal: `gcd(p, Dp) = 1` (Bronstein Def. 3.4.2, p.92). -/
def IsNormalPoly (η p : k[X]) : Prop := IsCoprime p ((𝒟 η) p)

/-- **S23.** `p` is special: `p ∣ Dp` (Bronstein Def. 3.4.2, p.92). -/
def IsSpecialPoly (η p : k[X]) : Prop := p ∣ (𝒟 η) p

/-- **S23.** `f` is simple: its (monic, reduced) denominator is normal (Def. 3.5.2, p.103). -/
def IsSimpleElt (η : k[X]) (f : RatFunc k) : Prop := IsNormalPoly η f.denom

/-- **S23.** `f` is reduced: its denominator is special (Def. 3.5.2, p.103). -/
def IsReducedElt (η : k[X]) (f : RatFunc k) : Prop := IsSpecialPoly η f.denom

variable {η : k[X]}

theorem implicitDeriv_mul (a b : k[X]) : (𝒟 η) (a * b) = a * (𝒟 η) b + b * (𝒟 η) a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-! ## Special polynomials -/

theorem IsSpecialPoly.of_isUnit {p : k[X]} (hp : IsUnit p) : IsSpecialPoly η p := hp.dvd

theorem IsSpecialPoly.mul {a b : k[X]} (ha : IsSpecialPoly η a) (hb : IsSpecialPoly η b) :
    IsSpecialPoly η (a * b) := by
  rw [IsSpecialPoly, implicitDeriv_mul]
  exact dvd_add (mul_dvd_mul_left a hb) (by rw [mul_comm a b]; exact mul_dvd_mul_left b ha)

theorem IsSpecialPoly.pow {a : k[X]} (ha : IsSpecialPoly η a) (n : ℕ) :
    IsSpecialPoly η (a ^ n) := by
  induction n with
  | zero => exact IsSpecialPoly.of_isUnit (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul ha

/-- An irreducible factor of a nonzero special polynomial is special (char 0). -/
theorem IsSpecialPoly.of_irreducible_dvd [CharZero k] {p π : k[X]} (hp : IsSpecialPoly η p)
    (hp0 : p ≠ 0) (hπ : Irreducible π) (hπp : π ∣ p) : IsSpecialPoly η π := by
  have hfin : FiniteMultiplicity π p := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit hp0
  obtain ⟨u, hpu, hnu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have he : multiplicity π p ≠ 0 := (multiplicity_ne_zero hfin).mpr hπp
  obtain ⟨e', he'⟩ : ∃ e', multiplicity π p = e' + 1 := Nat.exists_eq_succ_of_ne_zero he
  rw [he'] at hpu
  have hπ0 : π ≠ 0 := hπ.ne_zero
  -- `π^(e'+1) ∣ Dp = π^(e'+1)·Du + u·(e'+1)·π^e'·Dπ`
  have hdivp : π ^ (e' + 1) ∣ (𝒟 η) p := (Dvd.intro u hpu.symm).trans hp
  have hDp : (𝒟 η) p = π ^ (e' + 1) * (𝒟 η) u +
      u * (((e' + 1 : ℕ) : k[X]) * π ^ e' * (𝒟 η) π) := by
    rw [hpu, implicitDeriv_mul, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
      smul_eq_mul]
    ring
  have h1 : π ^ (e' + 1) ∣ u * (((e' + 1 : ℕ) : k[X]) * π ^ e' * (𝒟 η) π) := by
    rw [hDp] at hdivp
    exact (dvd_add_right (dvd_mul_right _ _)).mp hdivp
  have h2 : π ∣ u * (((e' + 1 : ℕ) : k[X]) * (𝒟 η) π) := by
    have e1 : u * (((e' + 1 : ℕ) : k[X]) * π ^ e' * (𝒟 η) π) =
        π ^ e' * (u * (((e' + 1 : ℕ) : k[X]) * (𝒟 η) π)) := by ring
    rw [e1, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at h1
    exact h1
  have hprime := hπ.prime
  rcases hprime.dvd_or_dvd h2 with h | h
  · exact absurd h hnu
  rcases hprime.dvd_or_dvd h with h | h
  · exfalso
    apply hπ.not_isUnit
    refine isUnit_of_dvd_unit h ?_
    rw [← map_natCast C]
    exact isUnit_C.mpr (IsUnit.mk0 _ (by exact_mod_cast Nat.succ_ne_zero e'))
  · exact h

/-- **A factor of a nonzero special polynomial is special** (Bronstein Thm 3.4.1(iii),
p.93; characteristic 0). -/
theorem IsSpecialPoly.of_dvd [CharZero k] {p q : k[X]} (hp : IsSpecialPoly η p) (hp0 : p ≠ 0)
    (hqp : q ∣ p) : IsSpecialPoly η q := by
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [IsSpecialPoly]
  | h₂ x hx => exact IsSpecialPoly.of_isUnit hx
  | h₃ a π _ hπ ih =>
    exact (hp.of_irreducible_dvd hp0 hπ.irreducible ((dvd_mul_right π a).trans hqp)).mul
      (ih ((dvd_mul_left a π).trans hqp))

/-! ## Normal polynomials -/

/-- A factor of a normal polynomial is normal (Bronstein Thm 3.4.1(i), p.93). -/
theorem IsNormalPoly.of_dvd {p q : k[X]} (hp : IsNormalPoly η p) (hqp : q ∣ p) :
    IsNormalPoly η q := by
  obtain ⟨w, rfl⟩ := hqp
  have h := hp.of_mul_left_left
  rw [implicitDeriv_mul] at h
  have h' : IsCoprime q (w * (𝒟 η) q) := by
    have := (IsCoprime.add_mul_left_right h (-(𝒟 η) w))
    convert this using 1; ring
  exact h'.of_mul_right_right

/-- A product of coprime normal polynomials is normal (Bronstein Thm 3.4.1(i), p.93). -/
theorem IsNormalPoly.mul {a b : k[X]} (ha : IsNormalPoly η a) (hb : IsNormalPoly η b)
    (hab : IsCoprime a b) : IsNormalPoly η (a * b) := by
  rw [IsNormalPoly, implicitDeriv_mul]
  refine IsCoprime.mul_left ?_ ?_
  · have : IsCoprime a (b * (𝒟 η) a) := hab.mul_right ha
    convert this.add_mul_left_right ((𝒟 η) b) using 1
    ring
  · have : IsCoprime b (a * (𝒟 η) b) := hab.symm.mul_right hb
    convert this.add_mul_left_right ((𝒟 η) a) using 1

theorem IsNormalPoly.ne_zero {p : k[X]} (hp : IsNormalPoly η p) : p ≠ 0 := by
  rintro rfl
  rw [IsNormalPoly, map_zero] at hp
  exact not_isCoprime_zero_zero hp

/-! ## Splitting a squarefree polynomial -/

/-- **Splitting a squarefree polynomial** (Bronstein Thm 3.5.1(ii), p.99): if `q = s·n`
is squarefree and `s` is a gcd of `q` and `Dq` (it divides `Dq`, and every common
divisor of `q` and `Dq` divides `s`), then `s` is special and `n` is normal. -/
theorem split_squarefree {q s n : k[X]} (hq : Squarefree q) (hsn : q = s * n)
    (hsD : s ∣ (𝒟 η) q) (hgcd : ∀ π, π ∣ q → π ∣ (𝒟 η) q → π ∣ s) :
    IsSpecialPoly η s ∧ IsNormalPoly η n := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn0 : n ≠ 0 := by rintro rfl; exact hq0 (by rw [hsn, mul_zero])
  -- `s` and `n` are coprime, since `q` is squarefree
  have hcop : IsCoprime s n := by
    refine isCoprime_of_irreducible_dvd (fun h => hn0 h.2) fun π hπ hπs hπn => ?_
    exact hπ.not_isUnit (hq π (hsn ▸ mul_dvd_mul hπs hπn))
  refine ⟨?_, ?_⟩
  · have : s ∣ n * (𝒟 η) s := by
      have h := hsD
      rw [hsn, implicitDeriv_mul] at h
      exact (dvd_add_right (dvd_mul_right _ _)).mp h
    exact hcop.dvd_of_dvd_mul_left this
  · refine isCoprime_of_irreducible_dvd (fun h => hn0 h.1) fun π hπ hπn hπD => ?_
    have hπq : π ∣ q := hsn ▸ dvd_mul_of_dvd_right hπn s
    have hπDq : π ∣ (𝒟 η) q := by
      rw [hsn, implicitDeriv_mul]
      exact dvd_add (dvd_mul_of_dvd_right hπD _) (dvd_mul_of_dvd_left hπn _)
    exact hπ.not_isUnit (hq π (hsn ▸ mul_dvd_mul (hgcd π hπq hπDq) hπn))

end Risch
