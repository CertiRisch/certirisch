import Mathlib.FieldTheory.Finite.Extension
import Risch.GC.Defs
import Risch.Jac.Disc.Integral

/-!
# General curves: the irreducibility certificate (ADR 0025, stage G1a: S1, S2)

* `rabin`: Rabin's test, the sufficiency direction, over a finite field (Mathlib polynomials). The
  core is Mathlib's `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`.
* The computable checker `rabinCheck` (ADR 0025 G1-E2) agrees with it (`powMod`, `frob` as remainders
  of powers; `%` by a monic polynomial is Mathlib's `%`).
* **S2** `irreducible_of_checkIrrQ`: Rabin over `𝔽_q` ⇒ irreducible over `ℤ_[q]`
  (`Monic.irreducible_of_irreducible_map`) ⇒ over `ℚ_[q]` (Gauss) ⇒ over `ℚ`.
* **S1** `irreducible_of_checkIrr`: S2 for `f(a, y)`, specialization along `evalRingHom a`, then Gauss
  from `ℚ[x]` to `ℚ(x)`.
-/

open Polynomial

namespace Risch.GC

section Rabin

variable {k : Type*} [Field k] [Fintype k]

/-- **Rabin's test (sufficiency).** A monic `g` of degree `n ≥ 1` over a finite field with
`g ∣ X^(qⁿ) − X` and, for every prime `r ∣ n`, `X^(q^(n/r)) − X` coprime to `g`, is irreducible. -/
theorem rabin {g : k[X]} (hg : g.Monic) (hn : 0 < g.natDegree)
    (hdiv : g ∣ X ^ (Fintype.card k) ^ g.natDegree - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ g.natDegree →
      IsCoprime (X ^ (Fintype.card k) ^ (g.natDegree / r) - X : k[X]) g) :
    Irreducible g := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have hgu : ¬ IsUnit g := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hn; exact lt_irrefl 0 hn
  obtain ⟨h, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have hcard : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  -- deg h ∣ n
  have hdn : h.natDegree ∣ g.natDegree := by
    rw [hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, hcard]
    exact hdvd.trans hdiv
  have hpos : 0 < h.natDegree := hirr.natDegree_pos
  -- deg h = n
  have heq : h.natDegree = g.natDegree := by
    by_contra hne
    obtain ⟨m, hm⟩ := hdn
    have hm1 : m ≠ 1 := fun h1 => hne (by rw [hm, h1, mul_one])
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrn : r ∣ g.natDegree := hm ▸ dvd_mul_of_dvd_right hrm _
    have hdr : h.natDegree ∣ g.natDegree / r := by
      obtain ⟨m', rfl⟩ := hrm
      refine ⟨m', ?_⟩
      rw [hm, ← mul_assoc, mul_comm _ r, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
    have h1 : h ∣ X ^ (Fintype.card k) ^ (g.natDegree / r) - X := by
      rw [← hcard]; exact (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hdr
    exact hirr.not_isUnit ((hcop r hr hrn).isUnit_of_dvd' h1 hdvd)
  -- g = h · u with deg u = 0, so g is associated to h
  obtain ⟨u, rfl⟩ := hdvd
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hg0
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hg0
  have hdu : u.natDegree = 0 := by
    rw [natDegree_mul hh0 hu0] at heq; omega
  have huu : IsUnit u := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdu]
    exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun h0 => hu0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdu, h0, map_zero]))
  exact (irreducible_mul_isUnit huu).2 hirr

end Rabin

end Risch.GC
