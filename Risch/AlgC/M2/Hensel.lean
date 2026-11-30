import Risch.G5.Defs
import Mathlib.NumberTheory.Padics.Hensel

/-!
# ADR 0058 part A, S3: the Hensel factor of `Yⁿ − a` (A.5, review L-3)

**M2-S14 `exists_hensel_factor`**: at a route (a) prime, the `n`-th root `y` of `a` mod `p` is a
simple root of `den·Yⁿ − num` (`p ∤ n·a`), so Hensel's lemma lifts it to `β ∈ ℤ_p`; `β` is a root of
one of the monic irreducible factors of `Yⁿ − a` over ℚ (its normalized factors). Route (a)'s `K` is
`ℚ[Y]/(F)` for that factor.
-/

open Polynomial

namespace Risch.AlgC.M2

open Risch.G5

section HS

variable {p : ℕ} [Fact p.Prime]

lemma hs_norm_lt_one_iff {z : ℤ_[p]} : ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma hs_isUnit_iff {z : ℤ_[p]} : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [PadicInt.isUnit_iff, Ne, ← hs_norm_lt_one_iff]
  exact ⟨fun h => by rw [h]; exact lt_irrefl _,
    fun h => le_antisymm (PadicInt.norm_le_one z) (not_lt.1 h)⟩

lemma hs_hensel_simple {F : ℤ_[p][X]} {a : ℤ_[p]} (hF : PadicInt.toZMod (F.eval a) = 0)
    (hF' : PadicInt.toZMod (F.derivative.eval a) ≠ 0) :
    ∃ z : ℤ_[p], F.eval z = 0 ∧ PadicInt.toZMod z = PadicInt.toZMod a := by
  have hd : ‖F.derivative.eval a‖ = 1 := PadicInt.isUnit_iff.1 (hs_isUnit_iff.2 hF')
  have hn : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    simp only [coe_aeval_eq_eval]; rw [hd, one_pow]; exact hs_norm_lt_one_iff.2 hF
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hn
  simp only [coe_aeval_eq_eval] at hz hza
  refine ⟨z, hz, ?_⟩
  rw [← sub_eq_zero, ← map_sub]; exact hs_norm_lt_one_iff.1 (hza.trans_eq hd)

end HS

/-- **M2-S14 (L-3).** At a route (a) prime, `Yⁿ − a` has an irreducible monic factor `F` over ℚ with a root `β ∈ ℤ_p` lifting the `n`-th root `y` of `a` mod `p` (Hensel: `p ∤ n·a`, so `y` is a simple root mod `p`). -/
theorem exists_hensel_factor (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (hpn : ¬ p ∣ n) (a : ℚ)
    (ha : pUnit p a = true) (y : ZMod p) (hy : y ^ n * (a.den : ZMod p) = (a.num : ZMod p)) :
    ∃ F : Polynomial ℚ, F.Monic ∧ Irreducible F ∧ F ∣ (Polynomial.X ^ n - Polynomial.C a) ∧
      ∃ β : ℤ_[p], PadicInt.toZMod β = y ∧ Polynomial.aeval (β : ℚ_[p]) F = 0 := by
  -- unpack `ha`
  simp only [pUnit, pInt, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
  obtain ⟨hden, hnum⟩ := ha
  have hden' : ((a.den : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hden (Nat.mod_eq_zero_of_dvd h)
  have hnum' : ((a.num : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact fun h => hnum (Int.emod_eq_zero_of_dvd h)
  have hn' : ((n : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpn
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), zero_mul] at hy; exact hnum' hy.symm
  -- Hensel on `Q = den·Yⁿ − num`
  set Q : ℤ_[p][X] := C (a.den : ℤ_[p]) * X ^ n - C (a.num : ℤ_[p]) with hQ
  set a₀ : ℤ_[p] := ((y.val : ℕ) : ℤ_[p])
  have ha₀ : PadicInt.toZMod a₀ = y := by simp [a₀]
  obtain ⟨β, hβ, hβy⟩ := hs_hensel_simple (F := Q) (a := a₀)
    (by simp [Q, ha₀, mul_comm, hy])
    (by
      simp only [Q]
      rw [derivative_sub, derivative_C_mul, derivative_C, sub_zero, derivative_X_pow, eval_mul,
        eval_C, eval_mul, eval_pow, eval_X, map_mul, map_mul, map_pow, ha₀]
      simp only [map_natCast, Polynomial.eval_natCast]
      exact mul_ne_zero hden' (mul_ne_zero hn' (pow_ne_zero _ hy0)))
  rw [ha₀] at hβy
  -- `β ⁿ = a` in `ℚ_p`
  have hβa : ((β : ℚ_[p])) ^ n = (a : ℚ_[p]) := by
    have h1 : (a.den : ℤ_[p]) * β ^ n = (a.num : ℤ_[p]) := by
      simpa [Q, sub_eq_zero] using hβ
    have h2 := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h1
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_intCast] at h2
    have hd0 : ((a.den : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast a.den_nz
    rw [Rat.cast_def, eq_div_iff hd0, mul_comm, h2]
  -- factor `Xⁿ − a` over ℚ
  classical
  set f : ℚ[X] := X ^ n - C a with hf
  have hfm : f.Monic := monic_X_pow_sub_C a (by omega)
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hroot : aeval (β : ℚ_[p]) f = 0 := by simp [f, hβa]
  have hprod : aeval (β : ℚ_[p]) (UniqueFactorizationMonoid.normalizedFactors f).prod = 0 := by
    obtain ⟨g, hg⟩ := (UniqueFactorizationMonoid.prod_normalizedFactors hf0).symm.dvd
    rw [hg, map_mul, hroot, zero_mul]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨g, hgmem, hg⟩ := hprod
  have hgirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgmem
  refine ⟨g, ?_, hgirr, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgmem, β, hβy, hg⟩
  rw [← UniqueFactorizationMonoid.normalize_normalized_factor g hgmem]
  exact monic_normalize hgirr.ne_zero

end Risch.AlgC.M2
