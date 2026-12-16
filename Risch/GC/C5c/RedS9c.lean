import Risch.GC.C5c.RedS9b
import Risch.AlgC.M4.PointCount

/-!
# ADR 0065 C5c-4, S9b part 5: the reduced minimal polynomial

`ℤ_(p)` is integrally closed with fraction field `ℚ`; for `c ∈ Λ` integral over `ℤ_(p)` in `M = Λ/(Λ ∩ P)`, if every ring
map `M → K̄` killing a maximal ideal over `p` sends `c` to `γ̄`, the reduction of `c`'s minimal polynomial over `ℤ_(p)`
is `(T − γ̄)^{deg}` (lying-over at each irreducible factor). No local instance override here: `charpolyAt` elaborates as
in its definition.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

variable (q : ℕ) [Fact q.Prime]

instance isFractionRing_Zq : IsFractionRing (Zq q) ℚ := by
  haveI := isLocalization_Zq q
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Ideal.span {(q : ℤ)}).primeCompl (Zq q) ℚ

/-- A monic polynomial over a field all of whose monic irreducible factors are `T − a` is `(T − a)^deg`. -/
lemma eq_X_sub_C_pow {F : Type*} [Field F] [DecidableEq F] {f : F[X]} (hf : f.Monic) (a : F)
    (h : ∀ π : F[X], π.Monic → Irreducible π → π ∣ f → π = X - C a) : f = (X - C a) ^ f.natDegree := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  have hall : ∀ b ∈ UniqueFactorizationMonoid.normalizedFactors f, b = X - C a := fun b hb => by
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor b hb
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor b hb
    have hmon : b.Monic := by
      rw [← hnorm]; exact Polynomial.monic_normalize hirr.ne_zero
    exact h b hmon hirr (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hb)
  set m := Multiset.card (UniqueFactorizationMonoid.normalizedFactors f)
  have hrep : UniqueFactorizationMonoid.normalizedFactors f = Multiset.replicate m (X - C a) :=
    Multiset.eq_replicate.2 ⟨rfl, hall⟩
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf0
  rw [hrep, Multiset.prod_replicate] at hassoc
  have heq : (X - C a) ^ m = f := Polynomial.eq_of_monic_of_associated ((monic_X_sub_C a).pow m) hf hassoc
  rw [← heq, natDegree_pow, natDegree_X_sub_C, mul_one]

lemma inv_mem_Zq {a : ℚ} (ha : a ∈ Zq q) (h0 : σq q ⟨a, ha⟩ ≠ 0) : a⁻¹ ∈ Zq q := by
  have hnum : ((a.num : ℤ) : ZMod q) ≠ 0 := by
    intro h
    apply h0
    change ((a : ℚ) : ZMod q) = 0
    rw [Rat.cast_def, h, zero_div]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, a.num = N ∨ a.num = -N := ⟨_, Int.natAbs_eq a.num⟩
  have hnat : ((N : ℕ) : ZMod q) ≠ 0 := by
    intro h; apply hnum
    rcases hN with h' | h'
    · rw [h', Int.cast_natCast, h]
    · rw [h', Int.cast_neg, Int.cast_natCast, h, neg_zero]
  have ha' : a⁻¹ = ((a.den : ℚ)) / (a.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a]
    rw [inv_div]
  rcases hN with h' | h'
  · have : a⁻¹ = ((a.den : ℤ) : ℚ) / ((N : ℕ) : ℚ) := by
      rw [ha', h', Int.cast_natCast, Int.cast_natCast]
    rw [this]; exact mem_Zq_div _ _ hnat
  · have : a⁻¹ = ((-(a.den : ℤ)) : ℚ) / ((N : ℕ) : ℚ) := by
      rw [ha', h']; push_cast; rw [div_neg, neg_div]
    rw [this]; exact mem_Zq_div _ _ hnat

lemma coeff_resPoly {R : DegOnePrime ℚ} (h0 : R.res 0 = 0) (u : ℚ[X]) (i : ℕ) :
    (Risch.AlgC.M4.resPoly R u).coeff i = R.res (u.coeff i) := by
  classical
  rw [Risch.AlgC.M4.resPoly, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hi, h0]

/-- `resPoly` of a `ℤ_(p)`-polynomial is its reduction. -/
lemma resPoly_map {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]} (hR : R.Realizes σ) (r : (Zq R.p)[X]) :
    Risch.AlgC.M4.resPoly R (r.map (Zq R.p).subtype) = r.map (σq R.p) := by
  have h0 : R.res 0 = 0 := by rw [res_eq_σq hR (Zq R.p).zero_mem]; exact map_zero _
  ext i
  rw [coeff_resPoly h0, Polynomial.coeff_map, Polynomial.coeff_map]
  exact res_eq_σq hR (r.coeff i).2

end Risch.GC.C5c
