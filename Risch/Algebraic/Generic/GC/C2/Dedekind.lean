import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.KummerDedekind
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Trace.Basic
import Risch.Lint.DroppedHyp
import Risch.Algebraic.Generic.GC.C2.Mono

/-!
# Generic declarations from `Dedekind`

The declarations of `Risch.GC.C2.Dedekind` (ADR 0065 C2, amendment A: A-S3 (Kummer–Dedekind, the part used) and A-S6
(Dedekind's criterion, one direction)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the
declarations they use. They live here so that the generic layer (layer 2c) can use them without importing ℚ-located
modules.
-/

namespace Risch.GC.C2
open Ideal Polynomial UniqueFactorizationMonoid
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R] [IsDedekindDomain S] [Module.IsTorsionFree R S]

/-- **A-S3 (the part used).** The Kummer–Dedekind prime of a factor `ḡ` with `ḡᵉ ∣ minpoly mod p`. -/
theorem kd_prime (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}
    (hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤) (hθ : IsIntegral R θ) (g : R[X]) (e : ℕ)
    (he : 1 ≤ e) (hgm : (g.map (Ideal.Quotient.mk p)).Monic) (hgi : Irreducible (g.map (Ideal.Quotient.mk p)))
    (hge : (g.map (Ideal.Quotient.mk p)) ^ e ∣ (minpoly R θ).map (Ideal.Quotient.mk p)) :
    (Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g})).IsPrime ∧
      Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ≠ ⊥ ∧
      p.map (algebraMap R S) ≤ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ e := by
  classical
  let := Ideal.Quotient.field p
  have hΦ0 : (minpoly R θ).map (Ideal.Quotient.mk p) ≠ 0 := Polynomial.map_monic_ne_zero (minpoly.monic hθ)
  have hmem : g.map (Ideal.Quotient.mk p) ∈ normalizedFactors ((minpoly R θ).map (Ideal.Quotient.mk p)) := by
    rw [Polynomial.mem_normalizedFactors_iff hΦ0]
    exact ⟨hgi, hgm, (dvd_pow_self _ (by omega : e ≠ 0)).trans hge⟩
  set J := ((KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk hp hp0 hx hθ).symm
    ⟨g.map (Ideal.Quotient.mk p), hmem⟩ : Ideal S) with hJ
  have hJspan : J = Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) :=
    KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span hp hmem hp0 hx hθ
  have hJmem : J ∈ normalizedFactors (p.map (algebraMap R S)) :=
    ((KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk hp hp0 hx hθ).symm
      ⟨g.map (Ideal.Quotient.mk p), hmem⟩).2
  have hJprime : Prime J := prime_of_normalized_factor J hJmem
  rw [← hJspan]
  refine ⟨Ideal.isPrime_of_prime hJprime, hJprime.ne_zero, ?_⟩
  have hmult := KummerDedekind.emultiplicity_factors_map_eq_emultiplicity hp hp0 hx hθ hJmem
  have hsymm : (KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk hp hp0 hx hθ ⟨J, hJmem⟩ :
      (R ⧸ p)[X]) = g.map (Ideal.Quotient.mk p) := by
    rw [show (⟨J, hJmem⟩ : {J : Ideal S | J ∈ normalizedFactors (p.map (algebraMap R S))}) =
      (KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk hp hp0 hx hθ).symm
        ⟨g.map (Ideal.Quotient.mk p), hmem⟩ from Subtype.ext rfl, Equiv.apply_symm_apply]
  rw [hsymm] at hmult
  have hle : (e : ℕ∞) ≤ emultiplicity J (p.map (algebraMap R S)) := by
    rw [hmult]; exact le_emultiplicity_of_pow_dvd hge
  exact Ideal.le_of_dvd (pow_dvd_of_le_emultiplicity hle)

omit [IsDomain R] [IsIntegrallyClosed R] [IsDedekindDomain S] [Module.IsTorsionFree R S] in
/-- A polynomial that vanishes mod `p` takes values in `pS`. -/
lemma aeval_mem_map_of_map_eq_zero (p : Ideal R) (θ : S) {Q : R[X]} (hQ : Q.map (Ideal.Quotient.mk p) = 0) :
    aeval θ Q ∈ p.map (algebraMap R S) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hc : Q.coeff i ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, hQ, Polynomial.coeff_zero]
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc)

/-- **A-S6 (Dedekind's criterion, the direction used).** With `p = (π)`, `minpoly R θ = gᵉ·h + π·F₁`, `ḡ` monic
irreducible and coprime to `h̄`, and `e ≥ 2`: `g(θ)` is a uniformizer of `P = span(pS ∪ {g(θ)})` and `F₁(θ) ∉ P`. -/
theorem dedekind_unif (p : Ideal R) [hp : p.IsMaximal] (hp0 : p ≠ ⊥) {θ : S}
    (hx : (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤) (hθ : IsIntegral R θ) (π : R)
    (hπ : p = Ideal.span {π}) (g h F₁ : R[X]) (e : ℕ) (he : 2 ≤ e)
    (hgm : (g.map (Ideal.Quotient.mk p)).Monic) (hgi : Irreducible (g.map (Ideal.Quotient.mk p)))
    (hcop : IsCoprime (g.map (Ideal.Quotient.mk p)) (h.map (Ideal.Quotient.mk p)))
    (hΦ : minpoly R θ = g ^ e * h + C π * F₁) :
    aeval θ g ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) ^ 2 ∧
      aeval θ F₁ ∉ Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g}) := by
  set P := Ideal.span (↑(p.map (algebraMap R S)) ∪ {aeval θ g})
  have hπp : π ∈ p := hπ ▸ Ideal.mem_span_singleton_self π
  have hge : (g.map (Ideal.Quotient.mk p)) ^ e ∣ (minpoly R θ).map (Ideal.Quotient.mk p) := by
    rw [hΦ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      (Ideal.Quotient.eq_zero_iff_mem).2 hπp, map_zero, zero_mul, add_zero]
    exact dvd_mul_right _ _
  obtain ⟨hPp, hP0, hle⟩ := kd_prime p hp0 hx hθ g e (by omega) hgm hgi hge
  have hPtop : P ≠ ⊤ := hPp.ne_top
  have hgP : aeval θ g ∈ P := Ideal.subset_span (Or.inr rfl)
  have hpP2 : p.map (algebraMap R S) ≤ P ^ 2 := hle.trans (Ideal.pow_le_pow_right he)
  -- `P ≤ P²` is impossible
  have hnot : ¬ P ≤ P ^ 2 := by
    intro h
    have : P ^ 2 < P ^ 1 := (Ideal.pow_right_strictAnti P hP0 hPtop) (show 1 < 2 by norm_num)
    rw [pow_one] at this
    exact absurd h (not_le_of_gt this)
  have hU : aeval θ g ∉ P ^ 2 := by
    intro hg2
    apply hnot
    rw [Ideal.span_le]
    rintro z (hz | hz)
    · exact hpP2 hz
    · rw [Set.mem_singleton_iff.1 hz]; exact hg2
  refine ⟨hU, fun hF => ?_⟩
  -- `h(θ) ∉ P` from coprimality
  have hhP : aeval θ h ∉ P := by
    intro hhP
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨U, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective u
    obtain ⟨V, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective v
    have h0 : (U * g + V * h - 1).map (Ideal.Quotient.mk p) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, huv,
        Polynomial.map_one, sub_self]
    have hm := aeval_mem_map_of_map_eq_zero p θ h0
    rw [map_sub, map_add, map_mul, map_mul, map_one] at hm
    have h1 : (1 : S) ∈ P := by
      have hsum : aeval θ U * aeval θ g + aeval θ V * aeval θ h ∈ P :=
        P.add_mem (P.mul_mem_left _ hgP) (P.mul_mem_left _ hhP)
      have := P.sub_mem hsum (hle.trans (Ideal.pow_le_self (by omega)) hm)
      rwa [sub_sub_cancel] at this
    exact hPtop ((Ideal.eq_top_iff_one P).2 h1)
  -- the equation at θ
  have heq : aeval θ g ^ e * aeval θ h = -(algebraMap R S π * aeval θ F₁) := by
    have h0 := minpoly.aeval R θ
    rw [hΦ, map_add, map_mul, map_mul, map_pow, aeval_C] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hπe : algebraMap R S π ∈ P ^ e := hle (Ideal.mem_map_of_mem _ hπp)
  have hprod : aeval θ h * aeval θ g ^ e ∈ P ^ (e + 1) := by
    rw [mul_comm, heq, pow_succ]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_mul hπe hF)
  rcases Ideal.IsPrime.mul_mem_pow P hprod with h1 | h1
  · exact hhP h1
  · exact pow_notMem_pow_succ hP0 hgP hU e h1

end Risch.GC.C2
