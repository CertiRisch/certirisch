import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Risch.Lint.DroppedHyp

/-!
# ADR 0065 C2, amendment A: A-S4, the fibre algebra is monogenic (the ideal-theoretic core)

For a Dedekind domain `S`, a prime `P ≠ ⊥`, a subalgebra `M` that hits every residue class mod `P` and contains an
element `w ∈ P ∖ P²`, `M + Pᵉ = S` for every `e` (F2); a Taylor step makes `g(θ)` such an element (F3); and finitely
many primes combine by separating elements (F4). §12.7.2 items 1–3.
-/

namespace Risch.GC.C2

open Ideal Polynomial

section Filtration

variable {S : Type*} [CommRing S] [IsDedekindDomain S]

/-- `w ∈ P ∖ P²` gives `wʲ ∉ Pʲ⁺¹`. -/
lemma pow_notMem_pow_succ {P : Ideal S} [hP : P.IsPrime] (hP0 : P ≠ ⊥) {w : S} (hw : w ∈ P)
    (hw2 : w ∉ P ^ 2) (j : ℕ) : w ^ j ∉ P ^ (j + 1) := by
  have hdvd : P ∣ Ideal.span {w} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem P).2 hw)
  obtain ⟨J, hJ⟩ := hdvd
  have hJP : ¬ P ∣ J := by
    rintro ⟨J', rfl⟩
    apply hw2
    have : Ideal.span {w} ≤ P ^ 2 := by rw [hJ, pow_two, ← mul_assoc]; exact Ideal.mul_le_left
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  intro h
  have hle : Ideal.span {w ^ j} ≤ P ^ (j + 1) := (Ideal.span_singleton_le_iff_mem _).2 h
  rw [← Ideal.span_singleton_pow, hJ, mul_pow] at hle
  have hd : P ^ j * P ∣ P ^ j * J ^ j := by rw [← pow_succ]; exact Ideal.dvd_iff_le.2 hle
  have hPj : P ^ j ≠ 0 := pow_ne_zero _ hP0
  have : P ∣ J ^ j := (mul_dvd_mul_iff_left hPj).1 hd
  exact hJP ((Ideal.prime_of_isPrime hP0 hP).dvd_of_dvd_pow this)

/-- **F1.** `Pʲ ≤ (wʲ) + Pʲ⁺¹` for `w ∈ P ∖ P²`. -/
lemma pow_le_span_sup {P : Ideal S} [hP : P.IsPrime] (hP0 : P ≠ ⊥) {w : S} (hw : w ∈ P)
    (hw2 : w ∉ P ^ 2) (j : ℕ) : P ^ j ≤ Ideal.span {w ^ j} ⊔ P ^ (j + 1) := by
  set I := Ideal.span {w ^ j} ⊔ P ^ (j + 1)
  have hI1 : I ≤ P ^ j := sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hw j))
    (Ideal.pow_le_pow_right (Nat.le_succ j))
  have hdvd : I ∣ P ^ (j + 1) := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime hP0 hP) _).1 hdvd
  have hIe : I = P ^ i := associated_iff_eq.1 hassoc
  have hji : j ≤ i := by
    by_contra hlt
    rw [not_le] at hlt
    have : P ^ i ≤ P ^ j := hIe ▸ hI1
    exact absurd ((Ideal.pow_right_strictAnti P hP0 (Ideal.IsPrime.ne_top hP)).le_iff_ge.1 this)
      (by omega)
  have hij : i ≠ j + 1 := by
    rintro rfl
    exact pow_notMem_pow_succ hP0 hw hw2 j (hIe ▸ le_sup_left (a := Ideal.span {w ^ j})
      (Ideal.mem_span_singleton_self _))
  have : i = j := by omega
  rw [← this, ← hIe]

variable {R : Type*} [CommRing R] [Algebra R S]

/-- **F2.** If `M` hits every class mod `P` and contains `w ∈ P ∖ P²`, then `M` hits every class mod `Pᵉ`. -/
lemma exists_mem_sub_mem_pow (M : Subalgebra R S) {P : Ideal S} [P.IsPrime] (hP0 : P ≠ ⊥)
    (hres : ∀ t : S, ∃ a ∈ M, t - a ∈ P) {w : S} (hwM : w ∈ M) (hw : w ∈ P) (hw2 : w ∉ P ^ 2) :
    ∀ (d j : ℕ) (s : S), s ∈ P ^ j → ∃ a ∈ M, s - a ∈ P ^ (j + d) := by
  intro d
  induction d with
  | zero => intro j s hs; exact ⟨0, M.zero_mem, by simpa using hs⟩
  | succ d ih =>
    intro j s hs
    -- one step: `s ≡ wʲ a₀ (mod Pʲ⁺¹)`
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (pow_le_span_sup hP0 hw hw2 j hs)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    obtain ⟨a₀, ha₀, ht⟩ := hres t
    have hstep : s - w ^ j * a₀ ∈ P ^ (j + 1) := by
      have : s - w ^ j * a₀ = w ^ j * (t - a₀) + z := by rw [← hyz]; ring
      rw [this]
      refine Ideal.add_mem _ ?_ hz
      rw [pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hw j) ht
    obtain ⟨a₁, ha₁, h1⟩ := ih (j + 1) _ hstep
    refine ⟨w ^ j * a₀ + a₁, M.add_mem (M.mul_mem (M.pow_mem hwM j) ha₀) ha₁, ?_⟩
    have : s - (w ^ j * a₀ + a₁) = s - w ^ j * a₀ - a₁ := by ring
    rw [this, show j + (d + 1) = j + 1 + d by omega]
    exact h1

/-- **F2, the form used.** `M + Pᵉ = S`. -/
lemma exists_mem_sub_mem_pow' (M : Subalgebra R S) {P : Ideal S} [P.IsPrime] (hP0 : P ≠ ⊥)
    (hres : ∀ t : S, ∃ a ∈ M, t - a ∈ P) {w : S} (hwM : w ∈ M) (hw : w ∈ P) (hw2 : w ∉ P ^ 2) (e : ℕ)
    (s : S) : ∃ a ∈ M, s - a ∈ P ^ e := by
  simpa using exists_mem_sub_mem_pow M hP0 hres hwM hw hw2 e 0 s (by simp)

/-- **F3 (the Taylor step).** If `g(b) ∈ P` and `g′(b) ∉ P`, and `u ∈ P ∖ P²`, then `g(b) ∉ P²` or
`g(b + u) ∉ P²`. -/
lemma taylor_unif (P : Ideal S) [hP : P.IsPrime] (g : R[X]) (b u : S) (hg' : aeval b (derivative g) ∉ P)
    (hu : u ∈ P) (hu2 : u ∉ P ^ 2) : aeval b g ∉ P ^ 2 ∨ aeval (b + u) g ∉ P ^ 2 := by
  rw [← not_and_or]
  rintro ⟨h0, h1⟩
  have hsq : (Ideal.Quotient.mkₐ R (P ^ 2) u) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hu 2
  have ht := Polynomial.aeval_add_of_sq_eq_zero g (Ideal.Quotient.mkₐ R (P ^ 2) b)
    (Ideal.Quotient.mkₐ R (P ^ 2) u) hsq
  rw [← map_add, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply,
    Polynomial.aeval_algHom_apply, ← map_mul] at ht
  simp only [Ideal.Quotient.mkₐ_eq_mk] at ht
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 h0, (Ideal.Quotient.eq_zero_iff_mem).2 h1, zero_add, eq_comm,
    Ideal.Quotient.eq_zero_iff_mem] at ht
  rcases Ideal.IsPrime.mul_mem_pow P ht with h | h
  · exact hg' h
  · exact hu2 h

omit [IsDedekindDomain S] in
/-- An element outside a maximal ideal `P` is a unit mod `Pᵉ` (an inverse `v` with `h·v − 1 ∈ Pᵉ`). -/
lemma exists_inv_mod_pow {P : Ideal S} (hP : P.IsMaximal) {h : S} (hh : h ∉ P) (e : ℕ) :
    ∃ v : S, h * v - 1 ∈ P ^ e := by
  obtain ⟨y, x, hx, hyx⟩ := hP.exists_inv hh
  refine ⟨y * ∑ k ∈ Finset.range e, x ^ k, ?_⟩
  have h1 : y * h = 1 - x := by rw [← hyx]; ring
  have : h * (y * ∑ k ∈ Finset.range e, x ^ k) - 1 = -(x ^ e) := by
    rw [← mul_assoc, mul_comm h y, h1, mul_neg_geom_sum]; ring
  rw [this]
  exact (Ideal.neg_mem_iff _).2 (Ideal.pow_mem_pow hx e)

/-- **F4 (combining finitely many primes).** If `M` hits every class mod each `Pᵢ^{eᵢ}`, and for each `i` some element
of `M` lies outside `Pᵢ` but in every other `Pⱼ^{eⱼ}`, then `M` hits every class mod all of them at once. -/
lemma exists_mem_sub_mem_forall (M : Subalgebra R S) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Ideal S) (e : ι → ℕ) (hmax : ∀ i ∈ s, (P i).IsMaximal)
    (hloc : ∀ i ∈ s, ∀ t : S, ∃ a ∈ M, t - a ∈ P i ^ e i)
    (hsep : ∀ i ∈ s, ∃ h ∈ M, h ∉ P i ∧ ∀ j ∈ s, j ≠ i → h ∈ P j ^ e j) (t : S) :
    ∃ a ∈ M, ∀ i ∈ s, t - a ∈ P i ^ e i := by
  classical
  -- the idempotent-like elements `E i ∈ M`
  have hE : ∀ i ∈ s, ∃ E ∈ M, E - 1 ∈ P i ^ e i ∧ ∀ j ∈ s, j ≠ i → E ∈ P j ^ e j := by
    intro i hi
    obtain ⟨h, hM, hnot, hoth⟩ := hsep i hi
    obtain ⟨v, hv⟩ := exists_inv_mod_pow (hmax i hi) hnot (e i)
    obtain ⟨m, hm, hvm⟩ := hloc i hi v
    refine ⟨h * m, M.mul_mem hM hm, ?_, fun j hj hji => Ideal.mul_mem_right _ _ (hoth j hj hji)⟩
    have : h * m - 1 = (h * v - 1) - h * (v - m) := by ring
    rw [this]
    exact Ideal.sub_mem _ hv (Ideal.mul_mem_left _ _ hvm)
  choose! E hEM hE1 hE0 using hE
  choose! a haM hat using fun i hi => hloc i hi t
  refine ⟨∑ i ∈ s, E i * a i, M.sum_mem fun i hi => M.mul_mem (hEM i hi) (haM i hi), fun i hi => ?_⟩
  rw [← Finset.add_sum_erase s _ hi]
  have : t - (E i * a i + ∑ j ∈ s.erase i, E j * a j) =
      (t - a i) - (E i - 1) * a i - ∑ j ∈ s.erase i, E j * a j := by ring
  rw [this]
  refine Ideal.sub_mem _ (Ideal.sub_mem _ (hat i hi) (Ideal.mul_mem_right _ _ (hE1 i hi))) ?_
  refine Submodule.sum_mem _ fun j hj => ?_
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
  exact Ideal.mul_mem_right _ _ (hE0 j hj i hi (Ne.symm hji))

end Filtration

end Risch.GC.C2
