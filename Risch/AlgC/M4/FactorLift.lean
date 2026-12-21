import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.LinearCombination
import Risch.Lint.DroppedHyp

/-!
# ADR 0062: coprime factor lifting over an `I`-adically complete ring (for Lemma 5)

If `P` is monic over `R`, `I`-adically complete, and `P ≡ ḡ·h̄` modulo `I` with `ḡ`, `h̄` monic and coprime, then
`P = g·h` with `g`, `h` monic lifting `ḡ`, `h̄`. Newton's iteration on the first factor only:
`g ↦ g + (t·(P mod g)) mod g`, where `s·ḡ + t·h̄ = 1`; `P mod gₙ` has coefficients in `I^{n+1}`; the `gₙ` converge
coefficientwise (precompleteness), and `P mod g = 0` at the limit (Hausdorff). Mathlib's `HenselianRing` covers only
simple roots.
-/

open Polynomial

namespace Risch.AlgC.M4.FactorLift

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Polynomials with coefficients in `I^k`. -/
noncomputable abbrev IX (k : ℕ) : Ideal R[X] := Ideal.map (C : R →+* R[X]) (I ^ k)

theorem mem_IX_iff (k : ℕ) (p : R[X]) : p ∈ IX I k ↔ p.map (Ideal.Quotient.mk (I ^ k)) = 0 := by
  rw [← coe_mapRingHom, ← RingHom.mem_ker, ker_mapRingHom, Ideal.mk_ker]

theorem coeff_mem_of_mem_IX {k : ℕ} {p : R[X]} (h : p ∈ IX I k) (i : ℕ) : p.coeff i ∈ I ^ k :=
  Ideal.mem_map_C_iff.1 h i

theorem mul_mem_IX {a b : ℕ} {p q : R[X]} (hp : p ∈ IX I a) (hq : q ∈ IX I b) : p * q ∈ IX I (a + b) := by
  rw [IX, pow_add, Ideal.map_mul]; exact Ideal.mul_mem_mul hp hq

theorem IX_mono {a b : ℕ} (h : a ≤ b) : IX I b ≤ IX I a := Ideal.map_mono (Ideal.pow_le_pow_right h)

theorem mod_mem_IX {k : ℕ} {p g : R[X]} (hg : g.Monic) (hp : p ∈ IX I k) : p %ₘ g ∈ IX I k := by
  rw [mem_IX_iff] at hp ⊢; rw [map_modByMonic _ hg, hp, zero_modByMonic]

theorem div_mem_IX {k : ℕ} {p g : R[X]} (hg : g.Monic) (hp : p ∈ IX I k) : p /ₘ g ∈ IX I k := by
  rw [mem_IX_iff] at hp ⊢; rw [map_divByMonic _ hg, hp, zero_divByMonic]

/-- The Newton step on the first factor. -/
noncomputable def step (P t g : R[X]) : R[X] := g + (t * (P %ₘ g)) %ₘ g

/-- The iteration. -/
noncomputable def seq (P t g₀ : R[X]) : ℕ → R[X]
  | 0 => g₀
  | n + 1 => step P t (seq P t g₀ n)

omit [CommRing R] in
theorem key_identity {A : Type*} [CommRing A] (P g h r a q s t : A) (h1 : r + g * h = P) (h2 : a + g * q = t * r) :
    P = (g + a) * (h + (s * r + q * h)) - (a * (s * r + q * h) + r * (s * g + t * h - 1)) := by
  linear_combination (-1 : A) * h1 - h * h2

variable [Nontrivial R]

/-- **One step.** If `s·g + t·(P /ₘ g) − 1 ∈ I[X]` and `P mod g ∈ I^{n+1}[X]`, then the step `g'` is monic of the same
degree, `g' − g ∈ I^{n+1}[X]`, and `P mod g' ∈ I^{n+2}[X]`. -/
theorem step_spec (P s t g : R[X]) (hg : g.Monic) (n : ℕ)
    (hε : s * g + t * (P /ₘ g) - 1 ∈ IX I 1) (hr : P %ₘ g ∈ IX I (n + 1)) :
    (step P t g).Monic ∧ (step P t g).natDegree = g.natDegree ∧ step P t g - g ∈ IX I (n + 1) ∧
      P %ₘ step P t g ∈ IX I (n + 2) := by
  set r := P %ₘ g
  set h := P /ₘ g
  set a := (t * r) %ₘ g
  set q := (t * r) /ₘ g
  set ε := s * g + t * h - 1
  have hdeg : a.degree < g.degree := degree_modByMonic_lt _ hg
  have hmon : (step P t g).Monic := hg.add_of_left hdeg
  have hnat : (step P t g).natDegree = g.natDegree := by
    rw [step, natDegree_add_eq_left_of_degree_lt hdeg]
  have htr : t * r ∈ IX I (n + 1) := Ideal.mul_mem_left _ _ hr
  have ha : a ∈ IX I (n + 1) := mod_mem_IX I hg htr
  have hq : q ∈ IX I (n + 1) := div_mem_IX I hg htr
  set b := s * r + q * h
  have hb : b ∈ IX I (n + 1) := Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr) (Ideal.mul_mem_right _ _ hq)
  have hE : a * b + r * ε ∈ IX I (n + 2) := by
    refine Ideal.add_mem _ (IX_mono I (by omega) (mul_mem_IX I ha hb)) ?_
    exact IX_mono I (by omega) (mul_mem_IX I hr hε)
  have hP : P = step P t g * (h + b) - (a * b + r * ε) :=
    key_identity P g h r a q s t (modByMonic_add_div P g) (modByMonic_add_div (t * r) g)
  refine ⟨hmon, hnat, by rw [step, add_sub_cancel_left]; exact ha, ?_⟩
  rw [mem_IX_iff] at hE ⊢
  have hmap : P.map (Ideal.Quotient.mk (I ^ (n + 2))) =
      (step P t g).map (Ideal.Quotient.mk (I ^ (n + 2))) * (h + b).map (Ideal.Quotient.mk (I ^ (n + 2))) := by
    conv_lhs => rw [hP]
    rw [Polynomial.map_sub, hE, sub_zero, Polynomial.map_mul]
  rw [map_modByMonic _ hmon, hmap]
  exact (modByMonic_eq_zero_iff_dvd (hmon.map (Ideal.Quotient.mk (I ^ (n + 2))))).2 (dvd_mul_right _ _)

omit [Nontrivial R] in
theorem smod_iff (x y : R) (k : ℕ) : x ≡ y [SMOD I ^ k • (⊤ : Submodule R R)] ↔ x - y ∈ I ^ k := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

omit [Nontrivial R] in
theorem coeff_limit (d : ℕ) (L : ℕ → R) (i : ℕ) :
    (X ^ d + ∑ j ∈ Finset.range d, C (L j) * X ^ j).coeff i = if i < d then L i else if i = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> first | omega | simp

omit [Nontrivial R] in
theorem monic_limit (d : ℕ) (L : ℕ → R) : (X ^ d + ∑ j ∈ Finset.range d, C (L j) * X ^ j).Monic := by
  refine monic_X_pow_add ?_
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)

section Lift

variable {S : Type*} [CommRing S] (φ : R →+* S) (hker : RingHom.ker φ = I)
include hker

omit [Nontrivial R] in
theorem mem_IX_one_iff (p : R[X]) : p ∈ IX I 1 ↔ p.map φ = 0 := by
  rw [IX, pow_one, ← hker, ← ker_mapRingHom, RingHom.mem_ker, coe_mapRingHom]

/-- **Coprime factor lifting (two factors).** -/
theorem lift2 [IsAdicComplete I R] (hsurj : Function.Surjective φ) [Nontrivial S] (P : R[X]) (hP : P.Monic)
    (gb hb : S[X]) (hgb : gb.Monic) (hcop : IsCoprime gb hb) (hprod : P.map φ = gb * hb) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ g.map φ = gb ∧ h.map φ = hb ∧ P = g * h := by
  obtain ⟨g₀, hg₀, -, hg₀m⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun n => hsurj _) hgb
  obtain ⟨sb, tb, hst⟩ := hcop
  obtain ⟨s, hs⟩ := Polynomial.map_surjective φ hsurj sb
  obtain ⟨t, ht⟩ := Polynomial.map_surjective φ hsurj tb
  have hdivmap : ∀ g : R[X], g.Monic → g.map φ = gb → (P /ₘ g).map φ = hb := by
    intro g hg hgm
    rw [map_divByMonic _ hg, hprod, hgm, mul_divByMonic_cancel_left _ hgb]
  have hε : ∀ g : R[X], g.Monic → g.map φ = gb → s * g + t * (P /ₘ g) - 1 ∈ IX I 1 := by
    intro g hg hgm
    rw [mem_IX_one_iff I φ hker, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      hdivmap g hg hgm, hgm, hs, ht, Polynomial.map_one, hst, sub_self]
  have hr0 : P %ₘ g₀ ∈ IX I 1 := by
    rw [mem_IX_one_iff I φ hker, map_modByMonic _ hg₀m, hprod, hg₀]
    exact (modByMonic_eq_zero_iff_dvd hgb).2 (dvd_mul_right _ _)
  set G := seq P t g₀
  have inv : ∀ n, (G n).Monic ∧ (G n).natDegree = g₀.natDegree ∧ (G n).map φ = gb ∧ P %ₘ G n ∈ IX I (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hg₀m, rfl, hg₀, hr0⟩
    | succ n ih =>
      obtain ⟨hm, hd, hgm, hr⟩ := ih
      obtain ⟨hm', hd', hdiff, hr'⟩ := step_spec I P s t (G n) hm n (hε _ hm hgm) hr
      refine ⟨hm', hd'.trans hd, ?_, hr'⟩
      have h1 := (mem_IX_one_iff I φ hker _).1 (IX_mono I (by omega) hdiff)
      rw [Polynomial.map_sub, sub_eq_zero] at h1
      exact h1.trans hgm
  have hstep : ∀ n, G (n + 1) - G n ∈ IX I (n + 1) := fun n =>
    (step_spec I P s t (G n) (inv n).1 n (hε _ (inv n).1 (inv n).2.2.1) (inv n).2.2.2).2.2.1
  have htel : ∀ m k, G (m + k) - G m ∈ IX I (m + 1) := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (m + k)
      rw [show m + (k + 1) = m + k + 1 by omega]
      have h2 : G (m + k + 1) - G m = (G (m + k + 1) - G (m + k)) + (G (m + k) - G m) := by ring
      rw [h2]
      exact Ideal.add_mem _ (IX_mono I (by omega) this) ih
  have hL : ∀ i, ∃ L : R, ∀ n, (G n).coeff i ≡ L [SMOD I ^ n • (⊤ : Submodule R R)] := by
    intro i
    refine IsPrecomplete.prec inferInstance fun {m n} hmn => ?_
    rw [smod_iff]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have := coeff_mem_of_mem_IX I (IX_mono I (a := m) (b := m + 1) (by omega) (htel m k)) i
    rw [coeff_sub] at this
    rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 this
  choose L hL using hL
  set d := g₀.natDegree
  set g := X ^ d + ∑ j ∈ Finset.range d, C (L j) * X ^ j
  have hgm : g.Monic := monic_limit d L
  have hgn : ∀ n, g - G n ∈ IX I n := by
    intro n
    refine Ideal.mem_map_C_iff.2 fun i => ?_
    rw [coeff_sub, coeff_limit]
    obtain ⟨hm, hd, -, -⟩ := inv n
    split_ifs with hi hid
    · rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 ((smod_iff I _ _ n).1 (hL i n))
    · rw [hid, ← hd, hm.coeff_natDegree, sub_self]; exact Ideal.zero_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_self]; exact Ideal.zero_mem _
  have hmod : P %ₘ g = 0 := by
    ext i
    rw [coeff_zero]
    refine IsHausdorff.haus inferInstance _ fun n => (smod_iff I _ _ n).2 ?_
    rw [sub_zero]
    refine coeff_mem_of_mem_IX I ?_ i
    have h1 := (mem_IX_iff I n _).1 (hgn n)
    rw [Polynomial.map_sub, sub_eq_zero] at h1
    rw [mem_IX_iff, map_modByMonic _ hgm, h1, ← map_modByMonic _ (inv n).1]
    exact (mem_IX_iff I n _).1 (IX_mono I (by omega) (inv n).2.2.2)
  have hPg : P = g * (P /ₘ g) := by
    have := modByMonic_add_div P g
    rw [hmod, zero_add] at this; exact this.symm
  have hgmap : g.map φ = gb := by
    have h1 := (mem_IX_one_iff I φ hker _).1 (hgn 1)
    rw [Polynomial.map_sub, sub_eq_zero] at h1
    exact h1.trans (inv 1).2.2.1
  refine ⟨g, P /ₘ g, hgm, hgm.of_mul_monic_left (hPg ▸ hP), hgmap, hdivmap g hgm hgmap, hPg⟩

end Lift

/-- **Coprime factor lifting (finitely many pairwise coprime factors).** -/
theorem liftMany [IsAdicComplete I R] {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S)
    (hker : RingHom.ker φ = I) (hsurj : Function.Surjective φ) {ι : Type*} [DecidableEq ι] (gb : ι → S[X])
    (hgb : ∀ i, (gb i).Monic) (s : Finset ι) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (gb i) (gb j)) :
    ∀ P : R[X], P.Monic → P.map φ = ∏ i ∈ s, gb i →
      ∃ Rf : ι → R[X], (∀ i ∈ s, (Rf i).Monic ∧ (Rf i).map φ = gb i) ∧ P = ∏ i ∈ s, Rf i := by
  induction s using Finset.induction_on with
  | empty =>
    intro P hP hmap
    refine ⟨fun _ => 1, by simp, ?_⟩
    rw [Finset.prod_empty] at hmap ⊢
    refine eq_one_of_monic_natDegree_zero hP ?_
    rw [← hP.natDegree_map φ, hmap, natDegree_one]
  | insert a s ha ih =>
    intro P hP hmap
    rw [Finset.prod_insert ha] at hmap
    have hc : IsCoprime (gb a) (∏ i ∈ s, gb i) := IsCoprime.prod_right fun i hi =>
      hcop a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (fun h : a = i => ha (h ▸ hi))
    obtain ⟨g, h, hg, hh, hgm, hhm, hgh⟩ := lift2 I φ hker hsurj P hP (gb a) _ (hgb a) hc hmap
    obtain ⟨Rf, hRf, hprod⟩ := ih (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj)) h hh hhm
    refine ⟨Function.update Rf a g, fun i hi => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self]; exact ⟨hg, hgm⟩
      · rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi))]; exact hRf i hi
    · rw [Finset.prod_insert ha, Function.update_self, hgh, hprod]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi))]

end Risch.AlgC.M4.FactorLift
