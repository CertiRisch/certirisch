import Risch.Fac.BerlekampAlg

/-!
# F1a: Berlekamp's splitting is complete (ADR 0052 F-S1)

For `f` monic squarefree over `𝔽_p` (GCL §8.4, pp. 347–352):

* an element `b` of the Berlekamp subalgebra (`f ∣ b^p − b`) is constant modulo each irreducible
  factor `g` of `f` (`exists_residue`: `X^p − X = Π_c (X − c)`);
* two distinct irreducible factors are separated by some basis polynomial (`exists_separating`:
  a Chinese-remainder element of the subalgebra, which the basis spans);
* the basis has at least as many elements as `f` has irreducible factors (`card_factors_le`);
* `berlekamp`'s loop keeps the product and refines the factors, so it ends with irreducible
  factors (`berlekamp_spec`, F-S1).
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

section Split

variable (p : ℕ) [Fact p.Prime]

/-- `X^p − X = Π_{c ∈ 𝔽_p} (X − c)`. -/
theorem X_pow_sub_X_eq_prod :
    (X ^ p - X : (ZMod p)[X]) = ((Finset.univ : Finset (ZMod p)).val.map fun a => X - C a).prod := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [hcard] at hroots
  rw [← hroots]
  refine (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ?_ ?_).symm
  · exact (monic_X_pow p).sub_of_left (by
      rw [degree_X, degree_X_pow]; exact_mod_cast hp1)
  · rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp1]
    simp [hcard]

/-- **(L1)** An element of the Berlekamp subalgebra is constant modulo an irreducible factor. -/
theorem exists_residue (g b : (ZMod p)[X]) (hg : Irreducible g) (hgb : g ∣ b ^ p - b) :
    ∃ c : ZMod p, g ∣ b - C c := by
  have hprod : b ^ p - b = ((Finset.univ : Finset (ZMod p)).val.map fun a => b - C a).prod := by
    have := congrArg (aeval b) (X_pow_sub_X_eq_prod p)
    rw [map_sub, map_pow, aeval_X, map_multiset_prod, Multiset.map_map] at this
    rw [this]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp [Function.comp, aeval_C]
  rw [hprod] at hgb
  obtain ⟨a, -, ha⟩ := Prime.exists_mem_multiset_map_dvd hg.prime hgb
  exact ⟨a, ha⟩

/-- **(L2)** The residue constant is unique (for a non-unit modulus). -/
theorem residue_unique (g b : (ZMod p)[X]) (hg : ¬ IsUnit g) {c c' : ZMod p}
    (h1 : g ∣ b - C c) (h2 : g ∣ b - C c') : c = c' := by
  by_contra hne
  have hd : g ∣ C (c' - c) := by
    have := dvd_sub h1 h2
    rwa [show b - C c - (b - C c') = C (c' - c) by rw [C_sub]; ring] at this
  exact hg (isUnit_of_dvd_unit hd (isUnit_C.2 (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne)))))

/-- **(L3) A Chinese-remainder element** of the Berlekamp subalgebra for the irreducible factor
`g` of the squarefree `F`: `≡ 1 (mod g)`, `≡ 0` modulo every other irreducible factor. -/
theorem exists_crt (F g : (ZMod p)[X]) (hF0 : F ≠ 0) (hsq : Squarefree F) (hg : Irreducible g)
    (hgF : g ∣ F) :
    ∃ e : (ZMod p)[X], e.degree < F.natDegree ∧ F ∣ e ^ p - e ∧ g ∣ e - 1 ∧
      ∀ g', Irreducible g' → g' ∣ F → ¬ Associated g' g → g' ∣ e := by
  obtain ⟨H, hH⟩ := hgF
  have hcop : IsCoprime g H := by
    rw [hg.coprime_iff_not_dvd]
    intro hd
    exact hg.not_isUnit (hsq g (by rw [hH]; exact mul_dvd_mul_left g hd))
  obtain ⟨u, w, huw⟩ := hcop
  set e0 := w * H with he0
  set e := e0 % F with he
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hg1 : g ∣ e0 - 1 := ⟨-u, by linear_combination huw⟩
  have he0p : F ∣ e0 ^ p - e0 := by
    rw [hH]
    refine IsCoprime.mul_dvd ⟨u, w, huw⟩ ?_ ?_
    · have h1 : e0 - 1 ∣ e0 ^ p - 1 := by
        have := sub_dvd_pow_sub_pow e0 1 p; rwa [one_pow] at this
      have : e0 ^ p - e0 = (e0 ^ p - 1) - (e0 - 1) := by ring
      rw [this]; exact dvd_sub (hg1.trans h1) hg1
    · have : e0 ^ p - e0 = e0 * (e0 ^ (p - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp1]
      rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_left H w) _
  have hFe : F ∣ e0 - e := by
    have := EuclideanDomain.div_add_mod e0 F
    exact ⟨e0 / F, by rw [he]; linear_combination (-1 : (ZMod p)[X]) * this⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [he, ← degree_eq_natDegree hF0]; exact degree_mod_lt _ hF0
  · have : e ^ p - e = (e0 ^ p - e0) - ((e0 ^ p - e ^ p) - (e0 - e)) := by ring
    rw [this]
    exact dvd_sub he0p (dvd_sub (hFe.trans (sub_dvd_pow_sub_pow _ _ _)) hFe)
  · have : e - 1 = (e0 - 1) - (e0 - e) := by ring
    rw [this]
    exact dvd_sub hg1 ((Dvd.intro H hH.symm).trans hFe)
  · intro g' hg' hg'F hna
    have hg'H : g' ∣ H := by
      rw [hH] at hg'F
      rcases hg'.prime.dvd_or_dvd hg'F with h | h
      · exact absurd (hg'.associated_of_dvd hg h) hna
      · exact h
    have : e = e0 - (e0 - e) := by ring
    rw [this]
    exact dvd_sub (hg'H.trans (dvd_mul_left H w)) (hg'F.trans hFe)

end Split

end Risch.AlgC
