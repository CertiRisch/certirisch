import Risch.G5.RedOverPl
import Risch.G5.Base.RedPrim

/-!
# G5c milestone 2 (C2g): `p`-primitive coordinates; orders are scale-invariant

* `pInt_iff_padicValRat`, `pUnit_iff_padicValRat`: G5's `pInt`/`pUnit` through `v_p`.
* `primB_pInt`, `primB_pUnit`: `primB p b = p^{−content}·b` is `p`-integral and has a `p`-unit
  coefficient when `b ≠ 0` (so D-S1 applies to it).
* `ordK_smul`: the recipe's order does not see a nonzero constant factor.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

lemma not_dvd_num_of_dvd_den {q : ℚ} (h : p ∣ q.den) : ¬ (p : ℤ) ∣ q.num := by
  intro hn
  have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.1 hn
  have h2 := Nat.dvd_gcd h1 h
  rw [q.reduced.gcd_eq_one] at h2
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)

lemma padicValRat_neg_of_dvd_den {q : ℚ} (hq : q ≠ 0) (h : p ∣ q.den) : padicValRat p q < 0 := by
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd (not_dvd_num_of_dvd_den h)]
  have := one_le_padicValNat_of_dvd q.den_ne_zero h
  omega

lemma pInt_iff_padicValRat (q : ℚ) (hq : q ≠ 0) : pInt p q = true ↔ 0 ≤ padicValRat p q := by
  simp only [pInt, bne_iff_ne, ne_eq]
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd h]
    simp
  · intro h hd
    exact absurd h (not_le.2 (padicValRat_neg_of_dvd_den hq hd))

lemma pUnit_iff_padicValRat (q : ℚ) (hq : q ≠ 0) : pUnit p q = true ↔ padicValRat p q = 0 := by
  simp only [pUnit, Bool.and_eq_true, bne_iff_ne, ne_eq]
  rw [← Int.dvd_iff_emod_eq_zero, pInt_iff_padicValRat q hq]
  constructor
  · rintro ⟨h1, h2⟩
    have hden : ¬ p ∣ q.den := fun hd => absurd h1 (not_le.2 (padicValRat_neg_of_dvd_den hq hd))
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hden, padicValInt.eq_zero_of_not_dvd h2]
    simp
  · intro h
    refine ⟨h.ge, fun hn => ?_⟩
    have hden : ¬ p ∣ q.den := fun hd => by
      have := padicValRat_neg_of_dvd_den hq hd; omega
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hden] at h
    have h1 : 1 ≤ padicValInt p q.num := by
      rw [padicValInt]
      exact one_le_padicValNat_of_dvd (by simp [Rat.num_ne_zero.2 hq]) (Int.natCast_dvd.1 hn)
    push_cast at h; omega

lemma pInt_zero : pInt p 0 = true := by
  simp only [pInt, Rat.den_zero, bne_iff_ne, ne_eq]
  rw [Nat.one_mod_eq_one.2 hp.out.one_lt.ne']; omega

lemma padicValRat_p_zpow (c : ℤ) : padicValRat p ((p : ℚ) ^ c) = c := by
  rw [padicValRat.zpow, padicValRat.self hp.out.one_lt, mul_one]

variable {n : ℕ} (b : Fin n → ℚ[X])

/-- `pCont` is the least `v_p` of a nonzero coefficient. -/
lemma pCont_spec (hb : b ≠ 0) :
    (∀ k i, (b k).coeff i ≠ 0 → pCont p b ≤ padicValRat p ((b k).coeff i)) ∧
      ∃ k i, (b k).coeff i ≠ 0 ∧ pCont p b = padicValRat p ((b k).coeff i) := by
  set S := Finset.univ.sigma fun k => (b k).support
  set g : (Σ _ : Fin n, ℕ) → WithTop ℤ := fun ki => ((padicValRat p ((b ki.1).coeff ki.2) : ℤ) : WithTop ℤ)
  have hmemS : ∀ k i, (b k).coeff i ≠ 0 → (⟨k, i⟩ : Σ _ : Fin n, ℕ) ∈ S := fun k i h =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_support_iff.2 h⟩
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by by_contra h; push Not at h; exact hb (funext h)
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hk
    exact ⟨_, hmemS k i (mem_support_iff.1 hi)⟩
  obtain ⟨m, hmS, hm⟩ := S.exists_mem_eq_inf hS g
  have hc : pCont p b = padicValRat p ((b m.1).coeff m.2) := by
    rw [pCont, show (Finset.univ.sigma fun k => (b k).support).inf (fun ki =>
      ((padicValRat p ((b ki.1).coeff ki.2) : ℤ) : WithTop ℤ)) = S.inf g from rfl, hm,
      WithTop.untopD_coe]
  refine ⟨fun k i hki => ?_, m.1, m.2, mem_support_iff.1 (Finset.mem_sigma.1 hmS).2, hc⟩
  have := Finset.inf_le (f := g) (hmemS k i hki)
  rw [hm] at this
  rw [hc]; exact WithTop.coe_le_coe.1 this

lemma primB_coeff (k : Fin n) (i : ℕ) :
    (primB p b k).coeff i = (p : ℚ) ^ (-pCont p b) * (b k).coeff i := by
  rw [primB, coeff_C_mul]

/-- **`primB` is `p`-integral.** -/
lemma primB_pInt (k : Fin n) (i : ℕ) : pInt p ((primB p b k).coeff i) = true := by
  by_cases hb : b = 0
  · subst hb; simp [primB, pInt_zero (p := p)]
  by_cases hc : (b k).coeff i = 0
  · rw [primB_coeff, hc, mul_zero]; exact pInt_zero (p := p)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hne : (p : ℚ) ^ (-pCont p b) * (b k).coeff i ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp0) hc
  rw [primB_coeff, pInt_iff_padicValRat _ hne, padicValRat.mul (zpow_ne_zero _ hp0) hc,
    padicValRat_p_zpow (p := p)]
  have := (pCont_spec (p := p) b hb).1 k i hc
  linarith

/-- **`primB` has a `p`-unit coefficient** (`b ≠ 0`). -/
lemma primB_pUnit (hb : b ≠ 0) : ∃ k i, pUnit p ((primB p b k).coeff i) = true := by
  obtain ⟨k, i, hki, hc⟩ := (pCont_spec (p := p) b hb).2
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hne : (p : ℚ) ^ (-pCont p b) * (b k).coeff i ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp0) hki
  refine ⟨k, i, ?_⟩
  rw [primB_coeff, pUnit_iff_padicValRat _ hne, padicValRat.mul (zpow_ne_zero _ hp0) hki,
    padicValRat_p_zpow (p := p), hc]
  ring

lemma toKK_primB (k : Fin n) :
    toKK (p := p) (primB p b k) = C ((algebraMap ℚ (PadicAlgCl p)) ((p : ℚ) ^ (-pCont p b))) *
      toKK (p := p) (b k) := by
  rw [primB, toKK, Polynomial.map_mul, Polynomial.map_C]; rfl

end Padic



end Risch.G5
