import Risch.G5.K.DiscRoots
import Risch.G5.K.RedDefs

/-!
# ADR 0058 part A S2: the `p`-adic content through `σ₀` (G5 `RedPrim` over `K`)

`main`'s `pCont_spec`, `primB_coeff`, `primB_pInt`, `primB_pUnit`, `toKK_primB` for `pContσ`, `primBσ`
(`RedDefs`: `padicValRat p` read as `Padic.valuation ∘ σ₀`). `main`'s `padicValRat` arithmetic on `ℚ`
(`not_dvd_num_of_dvd_den`, `padicValRat_neg_of_dvd_den`, `pInt_iff_padicValRat`, `pUnit_iff_padicValRat`,
`pInt_zero`, `padicValRat_p_zpow`) is replaced by `ℚ_[p]`'s valuation: `‖x‖ ≤ 1 ↔ 0 ≤ v(x)`
(`Padic.norm_le_one_iff_val_nonneg`). At a service prime `R` with `R.Realizes σ₀` the readings are the
service's (`primB_pIntK`, `primB_pUnitK`; `pUnitK_of_normσ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Padic

variable {p : ℕ} [hp : Fact p.Prime] (σ₀ : K →+* ℚ_[p]) {n : ℕ} (b : Fin n → K[X])

/-- `pContσ` is the least valuation of a nonzero coefficient. -/
lemma pCont_specσ (hb : b ≠ 0) :
    (∀ k i, (b k).coeff i ≠ 0 → pContσ σ₀ b ≤ (σ₀ ((b k).coeff i)).valuation) ∧
      ∃ k i, (b k).coeff i ≠ 0 ∧ pContσ σ₀ b = (σ₀ ((b k).coeff i)).valuation := by
  set S := Finset.univ.sigma fun k => (b k).support
  set g : (Σ _ : Fin n, ℕ) → WithTop ℤ := fun ki => (((σ₀ ((b ki.1).coeff ki.2)).valuation : ℤ) : WithTop ℤ)
  have hmemS : ∀ k i, (b k).coeff i ≠ 0 → (⟨k, i⟩ : Σ _ : Fin n, ℕ) ∈ S := fun k i h =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_support_iff.2 h⟩
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by by_contra h; push Not at h; exact hb (funext h)
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hk
    exact ⟨_, hmemS k i (mem_support_iff.1 hi)⟩
  obtain ⟨m, hmS, hm⟩ := S.exists_mem_eq_inf hS g
  have hc : pContσ σ₀ b = (σ₀ ((b m.1).coeff m.2)).valuation := by
    rw [pContσ, show (Finset.univ.sigma fun k => (b k).support).inf (fun ki =>
      (((σ₀ ((b ki.1).coeff ki.2)).valuation : ℤ) : WithTop ℤ)) = S.inf g from rfl, hm,
      WithTop.untopD_coe]
  refine ⟨fun k i hki => ?_, m.1, m.2, mem_support_iff.1 (Finset.mem_sigma.1 hmS).2, hc⟩
  have := Finset.inf_le (f := g) (hmemS k i hki)
  rw [hm] at this
  rw [hc]; exact WithTop.coe_le_coe.1 this

lemma primB_coeffσ (k : Fin n) (i : ℕ) :
    (primBσ σ₀ b k).coeff i = (p : K) ^ (-pContσ σ₀ b) * (b k).coeff i := by
  rw [primBσ, coeff_C_mul]

/-- The valuation of a scaled nonzero coefficient. -/
lemma val_primB_coeffσ (k : Fin n) (i : ℕ) (hc : (b k).coeff i ≠ 0) :
    (σ₀ ((primBσ σ₀ b k).coeff i)).valuation = -pContσ σ₀ b + (σ₀ ((b k).coeff i)).valuation := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [primB_coeffσ, map_mul, map_zpow₀, map_natCast,
    Padic.valuation_mul (zpow_ne_zero _ hp0) ((map_ne_zero σ₀).2 hc), Padic.valuation_zpow,
    Padic.valuation_p, mul_one]

/-- **`primBσ` is `σ₀`-integral.** -/
lemma primB_intσ (k : Fin n) (i : ℕ) : ‖σ₀ ((primBσ σ₀ b k).coeff i)‖ ≤ 1 := by
  by_cases hb : b = 0
  · subst hb; simp [primBσ]
  by_cases hc : (b k).coeff i = 0
  · rw [primB_coeffσ, hc, mul_zero, map_zero, norm_zero]; exact zero_le_one
  rw [Padic.norm_le_one_iff_val_nonneg, val_primB_coeffσ σ₀ b k i hc]
  have := (pCont_specσ σ₀ b hb).1 k i hc
  linarith

/-- **`primBσ` has a `σ₀`-unit coefficient** (`b ≠ 0`). -/
lemma primB_unitσ (hb : b ≠ 0) : ∃ k i, ‖σ₀ ((primBσ σ₀ b k).coeff i)‖ = 1 := by
  obtain ⟨k, i, hki, hc⟩ := (pCont_specσ σ₀ b hb).2
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hne : (primBσ σ₀ b k).coeff i ≠ 0 := by
    rw [primB_coeffσ]; exact mul_ne_zero (zpow_ne_zero _ hp0) hki
  refine ⟨k, i, ?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation ((map_ne_zero σ₀).2 hne), val_primB_coeffσ σ₀ b k i hki, hc]
  simp

lemma toKK_primBσ (σ : K →+* PadicAlgCl p) (k : Fin n) :
    toKKσ σ (primBσ σ₀ b k) = C (σ ((p : K) ^ (-pContσ σ₀ b))) * toKKσ σ (b k) := by
  rw [primBσ, toKKσ, Polynomial.map_mul, Polynomial.map_C]; rfl

end Padic

section Service

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

/-- A `σ₀`-unit is a `p`-unit of the service (the converse of `norm_eq_one_of_pUnitσ`). -/
lemma pUnitK_of_normσ (q : K) (h : ‖σ₀ q‖ = 1) : pUnitK R q = true := by
  simp only [pUnitK, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨(hR.isInt_iff q).2 h.le, fun hz => ?_⟩
  set z : ℤ_[R.p] := ⟨σ₀ q, h.le⟩
  have hm : z ∈ IsLocalRing.maximalIdeal ℤ_[R.p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hR.res_eq q h.le]; exact hz
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hm
  exact absurd h (ne_of_lt hm)

variable {n : ℕ} (b : Fin n → K[X])

lemma primB_pIntK (k : Fin n) (i : ℕ) : pIntK R ((primBσ σ₀ b k).coeff i) = true :=
  (hR.isInt_iff _).2 (primB_intσ σ₀ b k i)

lemma primB_pUnitK (hb : b ≠ 0) : ∃ k i, pUnitK R ((primBσ σ₀ b k).coeff i) = true := by
  obtain ⟨k, i, h⟩ := primB_unitσ σ₀ b hb
  exact ⟨k, i, pUnitK_of_normσ R hR _ h⟩

end Service

end Risch.G5.K
