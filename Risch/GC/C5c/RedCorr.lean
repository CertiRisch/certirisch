import Risch.GC.C5c.ZqPID
import Risch.GC.C5c.RedIneq

/-!
# ADR 0065 C5c-3, S1: places under a field isomorphism (§19.24)

Generic (`corrHOS`, `val_corrHOS`): two Dedekind domains `R₁ ⊆ L₁`, `R₂ ⊆ L₂` with fraction fields linked by a ring
isomorphism `ψ : L₁ ≃+* L₂`. If `ψ` maps `R₁` into the valuation ring of a height-one prime `Q` of `R₂`, then
`P = {y ∈ R₁ | v_Q(ψ y) < 1}` is a height-one prime of `R₁` and `v_P = v_Q ∘ ψ` on all of `L₁`.

Applied with `ψ = φ` (a prime of `OC C.atInf` not over `t` gives a finite place of `C`) and `ψ = φ⁻¹` (a finite place
with `x ≠ 0` gives a prime of `OC C.atInf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open IsDedekindDomain

section Generic

variable {R₁ R₂ L₁ L₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁] [Field L₁] [Algebra R₁ L₁] [IsFractionRing R₁ L₁]
  [CommRing R₂] [IsDedekindDomain R₂] [Field L₂] [Algebra R₂ L₂] [IsFractionRing R₂ L₂]
  (ψ : L₁ ≃+* L₂) (Q : HeightOneSpectrum R₂)
  (hint : ∀ y : R₁, Q.valuation L₂ (ψ (algebraMap R₁ L₁ y)) ≤ 1)

/-- `{y ∈ R₁ | v_Q(ψ y) < 1}`. -/
def corrIdeal : Ideal R₁ where
  carrier := {y | Q.valuation L₂ (ψ (algebraMap R₁ L₁ y)) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c y hy := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc _ ≤ 1 * Q.valuation L₂ (ψ (algebraMap R₁ L₁ y)) := by gcongr; exact hint c
      _ < 1 := by rwa [one_mul]

include hint in
lemma corrIdeal_isPrime : (corrIdeal ψ Q hint).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : R₁) ∈ corrIdeal ψ Q hint := by rw [h]; trivial
    change Q.valuation L₂ (ψ (algebraMap R₁ L₁ 1)) < 1 at this
    simp at this
  · change Q.valuation L₂ (ψ (algebraMap R₁ L₁ (a * b))) < 1 at hab
    rw [map_mul, map_mul, map_mul] at hab
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    have ha' : ¬ Q.valuation L₂ (ψ (algebraMap R₁ L₁ a)) < 1 := ha
    have hb' : ¬ Q.valuation L₂ (ψ (algebraMap R₁ L₁ b)) < 1 := hb
    have ha1 := le_antisymm (hint a) (not_lt.1 ha')
    have hb1 := le_antisymm (hint b) (not_lt.1 hb')
    rw [ha1, hb1, one_mul] at hab
    exact lt_irrefl _ hab

include hint in
lemma corrIdeal_ne_bot : corrIdeal ψ Q hint ≠ ⊥ := by
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.ne_bot
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₁) (ψ.symm (algebraMap R₂ L₂ q))
  simp only at hs
  have hs0 : (s : R₁) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hdiv : IsLocalization.mk' L₁ a s = algebraMap R₁ L₁ a / algebraMap R₁ L₁ s := IsFractionRing.mk'_eq_div s
  have hsL : algebraMap R₁ L₁ s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R₁ L₁)).2 hs0
  have ha : ψ (algebraMap R₁ L₁ a) = algebraMap R₂ L₂ q * ψ (algebraMap R₁ L₁ s) := by
    rw [← ψ.apply_symm_apply (algebraMap R₂ L₂ q), ← hs, hdiv, ← map_mul, div_mul_cancel₀ _ hsL]
  intro hbot
  have hmem : a ∈ corrIdeal ψ Q hint := by
    change Q.valuation L₂ _ < 1
    rw [ha, map_mul]
    calc _ ≤ Q.valuation L₂ (algebraMap R₂ L₂ q) * 1 := by gcongr; exact hint s
      _ < 1 := by rw [mul_one, HeightOneSpectrum.valuation_of_algebraMap]; exact (Q.intValuation_lt_one_iff_mem q).2 hq
  rw [hbot, Ideal.mem_bot] at hmem
  apply hq0
  have h0 : algebraMap R₂ L₂ q = 0 := by
    have : ψ (algebraMap R₁ L₁ a) = 0 := by rw [hmem, map_zero, map_zero]
    rw [ha] at this
    exact (mul_eq_zero.1 this).resolve_right fun h => hsL (ψ.injective (h.trans (map_zero ψ).symm))
  exact (map_eq_zero_iff _ (IsFractionRing.injective R₂ L₂)).1 h0

/-- The height-one prime of `R₁` under `Q`. -/
noncomputable def corrHOS : HeightOneSpectrum R₁ :=
  ⟨corrIdeal ψ Q hint, corrIdeal_isPrime ψ Q hint, corrIdeal_ne_bot ψ Q hint⟩

include hint in
lemma val_le_one_of_corr {z : L₁} (hz : (corrHOS ψ Q hint).valuation L₁ z ≤ 1) :
    Q.valuation L₂ (ψ z) ≤ 1 := by
  obtain ⟨n, d, hnd⟩ := (corrHOS ψ Q hint).exists_primeCompl_mul_eq_of_integer z hz
  have hd : Q.valuation L₂ (ψ (algebraMap R₁ L₁ d)) = 1 :=
    le_antisymm (hint d) (not_lt.1 d.2)
  have := congrArg (fun w => Q.valuation L₂ (ψ w)) hnd
  simp only [map_mul, hd, mul_one] at this
  rw [this]; exact hint n

include hint in
lemma val_eq_one_of_corr {z : L₁} (hz : (corrHOS ψ Q hint).valuation L₁ z = 1) :
    Q.valuation L₂ (ψ z) = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := val_le_one_of_corr ψ Q hint hz.le
  have h2 := val_le_one_of_corr ψ Q hint (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have hne : Q.valuation L₂ (ψ z) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact fun h => hz0 (ψ.injective (h.trans (map_zero ψ).symm))
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

include hint in
/-- **`v_P = v_Q ∘ ψ`.** -/
theorem val_corrHOS (z : L₁) : (corrHOS ψ Q hint).valuation L₁ z = Q.valuation L₂ (ψ z) := by
  set P := corrHOS ψ Q hint
  have hψ0 : ∀ w : L₁, w ≠ 0 → Q.valuation L₂ (ψ w) ≠ 0 := fun w hw => by
    rw [Ne, map_eq_zero]; exact fun h => hw (ψ.injective (h.trans (map_zero ψ).symm))
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L₁
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hexp1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  -- `v_Q(ψ π) < 1`
  have hπlt : Q.valuation L₂ (ψ π) < 1 := by
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer π (by rw [hπ]; exact hexp1.le)
    have hd : Q.valuation L₂ (ψ (algebraMap R₁ L₁ d)) = 1 := le_antisymm (hint d) (not_lt.1 d.2)
    have hdP : P.valuation L₁ (algebraMap R₁ L₁ d) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact (P.intValuation_eq_one_iff).2 d.2
    have hn : n ∈ P.asIdeal := by
      have h' : P.valuation L₁ (algebraMap R₁ L₁ n) < 1 := by rw [← hnd, map_mul, hπ, hdP, mul_one]; exact hexp1
      exact (P.valuation_lt_one_iff_mem n).1 h'
    have := congrArg (fun w => Q.valuation L₂ (ψ w)) hnd
    simp only [map_mul, hd, mul_one] at this
    rw [this]; exact hn
  set k : ℤ := -WithZero.log (Q.valuation L₂ (ψ π))
  have hk : Q.valuation L₂ (ψ π) = WithZero.exp (-k) := by rw [neg_neg, WithZero.exp_log (hψ0 π hπ0)]
  -- every `z ≠ 0` is `π^n·unit`
  have hform : ∀ z : L₁, z ≠ 0 →
      WithZero.log (Q.valuation L₂ (ψ z)) = k * WithZero.log (P.valuation L₁ z) := by
    intro z hz
    have hPz : P.valuation L₁ z ≠ 0 := by rwa [Ne, map_eq_zero]
    set n : ℤ := -WithZero.log (P.valuation L₁ z)
    have hunit : P.valuation L₁ (z * π ^ (-n)) = 1 := by
      rw [map_mul, map_zpow₀, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_log hPz, ← WithZero.exp_add,
        ← WithZero.exp_zero, WithZero.exp_inj]
      simp only [n, smul_eq_mul]; ring
    have h1 := val_eq_one_of_corr ψ Q hint hunit
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hk, ← WithZero.exp_zsmul, ← WithZero.exp_log (hψ0 z hz),
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at h1
    simp only [smul_eq_mul, n] at h1
    linarith
  -- `k = 1`, from a uniformizer of `Q`
  obtain ⟨ρ, hρ⟩ := Q.valuation_exists_uniformizer L₂
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [map_zero] at hρ; exact WithZero.exp_ne_zero hρ.symm
  have hk1 : k = 1 := by
    have hσ : ψ.symm ρ ≠ 0 := fun h => hρ0 (by rw [← ψ.apply_symm_apply ρ, h, map_zero])
    have h := hform (ψ.symm ρ) hσ
    rw [RingEquiv.apply_symm_apply, hρ, WithZero.log_exp] at h
    have hkpos : 0 < k := by
      have : WithZero.exp (-k) < 1 := hk ▸ hπlt
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at this; omega
    have : k * (-WithZero.log (P.valuation L₁ (ψ.symm ρ))) = 1 := by linarith
    exact Int.eq_one_of_mul_eq_one_right hkpos.le this
  -- conclusion
  by_cases hz : z = 0
  · rw [hz, map_zero, map_zero, map_zero]
  · have hPz : P.valuation L₁ z ≠ 0 := by rwa [Ne, map_eq_zero]
    rw [← WithZero.exp_log hPz, ← WithZero.exp_log (hψ0 z hz), hform z hz, hk1, one_mul]

end Generic

end Risch.GC.C5c
