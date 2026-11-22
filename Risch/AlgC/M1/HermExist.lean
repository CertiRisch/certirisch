import Risch.AlgC.M1.Herm
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# ADR 0054 stage P4 (M1-S7): Hermite reduction exists for `D_k h = h′ + (k T′/(nT)) h`

The squarefree part `F / gcd(F, F′)` contains every prime of `F` and is squarefree
(`prime_dvd_sq`, `squarefree_sq`). Horowitz–Ostrogradsky for the twisted derivation: with `Rd`
squarefree, containing every prime of `Hd` and of the squarefree `T`, the map
`(H, R) ↦ numerator of D_k(H/Hd) + R/Rd` on `deg H < deg Hd`, `deg R < deg Rd` is injective
(`herm_kernel`: a pole of order `m` of `H/Hd` at a prime `V` gives one of order `m + 1`, coefficient
`(k t − n m)·V′ ≠ 0` mod `V`), hence bijective onto polynomials of degree `< deg Hd + deg Rd`
(`hermL_surjective`).
-/

namespace Risch.AlgC.M1.SqfPart

open Polynomial

/-- The squarefree part `F / gcd(F, F′)`. -/
noncomputable def sq (F : ℚ[X]) : ℚ[X] := F / normalize (EuclideanDomain.gcd F (derivative F))

lemma sq_mul_gcd {F : ℚ[X]} (hF : F ≠ 0) :
    sq F * normalize (EuclideanDomain.gcd F (derivative F)) = F := by
  have hG : normalize (EuclideanDomain.gcd F (derivative F)) ≠ 0 := by
    rw [Ne, normalize_eq_zero]; exact fun h0 => hF (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
  rw [mul_comm, sq]
  exact EuclideanDomain.mul_div_cancel' hG (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_left _ _))

lemma deriv_pow_mul (V B : ℚ[X]) (e : ℕ) (he : 1 ≤ e) :
    derivative (V ^ e * B) = V ^ (e - 1) * ((e : ℚ[X]) * derivative V * B + V * derivative B) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  rw [derivative_mul, derivative_pow]
  simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

lemma not_dvd_derivative {V : ℚ[X]} (hV : Prime V) : ¬ V ∣ derivative V := by
  intro h
  have h0 : V ≠ 0 := hV.ne_zero
  have hdeg : 0 < V.natDegree := by
    by_contra h'
    have : V = Polynomial.C (V.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    exact hV.not_isUnit (this ▸ isUnit_C.2 (isUnit_iff_ne_zero.2 (by
      intro hc; apply h0; rw [this, hc, map_zero])))
  have hd0 : derivative V ≠ 0 := by
    intro hd
    have := natDegree_eq_zero_of_derivative_eq_zero hd
    omega
  have := Polynomial.natDegree_le_of_dvd h hd0
  have := Polynomial.natDegree_derivative_lt (p := V) (by omega)
  omega

/-- Every prime factor of `F` divides `F / gcd(F, F′)`. -/
theorem prime_dvd_sq {F V : ℚ[X]} (hF : F ≠ 0) (hV : Prime V) (hVF : V ∣ F) : V ∣ sq F := by
  have hfin := FiniteMultiplicity.of_not_isUnit hV.not_unit hF
  obtain ⟨B, hFB, hVB⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set e := multiplicity V F with he
  have he1 : 1 ≤ e := by
    rw [he]; exact Nat.one_le_iff_ne_zero.2 ((multiplicity_ne_zero hfin).2 hVF)
  by_contra hS
  have hG : V ^ e ∣ normalize (EuclideanDomain.gcd F (derivative F)) :=
    hV.pow_dvd_of_dvd_mul_left e hS (by rw [sq_mul_gcd hF]; exact ⟨B, hFB⟩)
  have hd : V ^ e ∣ derivative F :=
    hG.trans (normalize_dvd_iff.2 (EuclideanDomain.gcd_dvd_right _ _))
  rw [hFB, deriv_pow_mul V B e he1] at hd
  have hd' : V ∣ (e : ℚ[X]) * derivative V * B + V * derivative B := by
    have : V ^ e = V ^ (e - 1) * V := by rw [← pow_succ, Nat.sub_add_cancel he1]
    rw [this] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hV.ne_zero)).1 hd
  have h1 : V ∣ (e : ℚ[X]) * derivative V * B := (dvd_add_left (dvd_mul_right V _)).1 hd'
  rcases hV.dvd_or_dvd h1 with h2 | h2
  · rcases hV.dvd_or_dvd h2 with h3 | h3
    · apply hV.not_isUnit
      exact isUnit_of_dvd_unit h3 (by
        rw [← map_natCast Polynomial.C]
        exact isUnit_C.2 (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))))
    · exact not_dvd_derivative hV h3
  · exact hVB h2

/-- `F / gcd(F, F′)` is squarefree. -/
theorem squarefree_sq {F : ℚ[X]} (hF : F ≠ 0) : Squarefree (sq F) := by
  intro y hy
  by_contra hyu
  have hS0 : sq F ≠ 0 := fun h0 => hF (by rw [← sq_mul_gcd hF, h0, zero_mul])
  have hy0 : y ≠ 0 := fun h0 => hS0 (by rw [h0, zero_mul] at hy; exact zero_dvd_iff.1 hy)
  obtain ⟨V, hVirr, hVy⟩ := WfDvdMonoid.exists_irreducible_factor hyu hy0
  have hV : Prime V := hVirr.prime
  have hVV : V * V ∣ sq F := (mul_dvd_mul hVy hVy).trans hy
  have hVF : V ∣ F := (dvd_mul_right V V).trans (hVV.trans ⟨_, (sq_mul_gcd hF).symm⟩)
  have hfin := FiniteMultiplicity.of_not_isUnit hV.not_isUnit hF
  obtain ⟨B, hFB, hVB⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set e := multiplicity V F with he
  have he1 : 1 ≤ e := by rw [he]; exact Nat.one_le_iff_ne_zero.2 ((multiplicity_ne_zero hfin).2 hVF)
  have hd : V ^ (e - 1) ∣ derivative F := by
    rw [hFB, deriv_pow_mul V B e he1]; exact dvd_mul_right _ _
  have hf : V ^ (e - 1) ∣ F := by
    rw [hFB]; exact (pow_dvd_pow V (Nat.sub_le e 1)).trans (dvd_mul_right _ _)
  have hG : V ^ (e - 1) ∣ normalize (EuclideanDomain.gcd F (derivative F)) :=
    dvd_normalize_iff.2 (EuclideanDomain.dvd_gcd hf hd)
  have hbig : V ^ (e + 1) ∣ F := by
    rw [← sq_mul_gcd hF]
    have : V ^ (e + 1) = (V * V) * V ^ (e - 1) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    rw [this]; exact mul_dvd_mul hVV hG
  have := hfin.le_multiplicity_of_pow_dvd hbig
  omega

/-- The `V`-adic step: with `D₀ = Vᵐ E₀` (`m ≥ 1`, `V ∤ E₀`), `T = V^t T₁` (`t ≤ 1`, `V ∤ T₁`),
`V ∤ H₀`, the bracket `n T (H₀′D₀ − H₀D₀′) + k T′ H₀ D₀` is `V^{t+m−1}·Br` with `V ∤ Br`. -/
lemma bracket_val {V T₁ H₀ E₀ : ℚ[X]} (hV : Prime V) {m t n k : ℕ} (hm : 1 ≤ m) (ht : t ≤ 1)
    (hkn : k < n) (hT₁ : ¬ V ∣ T₁) (hH₀ : ¬ V ∣ H₀) (hE₀ : ¬ V ∣ E₀) :
    ∃ Br : ℚ[X], ¬ V ∣ Br ∧
      (n : ℚ[X]) * (V ^ t * T₁) * (derivative H₀ * (V ^ m * E₀) - H₀ * derivative (V ^ m * E₀)) +
        (k : ℚ[X]) * derivative (V ^ t * T₁) * H₀ * (V ^ m * E₀) = V ^ (t + m - 1) * Br := by
  set c : ℚ := (k : ℚ) * t - (n : ℚ) * m with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    have : (k : ℚ) * t < n * m := by
      have h1 : (k : ℚ) * t ≤ k := by
        have : (t : ℚ) ≤ 1 := by exact_mod_cast ht
        nlinarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
      have h2 : (k : ℚ) < n := by exact_mod_cast hkn
      have h3 : (n : ℚ) ≤ n * m := by
        have : (1 : ℚ) ≤ m := by exact_mod_cast hm
        nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
      linarith
    linarith
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  interval_cases t
  · -- `V ∤ T`
    refine ⟨Polynomial.C c * derivative V * T₁ * H₀ * E₀ + V * ((n : ℚ[X]) * T₁ *
        (derivative H₀ * E₀ - H₀ * derivative E₀) + (k : ℚ[X]) * derivative T₁ * H₀ * E₀), ?_, ?_⟩
    · intro hdv
      have h1 : V ∣ Polynomial.C c * derivative V * T₁ * H₀ * E₀ :=
        (dvd_add_left (dvd_mul_right V _)).1 hdv
      rcases hV.dvd_or_dvd h1 with h2 | h2
      · rcases hV.dvd_or_dvd h2 with h3 | h3
        · rcases hV.dvd_or_dvd h3 with h4 | h4
          · rcases hV.dvd_or_dvd h4 with h5 | h5
            · exact hV.not_isUnit (isUnit_of_dvd_unit h5 (isUnit_C.2 (isUnit_iff_ne_zero.2 hc0)))
            · exact not_dvd_derivative hV h5
          · exact hT₁ h4
        · exact hH₀ h3
      · exact hE₀ h2
    · rw [hc]; simp only [pow_zero, one_mul, zero_add, Nat.add_sub_cancel, Nat.cast_zero, mul_zero,
        zero_sub, derivative_mul, derivative_pow, map_neg, map_mul, map_natCast]
      push_cast
      ring
  · -- `V ∣ T`
    refine ⟨Polynomial.C c * derivative V * T₁ * H₀ * E₀ + V * ((n : ℚ[X]) * T₁ *
        (derivative H₀ * E₀ - H₀ * derivative E₀) + (k : ℚ[X]) * derivative T₁ * H₀ * E₀), ?_, ?_⟩
    · intro hdv
      have h1 : V ∣ Polynomial.C c * derivative V * T₁ * H₀ * E₀ :=
        (dvd_add_left (dvd_mul_right V _)).1 hdv
      rcases hV.dvd_or_dvd h1 with h2 | h2
      · rcases hV.dvd_or_dvd h2 with h3 | h3
        · rcases hV.dvd_or_dvd h3 with h4 | h4
          · rcases hV.dvd_or_dvd h4 with h5 | h5
            · exact hV.not_isUnit (isUnit_of_dvd_unit h5 (isUnit_C.2 (isUnit_iff_ne_zero.2 hc0)))
            · exact not_dvd_derivative hV h5
          · exact hT₁ h4
        · exact hH₀ h3
      · exact hE₀ h2
    · rw [hc, show 1 + (m' + 1) - 1 = m' + 1 by omega]
      simp only [pow_one, Nat.cast_one, mul_one, derivative_mul, derivative_pow, map_sub, map_mul,
        map_natCast]
      push_cast
      ring

/-- **The Horowitz kernel is trivial:** a proper `H/Hd` with `D_k(H/Hd) = −R/Rd` (cleared:
`n T Rd (H′Hd − HHd′) + k T′ Rd H Hd = −n T Hd² R`), `Rd` squarefree and containing every prime of
`Hd` and of the squarefree `T`, `0 ≤ k < n`, has `H = 0`. -/
theorem herm_kernel {T Hd Rd H R : ℚ[X]} {n k : ℕ} (hkn : k < n) (hT : Squarefree T)
    (hRd : Squarefree Rd) (hHd : Hd ≠ 0) (hrad : ∀ V, Prime V → V ∣ Hd → V ∣ Rd)
    (hdeg : H.natDegree < Hd.natDegree)
    (heq : (n : ℚ[X]) * T * Rd * (derivative H * Hd - H * derivative Hd) +
      (k : ℚ[X]) * derivative T * Rd * H * Hd = -(n : ℚ[X]) * T * Hd ^ 2 * R) : H = 0 := by
  by_contra hH
  obtain ⟨g, hg⟩ : ∃ g, g = GCDMonoid.gcd H Hd := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := hg ▸ gcd_ne_zero_of_right hHd
  obtain ⟨H₀, hH₀⟩ : g ∣ H := hg ▸ GCDMonoid.gcd_dvd_left H Hd
  obtain ⟨D₀, hD₀⟩ : g ∣ Hd := hg ▸ GCDMonoid.gcd_dvd_right H Hd
  have hcop : IsCoprime H₀ D₀ := by
    have := isCoprime_div_gcd_div_gcd (p := H) hHd
    rw [← hg] at this
    rw [hH₀, hD₀, mul_div_cancel_left₀ _ hg0, mul_div_cancel_left₀ _ hg0] at this
    exact this
  have hH₀0 : H₀ ≠ 0 := fun h0 => hH (by rw [hH₀, h0, mul_zero])
  have hD₀0 : D₀ ≠ 0 := fun h0 => hHd (by rw [hD₀, h0, mul_zero])
  -- `D₀` is not a unit (else `deg Hd ≤ deg H`)
  have hD₀u : ¬ IsUnit D₀ := by
    intro hu
    have h1 : Hd.natDegree = g.natDegree := by
      rw [hD₀, natDegree_mul hg0 hD₀0, natDegree_eq_zero_of_isUnit hu, add_zero]
    have h2 : g.natDegree ≤ H.natDegree := by
      rw [hH₀, natDegree_mul hg0 hH₀0]; omega
    omega
  obtain ⟨V, hVirr, hVD⟩ := WfDvdMonoid.exists_irreducible_factor hD₀u hD₀0
  have hV : Prime V := hVirr.prime
  have hfin := FiniteMultiplicity.of_not_isUnit hV.not_isUnit hD₀0
  obtain ⟨E₀, hDE, hVE⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  set m := multiplicity V D₀ with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_iff_ne_zero.2 ((multiplicity_ne_zero hfin).2 hVD)
  have hVH : ¬ V ∣ H₀ := fun h => hV.not_isUnit (hcop.isUnit_of_dvd' h hVD)
  -- `Rd = V·Rd₁`, `V ∤ Rd₁`
  have hVRd : V ∣ Rd := hrad V hV (hVD.trans ⟨g, by rw [hD₀, mul_comm]⟩)
  obtain ⟨Rd₁, hRd₁⟩ := hVRd
  have hVRd₁ : ¬ V ∣ Rd₁ := fun h => hV.not_isUnit (hRd V (by rw [hRd₁]; exact mul_dvd_mul_left V h))
  -- `T = V^t·T₁`
  obtain ⟨t, T₁, ht, hTT, hVT₁⟩ : ∃ t T₁, t ≤ 1 ∧ T = V ^ t * T₁ ∧ ¬ V ∣ T₁ := by
    by_cases hVT : V ∣ T
    · obtain ⟨T₁, hT₁⟩ := hVT
      exact ⟨1, T₁, le_rfl, by rw [hT₁, pow_one], fun h => hV.not_isUnit
        (hT V (by rw [hT₁]; exact mul_dvd_mul_left V h))⟩
    · exact ⟨0, T, by omega, by rw [pow_zero, one_mul], hVT⟩
  -- the reduced equation
  have hred : (n : ℚ[X]) * T * Rd * (derivative H₀ * D₀ - H₀ * derivative D₀) +
      (k : ℚ[X]) * derivative T * Rd * H₀ * D₀ = -(n : ℚ[X]) * T * D₀ ^ 2 * R := by
    have e : g ^ 2 * ((n : ℚ[X]) * T * Rd * (derivative H₀ * D₀ - H₀ * derivative D₀) +
        (k : ℚ[X]) * derivative T * Rd * H₀ * D₀) = g ^ 2 * (-(n : ℚ[X]) * T * D₀ ^ 2 * R) := by
      rw [hH₀, hD₀, derivative_mul, derivative_mul] at heq
      linear_combination heq
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) e
  obtain ⟨Br, hVBr, hBr⟩ := bracket_val hV hm1 ht hkn hVT₁ hVH hVE
  rw [hTT, hDE] at hred
  have hL : (n : ℚ[X]) * (V ^ t * T₁) * Rd * (derivative H₀ * (V ^ m * E₀) - H₀ * derivative (V ^ m * E₀)) +
      (k : ℚ[X]) * derivative (V ^ t * T₁) * Rd * H₀ * (V ^ m * E₀) = V ^ (t + m) * (Rd₁ * Br) := by
    have : V ^ (t + m) = V * V ^ (t + m - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, hRd₁]
    linear_combination (V * Rd₁) * hBr
  have hR : -(n : ℚ[X]) * (V ^ t * T₁) * (V ^ m * E₀) ^ 2 * R =
      V ^ (t + m) * (V * (V ^ (m - 1) * (-(n : ℚ[X]) * T₁ * E₀ ^ 2 * R))) := by
    have : V ^ (t + m) * (V * V ^ (m - 1)) = V ^ t * V ^ m * V ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm1, ← pow_add, ← pow_add, ← pow_add]
    linear_combination ((n : ℚ[X]) * T₁ * E₀ ^ 2 * R) * this
  rw [hL, hR] at hred
  have := mul_left_cancel₀ (pow_ne_zero (t + m) hV.ne_zero) hred
  rcases hV.dvd_or_dvd (this ▸ dvd_mul_right V _ : V ∣ Rd₁ * Br) with h | h
  · exact hVRd₁ h
  · exact hVBr h

open UniqueFactorizationMonoid in
/-- Every squarefree divisor of `F` divides `F / gcd(F, F′)`. -/
theorem dvd_sq_of_squarefree {F T : ℚ[X]} (hF : F ≠ 0) (hT : Squarefree T) (hTF : T ∣ F) : T ∣ sq F := by
  have hS0 : sq F ≠ 0 := fun h0 => hF (by rw [← sq_mul_gcd hF, h0, zero_mul])
  have hT0 : T ≠ 0 := hT.ne_zero
  have h1 : T ∣ radical T := hT.isRadical.dvd_radical hT0
  have h2 : radical T ∣ radical F := radical_dvd_radical hTF hF
  have h3 : radical F ∣ sq F := by
    rw [radical_dvd_iff_primeFactors_subset hS0]
    intro x hx
    rw [mem_primeFactors] at hx ⊢
    have hxp : Prime x := prime_of_normalized_factor x hx
    have hxS : x ∣ sq F := prime_dvd_sq hF hxp (dvd_of_mem_normalizedFactors hx)
    obtain ⟨y, hy, hxy⟩ := exists_mem_normalizedFactors_of_dvd hS0 hxp.irreducible hxS
    have hxn : normalize x = x := normalize_normalized_factor x hx
    have hyn : normalize y = y := normalize_normalized_factor y hy
    have hxy' : normalize x = normalize y := normalize_eq_normalize hxy.dvd hxy.symm.dvd
    rw [← hxn, hxy', hyn]; exact hy
  exact h1.trans (h2.trans h3)


/-! ### Horowitz's map and the dimension count -/

/-- `Φ(H, R) = H′·Rd − H·Z + (k/n)·H·Y + R·Hd` (with `Hd·Z = Hd′·Rd`, `T·Y = T′·Rd`): the
numerator of `D_k(H/Hd) + R/Rd` over `Hd·Rd`. -/
noncomputable def phiL (n k : ℕ) (Hd Rd Z Y : ℚ[X]) : ℚ[X] × ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (LinearMap.mulRight ℚ Rd ∘ₗ derivative ∘ₗ LinearMap.fst ℚ ℚ[X] ℚ[X]) -
    (LinearMap.mulRight ℚ Z ∘ₗ LinearMap.fst ℚ ℚ[X] ℚ[X]) +
    ((k : ℚ) / n) • (LinearMap.mulRight ℚ Y ∘ₗ LinearMap.fst ℚ ℚ[X] ℚ[X]) +
    (LinearMap.mulRight ℚ Hd ∘ₗ LinearMap.snd ℚ ℚ[X] ℚ[X])

lemma phiL_apply (n k : ℕ) (Hd Rd Z Y H R : ℚ[X]) :
    phiL n k Hd Rd Z Y (H, R) = derivative H * Rd - H * Z + Polynomial.C ((k : ℚ) / n) * (H * Y) +
      R * Hd := by
  simp [phiL, Polynomial.smul_eq_C_mul]

lemma phiL_clear {n k : ℕ} {T Hd Rd Z Y : ℚ[X]} (hn : n ≠ 0) (hZ : Hd * Z = derivative Hd * Rd)
    (hY : T * Y = derivative T * Rd) (H R : ℚ[X]) :
    (n : ℚ[X]) * T * Hd * phiL n k Hd Rd Z Y (H, R) =
      (n : ℚ[X]) * T * Rd * (derivative H * Hd - H * derivative Hd) +
        (k : ℚ[X]) * derivative T * Rd * H * Hd + (n : ℚ[X]) * T * Hd ^ 2 * R := by
  rw [phiL_apply]
  have hnk : (n : ℚ[X]) * Polynomial.C ((k : ℚ) / n) = k := by
    rw [← map_natCast Polynomial.C, ← map_natCast Polynomial.C (n := k), ← Polynomial.C_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  linear_combination (-(n : ℚ[X]) * T * H) * hZ + (Polynomial.C ((k : ℚ) / n) * (n : ℚ[X]) * Hd * H) * hY +
    (Hd * Rd * H * derivative T) * hnk

lemma natDegree_phiL_lt {n k h q : ℕ} {Hd Rd Z Y H R : ℚ[X]} (hHd : Hd.natDegree = h)
    (hRd : Rd.natDegree = q) (hZ : Z.natDegree < q) (hY : Y.natDegree < q)
    (hH : H.natDegree < h) (hR : R.natDegree < q) :
    (phiL n k Hd Rd Z Y (H, R)).natDegree < h + q := by
  rw [phiL_apply]
  have t1 : (derivative H * Rd).natDegree < h + q := by
    have := natDegree_mul_le (p := derivative H) (q := Rd)
    have := natDegree_derivative_le H
    omega
  have t2 : (H * Z).natDegree < h + q := by
    have := natDegree_mul_le (p := H) (q := Z); omega
  have t3 : (Polynomial.C ((k : ℚ) / n) * (H * Y)).natDegree < h + q := by
    have := natDegree_C_mul_le ((k : ℚ) / n) (H * Y)
    have := natDegree_mul_le (p := H) (q := Y); omega
  have t4 : (R * Hd).natDegree < h + q := by
    have := natDegree_mul_le (p := R) (q := Hd); omega
  have := natDegree_add_le (derivative H * Rd - H * Z + Polynomial.C ((k : ℚ) / n) * (H * Y)) (R * Hd)
  have := natDegree_add_le (derivative H * Rd - H * Z) (Polynomial.C ((k : ℚ) / n) * (H * Y))
  have := natDegree_sub_le (derivative H * Rd) (H * Z)
  omega

/-- Coefficient vectors as polynomials of degree `< h`. -/
noncomputable def polyOf (h : ℕ) : (Fin h → ℚ) →ₗ[ℚ] ℚ[X] :=
  (degreeLT ℚ h).subtype ∘ₗ (degreeLTEquiv ℚ h).symm.toLinearMap

lemma polyOf_mem (h : ℕ) (v : Fin h → ℚ) : polyOf h v ∈ degreeLT ℚ h :=
  ((degreeLTEquiv ℚ h).symm v).2

lemma natDegree_polyOf_lt {h : ℕ} (hh : 1 ≤ h) (v : Fin h → ℚ) : (polyOf h v).natDegree < h := by
  have hm := mem_degreeLT.1 (polyOf_mem h v)
  by_cases h0 : polyOf h v = 0
  · rw [h0, natDegree_zero]; omega
  · rw [degree_eq_natDegree h0] at hm; exact_mod_cast hm

lemma polyOf_injective (h : ℕ) : Function.Injective (polyOf h) := by
  intro v w hvw
  have : (degreeLTEquiv ℚ h).symm v = (degreeLTEquiv ℚ h).symm w := Subtype.ext hvw
  exact (degreeLTEquiv ℚ h).symm.injective this

/-- Horowitz's system in coordinates. -/
noncomputable def hermL (n k : ℕ) (Hd Rd Z Y : ℚ[X]) (h q : ℕ) :
    (Fin h → ℚ) × (Fin q → ℚ) →ₗ[ℚ] (Fin (h + q) → ℚ) :=
  LinearMap.pi fun j => (lcoeff ℚ j) ∘ₗ phiL n k Hd Rd Z Y ∘ₗ LinearMap.prodMap (polyOf h) (polyOf q)

theorem hermL_surjective {n k : ℕ} {T Hd Rd Z Y : ℚ[X]} (hn : n ≠ 0) (hkn : k < n)
    (hT : Squarefree T) (hRd : Squarefree Rd) (hHd : Hd ≠ 0) (hrad : ∀ V, Prime V → V ∣ Hd → V ∣ Rd)
    (hZ : Hd * Z = derivative Hd * Rd) (hY : T * Y = derivative T * Rd)
    (hZd : Z.natDegree < Rd.natDegree) (hYd : Y.natDegree < Rd.natDegree) :
    Function.Surjective (hermL n k Hd Rd Z Y Hd.natDegree Rd.natDegree) := by
  set h := Hd.natDegree
  set q := Rd.natDegree
  have hq : 1 ≤ q := by omega
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, w⟩ hvw
  set H := polyOf h v
  set R := polyOf q w
  have hHdeg : H.natDegree < h ∨ h = 0 := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · exact Or.inr h0
    · exact Or.inl (natDegree_polyOf_lt hpos v)
  have hH0 : h = 0 → H = 0 := fun h0 => by
    have hm := mem_degreeLT.1 (polyOf_mem h v)
    have hm' : H.degree < ((0 : ℕ) : WithBot ℕ) := hm.trans_eq (congrArg _ h0)
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff] at hm'
    exact Polynomial.degree_eq_bot.1 hm'
  have hRdeg : R.natDegree < q := natDegree_polyOf_lt hq w
  have hΦ : phiL n k Hd Rd Z Y (H, R) = 0 := by
    have hdeg : (phiL n k Hd Rd Z Y (H, R)).natDegree < h + q := by
      rcases hHdeg with hd | h0
      · exact natDegree_phiL_lt rfl rfl hZd hYd hd hRdeg
      · rw [hH0 h0, phiL_apply]; simp only [derivative_zero, zero_mul, sub_zero, mul_zero, add_zero,
          zero_add, h0]
        have := natDegree_mul_le (p := R) (q := Hd); omega
    ext j
    rw [coeff_zero]
    by_cases hj : j < h + q
    · have := congrFun hvw ⟨j, hj⟩
      simpa [hermL] using this
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hH : H = 0 := by
    rcases hHdeg with hd | h0
    · refine herm_kernel hkn hT hRd hHd hrad hd (R := R) ?_
      have := phiL_clear (k := k) hn hZ hY H R
      rw [hΦ, mul_zero] at this
      linear_combination -this
    · exact hH0 h0
  have hR : R = 0 := by
    rw [hH, phiL_apply] at hΦ
    simp only [derivative_zero, zero_mul, sub_zero, mul_zero, add_zero, zero_add] at hΦ
    exact (mul_eq_zero.1 hΦ).resolve_right hHd
  have hv : v = 0 := polyOf_injective h (by rw [map_zero]; exact hH)
  have hw : w = 0 := polyOf_injective q (by rw [map_zero]; exact hR)
  rw [hv, hw]; rfl

end Risch.AlgC.M1.SqfPart
