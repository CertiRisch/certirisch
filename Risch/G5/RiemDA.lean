import Risch.G5.RiemDAAux
import Risch.G5.RiemDefs
import Risch.G5.S1Prep

/-!
# G5c milestone 4 (C4a, C4c; ADR 0038 amendment F): `ℓ(dĀ) = 1` at full rank, over any field

`eq_dA_generic`: on `yⁿ = F` over an algebraically closed `K` (`n ≥ 2`, `n ≠ 0` in `K`, `F`
squarefree, `gcd(n, deg F) = 1`), at a non-branch point `A = (ξ, η)` where the `g × d` matrix of
the first `d` coefficients of `(ξ + t)ⁱ·Y^{−j}` (`(i, j) ∈ holoIdx`, `Y` the branch at `A`) has
trivial kernel: an effective `E` linearly equivalent to `d·A` is `d·A`.

The residue-free argument (amendment F's sketch, with review L-2's step). `E − dA = div(b/q)`:
1. `w = z·tᵈ` (`t = x − ξ`) is a polynomial (`dvd_of_ordK_ge`, C4a′): `tᵈ·bₖ = q·wₖ`;
2. `w` vanishes to order `d` on the sheets `r ≠ 0` (`E ≥ 0` there) and `ord_∞ w ≥ −nd`, so every
   weight `n·deg wₖ + k·deg F ≤ nd` (`weight_le_of_ordK_inf`);
3. the character sum (`charsum_sheets`) gives `Σ_r ζ^{r(n−j)}·S_r·Ω = n·(ξ + t)ⁱ·w_j(ξ + t)` with
   `Ω = (ξ + t)ⁱ·Y^{−j}`, whose `t^{d−1}` coefficient is `0` for `(i, j) ∈ holoIdx`
   (`deg(xⁱ·w_j) ≤ d − 2`); the sheets `r ≠ 0` drop out, so the first `d` coefficients of `S₀` are
   a kernel vector, hence `0`;
4. so `tᵈ ∣ wₖ` (`dvd_of_ordK_nonbranch`), and the weights make `w = c·tᵈ`: `b = c·q`, `E = dA`.
-/

namespace Risch.G5

open Polynomial

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **C4a + C4c, generic: `ℓ(dA) = 1` at full rank.** -/
theorem eq_dA_generic (n : ℕ) (hn : (n : K) ≠ 0) (hn2 : 2 ≤ n) (F : K[X]) (hF0 : F ≠ 0)
    (hsq : Squarefree F) (hgcd : Nat.gcd n F.natDegree = 1) (ξ η : K) (hη : η ≠ 0)
    (hP : η ^ n = F.eval ξ) (d : ℕ) (hd : 1 ≤ d)
    (hrank : ∀ v : Fin d → K, (∀ ij ∈ holoIdx n F.natDegree, ∑ l : Fin d,
      PowerSeries.coeff (l : ℕ) (shiftK ((X : K[X]) ^ ij.1) ξ * (brK n F ξ η)⁻¹ ^ ij.2) * v l = 0) →
      v = 0)
    (E : PtK K →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : LinEqK n F E ((d : ℤ) • Finsupp.single (some (ξ, η)) 1)) :
    E = (d : ℤ) • Finsupp.single (some (ξ, η)) 1 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨b, q, hq, hsupp, heq⟩ := hlin
  set A : PtK K := some (ξ, η) with hAdef
  set D' : PtK K →₀ ℤ := E - (d : ℤ) • Finsupp.single A 1 with hD'
  have hD'A : D' A = E A - d := by simp [hD']
  have hD'ne : ∀ P, P ≠ A → D' P = E P := by
    intro P hPA
    simp [hD', Finsupp.single_apply, Ne.symm hPA]
  have hEnn : ∀ P, 0 ≤ E P := fun P => hE0 P
  set t : K[X] := X - Polynomial.C ξ with htdef
  have ht0 : t ^ d ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero ξ)
  have hrt : (t ^ d).rootMultiplicity ξ = d := rootMultiplicity_X_sub_C_pow ξ d
  have htdeg : (t ^ d).natDegree = d := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  set b' := smulK (t ^ d) b with hb'def
  have hb'P : ∀ P, onCurveK n F P → ordK n F b' P = ordK n F (cstK n (t ^ d)) P + ordK n F b P :=
    fun P hP' => ordK_mul n hn F hF0 _ _ _ (isProdRep_cstK_smul n (by omega) F (t ^ d) b) P hP'
  have hqaff : ∀ ξ' η', ordK n F (cstK n q) (some (ξ', η')) = ((oqZ n q ξ' η' : ℤ) : WithTop ℤ) :=
    fun ξ' η' => ordK_cstK_aff n (by omega) F q hq ξ' η'
  have htA : ordK n F (cstK n (t ^ d)) A = ((d : ℤ) : WithTop ℤ) := by
    rw [hAdef, ordK_cstK_aff n (by omega) F _ ht0]
    simp only [oqZ, hη, ite_false, hrt]
  -- 1. `w` is a polynomial
  have hcl1 : ∀ ξ' η' : K, η' ^ n = F.eval ξ' →
      ordK n F (cstK n q) (some (ξ', η')) ≤ ordK n F b' (some (ξ', η')) := by
    intro ξ' η' hP'
    have hon : onCurveK n F (some (ξ', η')) := hP'
    rw [hb'P _ hon, heq _ hon]
    by_cases hPA : (some (ξ', η') : PtK K) = A
    · rw [hPA, htA, hD'A, hAdef, hqaff]
      rw [← WithTop.coe_add, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by linarith [hEnn A])
    · rw [hD'ne _ hPA]
      exact le_add_of_nonneg_of_le (ordK_aff_nonneg n F _ ξ' η')
        (le_add_of_nonneg_right (by exact_mod_cast hEnn _))
  have hdvd := dvd_of_ordK_ge n hn hn2 F hF0 hsq b' q hq hcl1
  choose w hw using hdvd
  have hb'w : b' = smulK q w := funext hw
  have hwP : ∀ P, onCurveK n F P → ordK n F b' P = ordK n F (cstK n q) P + ordK n F w P := by
    intro P hP'
    rw [hb'w]
    exact ordK_mul n hn F hF0 _ _ _ (isProdRep_cstK_smul n (by omega) F q w) P hP'
  -- 2. the sheets `r ≠ 0`, and `∞`
  have hPr : ∀ r : ℕ, (ζ ^ r * η) ^ n = F.eval ξ := fun r => by
    rw [mul_pow, ← pow_mul, mul_comm r n, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hP]
  have hsh : ∀ r, 0 < r → r < n → ((d : ℤ) : WithTop ℤ) ≤ ordK n F w (some (ξ, ζ ^ r * η)) := by
    intro r hr0 hrn
    have hne : (some (ξ, ζ ^ r * η) : PtK K) ≠ A := by
      intro h
      have h2 : ζ ^ r * η = η := (Prod.mk.inj (Option.some.inj h)).2
      exact hζ.pow_ne_one_of_pos_of_lt (by omega) hrn (mul_right_cancel₀ hη (by rw [h2, one_mul]))
    have hon : onCurveK n F (some (ξ, ζ ^ r * η)) := hPr r
    have hηr : ζ ^ r * η ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) hη
    have h1 := hwP _ hon
    rw [hb'P _ hon, heq _ hon, hD'ne _ hne, hqaff, ordK_cstK_aff n (by omega) F _ ht0] at h1
    simp only [oqZ, hηr, ite_false, hrt] at h1
    generalize ordK n F w (some (ξ, ζ ^ r * η)) = o at h1 ⊢
    induction o using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add] at h1
      have := WithTop.coe_injective h1
      exact WithTop.coe_le_coe.2 (by linarith [hEnn (some (ξ, ζ ^ r * η))])
  have hinf : ((-((n * d : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ordK n F w none := by
    have hon : onCurveK n F (none : PtK K) := trivial
    have h1 := hwP none hon
    rw [hb'P none hon, heq none hon, hD'ne none (by simp [hAdef]), ordK_cstK_inf n F _ ht0,
      ordK_cstK_inf n F q hq, htdeg] at h1
    generalize ordK n F w none = o at h1 ⊢
    induction o using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add] at h1
      have := WithTop.coe_injective h1
      exact WithTop.coe_le_coe.2 (by push_cast at this ⊢; linarith [hEnn none])
  have hwt := weight_le_of_ordK_inf n hn F hF0 hgcd w (n * d) hinf
  -- 3. the character sum at each holomorphic differential
  set Y := brK n F ξ η with hYdef
  obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη hP
  have hYinv : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hY0]; exact hη)
  have hS : ∀ r, ordK n F w (some (ξ, ζ ^ r * η)) =
      ofENat (sheetK w ξ (PowerSeries.C (ζ ^ r) * Y)).order := by
    intro r
    have hηr : ζ ^ r * η ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) hη
    simp only [ordK, ne_eq, hηr, not_false_eq_true, ite_true]
    rw [brK_sheet n hn F ξ η hη hP ζ hζ r]
    rfl
  have hsmall : ∀ r, 0 < r → r < n → ∀ s < d,
      PowerSeries.coeff s (sheetK w ξ (PowerSeries.C (ζ ^ r) * Y)) = 0 := by
    intro r hr0 hrn s hs
    have h := hsh r hr0 hrn
    rw [hS r] at h
    exact PowerSeries.coeff_of_lt_order s (lt_of_lt_of_le (by exact_mod_cast hs) (le_of_ofENat_ge d _ h))
  have hrow : ∀ ij ∈ holoIdx n F.natDegree, PowerSeries.coeff (d - 1)
      ((shiftK ((X : K[X]) ^ ij.1) ξ * Y⁻¹ ^ ij.2) * sheetK w ξ Y) = 0 := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hj1, hjn, hij'⟩ := mem_holoIdx hij
    set Ω := shiftK ((X : K[X]) ^ i) ξ * Y⁻¹ ^ j with hΩ
    have hcs := congrArg (fun S => PowerSeries.coeff (d - 1) (S * Ω))
      (charsum_sheets hζ w ξ Y ⟨j, hjn⟩)
    simp only at hcs
    -- the right side: `n·(xⁱ·w_j)(ξ + t)`, of degree `≤ d − 2`
    have hR : PowerSeries.C (n : K) * (shiftK (w ⟨j, hjn⟩) ξ * Y ^ j) * Ω =
        PowerSeries.C (n : K) * shiftK ((X : K[X]) ^ i * w ⟨j, hjn⟩) ξ := by
      have hmulS : shiftK ((X : K[X]) ^ i * w ⟨j, hjn⟩) ξ =
          shiftK ((X : K[X]) ^ i) ξ * shiftK (w ⟨j, hjn⟩) ξ := by
        rw [← shiftRH_apply, map_mul]; rfl
      rw [hΩ, hmulS]
      calc PowerSeries.C (n : K) * (shiftK (w ⟨j, hjn⟩) ξ * Y ^ j) *
            (shiftK ((X : K[X]) ^ i) ξ * Y⁻¹ ^ j)
          = PowerSeries.C (n : K) * (shiftK ((X : K[X]) ^ i) ξ * shiftK (w ⟨j, hjn⟩) ξ) *
            (Y * Y⁻¹) ^ j := by rw [mul_pow]; ring
        _ = _ := by rw [hYinv, one_pow, mul_one]
    have hR0 : PowerSeries.coeff (d - 1) (shiftK ((X : K[X]) ^ i * w ⟨j, hjn⟩) ξ) = 0 := by
      by_cases hw0 : w ⟨j, hjn⟩ = 0
      · rw [hw0, mul_zero, shiftK, Polynomial.zero_comp, Polynomial.coe_zero, map_zero]
      have hwj := hwt ⟨j, hjn⟩ hw0
      simp only at hwj
      have hdeg : ((X : K[X]) ^ i * w ⟨j, hjn⟩).natDegree < d - 1 := by
        rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hw0, natDegree_X_pow]
        have h1 : n * (i + (w ⟨j, hjn⟩).natDegree + 1) < n * d := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        have := Nat.lt_of_mul_lt_mul_left h1
        omega
      rw [shiftK, Polynomial.coeff_coe]
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hdeg
    rw [hR, PowerSeries.coeff_C_mul, hR0, mul_zero, Finset.sum_mul, map_sum,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at hcs
    have hrest : ∑ r ∈ Finset.Ico (0 + 1) n, PowerSeries.coeff (d - 1)
        (PowerSeries.C (ζ ^ (r * (n - j))) *
          sheetK w ξ (PowerSeries.C (ζ ^ r) * Y) * Ω) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr' := Finset.mem_Ico.1 hr
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have := coeff_mul_mem (⊥ : Ideal K) _ Ω d (fun s hs => by
        rw [Ideal.mem_bot]; exact hsmall r (by omega) hr'.2 s hs) (d - 1) (by omega)
      rw [Ideal.mem_bot] at this
      rw [this, mul_zero]
    rw [hrest, add_zero] at hcs
    simp only [zero_mul, pow_zero, map_one, one_mul] at hcs
    rw [mul_comm]; exact hcs
  -- the kernel vector
  set v : Fin d → K := fun l => PowerSeries.coeff (d - 1 - (l : ℕ)) (sheetK w ξ Y) with hvdef
  have hv : v = 0 := hrank v (fun ij hij => by
    have h := hrow ij hij
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a c => PowerSeries.coeff a (shiftK ((X : K[X]) ^ ij.1) ξ * Y⁻¹ ^ ij.2) *
        PowerSeries.coeff c (sheetK w ξ Y)),
      show (d - 1).succ = d by omega, ← Fin.sum_univ_eq_sum_range] at h
    exact h)
  have hS0 : ((d : ℤ) : WithTop ℤ) ≤ ordK n F w (some (ξ, ζ ^ 0 * η)) := by
    rw [hS 0, pow_zero, map_one, one_mul]
    apply ofENat_ge
    apply PowerSeries.nat_le_order
    intro s hs
    have := congrFun hv ⟨d - 1 - s, by omega⟩
    simp only [hvdef, Pi.zero_apply] at this
    rwa [show d - 1 - (d - 1 - s) = s by omega] at this
  have hall : ∀ r < n, ((d : ℤ) : WithTop ℤ) ≤ ordK n F w (some (ξ, ζ ^ r * η)) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact hS0
    · exact hsh r hr0 hr
  -- 4. `w = c·tᵈ`, `b = c·q`
  have htw := dvd_of_ordK_nonbranch n hn F ξ η hη hP ζ hζ w d hall
  choose z hz using htw
  have hm1 : 1 ≤ F.natDegree := by
    rcases Nat.eq_zero_or_pos F.natDegree with h0 | h0
    · rw [h0, Nat.gcd_zero_right] at hgcd; omega
    · exact h0
  have hzk : ∀ k : Fin n, (k : ℕ) ≠ 0 → z k = 0 := by
    intro k hk
    by_contra hzk0
    have hwk : w k ≠ 0 := by rw [hz k]; exact mul_ne_zero ht0 hzk0
    have h := hwt k hwk
    rw [hz k, natDegree_mul ht0 hzk0, htdeg, Nat.mul_add] at h
    have : 1 ≤ (k : ℕ) * F.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk (by omega))
    omega
  have hz0 : (z ⟨0, by omega⟩).natDegree = 0 := by
    by_cases hz00 : z ⟨0, by omega⟩ = 0
    · rw [hz00, natDegree_zero]
    have hwk : w ⟨0, by omega⟩ ≠ 0 := by rw [hz _]; exact mul_ne_zero ht0 hz00
    have h := hwt _ hwk
    rw [hz _, natDegree_mul ht0 hz00, htdeg, Nat.mul_add] at h
    simp only [zero_mul, add_zero] at h
    have : n * (z ⟨0, by omega⟩).natDegree = 0 := by omega
    exact (Nat.mul_eq_zero.1 this).resolve_left hn0
  have hbk : ∀ k, b k = q * z k := by
    intro k
    have h := hw k
    simp only [hb'def, smulK, hz k] at h
    exact mul_left_cancel₀ ht0 (by rw [h]; ring)
  set c := (z ⟨0, by omega⟩).coeff 0
  have hz0C : z ⟨0, by omega⟩ = Polynomial.C c := eq_C_of_natDegree_eq_zero hz0
  have hb_eq : b = cstK n (Polynomial.C c * q) := by
    funext k
    rw [hbk k]
    by_cases hk : (k : ℕ) = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [this, hz0C]; simp [cstK, mul_comm]
    · rw [hzk k hk, mul_zero]; simp [cstK, hk]
  -- `c ≠ 0`: `b ≠ 0` (finite order at `∞`)
  have hc : c ≠ 0 := by
    intro hc0
    have h := heq none trivial
    rw [hb_eq, hc0, map_zero, zero_mul, ordK_cstK_inf n F q hq] at h
    have : ordK n F (cstK n (0 : K[X])) none = ⊤ := by
      simp only [ordK, cstK_eq_polyB, nrmK_polyB, zero_pow hn0, ite_true]
    rw [this] at h
    exact WithTop.coe_ne_top (by rw [← WithTop.coe_add] at h; exact h.symm)
  -- `D' = 0`
  have hD'0 : D' = 0 := by
    ext P
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hon : onCurveK n F P
    · have h := heq P hon
      rw [hb_eq] at h
      have hcq0 : Polynomial.C c * q ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.2 hc) hq
      rcases P with _ | ⟨ξ', η'⟩
      · rw [ordK_cstK_inf n F _ hcq0, ordK_cstK_inf n F q hq, natDegree_C_mul hc,
          ← WithTop.coe_add] at h
        have := WithTop.coe_injective h
        linarith
      · rw [ordK_cstK_aff n (by omega) F _ hcq0, hqaff, ← WithTop.coe_add] at h
        have := WithTop.coe_injective h
        have hrm : (Polynomial.C c * q).rootMultiplicity ξ' = q.rootMultiplicity ξ' := by
          rw [rootMultiplicity_mul hcq0, rootMultiplicity_C, zero_add]
        simp only [oqZ, hrm] at this
        linarith
    · by_contra hne
      exact hon (hsupp P hne)
  exact sub_eq_zero.1 hD'0

end AlgClosed

end Risch.G5
