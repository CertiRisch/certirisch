import Risch.NLM.DescentC

/-!
# ADR 0028 stage X4b (part 5): the model `C(X)(t)` for X-S7's `notElementary` case

Over `K = C(X)` (`d/dX`, scoped instance): `monomialExtLift` into `L` is differential when
`τ′ = η(τ)` (`monomialExtLift_deriv`); `θ = e^{qX}` and so `τ` are transcendental over `C(X)`
(`theta_transcendental_C`, `tau_transcendental_C`, Lemma C on `C(X)`); `ι : ℚ(x) → C(X)` is
differential (`iota_D`), and (F3) holds over `C(X)` (`hexp_C`, re-review N-2′). Laurent sums in the
model (`lsumM`): unique coefficients, the `Dη` formula (`deriv_lsumM`), every Laurent element is
one (`laurent_lsumM`), and B4's right side as the coefficient equations `E_m` over `K`
(`coeffs_of_B4`).
-/

namespace Risch.NLM.Core

open Polynomial Risch
open scoped Differential

section Lift

variable {K : Type*} [Field K] [Differential K] {E : Type*} [Field E] [Differential E]
  [Algebra K E] [DifferentialAlgebra K E] {η : K[X]}

/-- `K(t) → E`, `t ↦ τ`, is differential when `τ′ = η(τ)`. -/
theorem monomialExtLift_deriv (τ : E) (htr : Transcendental K τ) (hτ : τ′ = aeval τ η)
    (x : MonomialExt K η) :
    monomialExtLift (η := η) τ htr (x′) = (monomialExtLift (η := η) τ htr x)′ := by
  set j := monomialExtLift (η := η) τ htr
  have hpoly : ∀ p : K[X], j ((aeval (MonomialExt.t : MonomialExt K η) p)′) =
      (j (aeval (MonomialExt.t : MonomialExt K η) p))′ := by
    intro p
    rw [Differential.deriv_aeval_eq_implicitDeriv _ η (MonomialExt.deriv_t η) p,
      ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, monomialExtLift_t,
      Differential.deriv_aeval_eq_implicitDeriv _ η hτ p]
  have hx : x = aeval (MonomialExt.t : MonomialExt K η) (RatFunc.num x) /
      aeval (MonomialExt.t : MonomialExt K η) (RatFunc.denom x) := by
    rw [MonomialExt.aeval_t, MonomialExt.aeval_t]
    exact (RatFunc.num_div_denom x).symm
  rw [hx, Derivation.leibniz_div, map_div₀, Derivation.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, hpoly]

end Lift

section OverCX

open scoped Risch

universe u

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Differential C]
  [Fact (∀ c : C, c′ = 0)] [Field L] [Differential L] [Algebra (RatFunc C) L]
  [DifferentialAlgebra (RatFunc C) L]

/-- `θ` with `θ′ = qθ`, `q ≠ 0`, is transcendental over `C(X)` (Lemma C on `C(X)`). -/
lemma theta_transcendental_C {q : ℚ} (hq : q ≠ 0) {θ : L} (hθ0 : θ ≠ 0)
    (hθ : θ′ = (q : L) * θ) : Transcendental (RatFunc C) θ := by
  intro halg
  obtain ⟨d, a, hd, ha, haD⟩ := Build.s3_exp_core θ halg.isIntegral hθ0 (q : RatFunc C) (by
    rw [hθ, map_ratCast])
  have hdq : ((d : ℚ) * q : ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast hd.ne') hq
  apply logDeriv_ne_algebraMap_polynomial (K := C) a
    (r := Polynomial.C (((d : ℚ) * q : ℚ) : C)) (Polynomial.C_ne_zero.mpr (by exact_mod_cast hdq))
  rw [Differential.logDeriv, haD, RatFunc.algebraMap_C, mul_div_cancel_right₀ _ ha]
  rw [map_ratCast]; push_cast; ring

/-- `τ` algebraic over `C(X)` forces `θ = (τ⁻ⁿ − b)/a` algebraic. -/
lemma tau_transcendental_C {θ τ : L} (n : ℕ) (a b : RatFunc C)
    (htr : Transcendental (RatFunc C) θ)
    (hθ : θ = (τ⁻¹ ^ n - algebraMap (RatFunc C) L b) * (algebraMap (RatFunc C) L a)⁻¹) :
    Transcendental (RatFunc C) τ := by
  intro halg
  apply htr
  rw [hθ]
  refine IsAlgebraic.mul (IsAlgebraic.sub (IsAlgebraic.pow (IsAlgebraic.inv halg) n)
    (isAlgebraic_algebraMap b)) ?_
  rw [← map_inv₀]; exact isAlgebraic_algebraMap _

end OverCX

/-! ## B4's hypotheses over `K = C(X)` -/

section B4Hyps

open scoped Risch
open Risch.Hyp Risch.G0

universe u

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Differential C]
  [Fact (∀ c : C, c′ = 0)]

/-- `ι : ℚ(x) → C(X)` is differential. -/
lemma iota_D (g : Lvl 0) : iota (C := C) (Tower.base.D g) = (iota (C := C) g)′ := by
  rw [iota_eq_kappa, iota_eq_kappa, deriv_ratFuncMap, ← toR0_D0]
  rfl

lemma iota_ne_zero {g : Lvl 0} (hg : g ≠ 0) : iota (C := C) g ≠ 0 :=
  (_root_.map_ne_zero _).mpr hg

/-- (F3) over `C(X)` for `−nα = a′/a + q` (Lemma C on `C(X)`, N-2′). -/
lemma hexp_C {a : Lvl 0} (ha : a ≠ 0) {q : ℚ} (hq : q ≠ 0) {n : ℕ} (hn : 0 < n) {α : Lvl 0}
    (hα : -(n : Lvl 0) * α = Tower.base.D a / a + (q : Lvl 0)) :
    HExp (iota (C := C) α) n := by
  intro N hN f hf
  have hαK : -(n : RatFunc C) * iota α = (iota a)′ / iota a + (q : RatFunc C) := by
    have := congrArg (iota (C := C)) hα
    simp only [map_mul, map_neg, map_natCast, map_add, map_div₀, map_ratCast, iota_D] at this
    exact this
  have haK := iota_ne_zero (C := C) ha
  by_contra hf0
  set g := f / (iota a) ^ N
  have hg0 : g ≠ 0 := div_ne_zero hf0 (pow_ne_zero _ haK)
  have hNq : ((N : ℚ) * q : ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') hq
  apply logDeriv_ne_algebraMap_polynomial (K := C) g
    (r := Polynomial.C (((N : ℚ) * q : ℚ) : C)) (Polynomial.C_ne_zero.mpr (by exact_mod_cast hNq))
  rw [RatFunc.algebraMap_C, map_ratCast, Differential.logDeriv, Derivation.leibniz_div,
    Derivation.leibniz_pow, hf]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rw [mul_comm (-(n : RatFunc C)) _] at hαK
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show (-(n : RatFunc C)) * iota α = iota α * -(n : RatFunc C) from mul_comm _ _, hαK]
  simp only [g]
  field_simp
  push_cast
  ring

end B4Hyps

/-! ## Laurent sums in the model `K(t)`, `Dt = αt + βtⁿ⁺¹` -/

section LaurentM

variable {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ)

local notation "Mη" => MonomialExt K (bernoulliEta α β n)
local notation "tt" => (MonomialExt.t : MonomialExt K (bernoulliEta α β n))

/-- `Σ_{m ∈ [A, B]} f(m)·tᵐ` in the model. -/
noncomputable def lsumM (f : ℤ → K) (A B : ℤ) : Mη :=
  ∑ m ∈ Finset.Icc A B, algebraMap K Mη (f m) * tt ^ m

lemma lsumM_add (f g : ℤ → K) (A B : ℤ) :
    lsumM α β n f A B + lsumM α β n g A B = lsumM α β n (fun m => f m + g m) A B := by
  simp only [lsumM, ← Finset.sum_add_distrib, map_add, add_mul]

lemma lsumM_widen {f : ℤ → K} {A B A' B' : ℤ} (hA : A' ≤ A) (hB : B ≤ B')
    (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0) : lsumM α β n f A' B' = lsumM α β n f A B := by
  unfold lsumM
  symm
  refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [hf m hm, map_zero, zero_mul]

lemma lsumM_single {A B k : ℤ} (hk : k ∈ Finset.Icc A B) (c : K) :
    lsumM α β n (fun m => if m = k then c else 0) A B = algebraMap K Mη c * tt ^ k := by
  unfold lsumM
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd hk h)]
  simp

lemma tt_ne_zero : tt ≠ 0 := (MonomialExt.transcendental_t (bernoulliEta α β n)).ne_zero

/-- Coefficients of a vanishing Laurent sum vanish (`t` is transcendental). -/
lemma lsumM_eq_zero {f : ℤ → K} {A B : ℤ} (h : lsumM α β n f A B = 0) :
    ∀ m ∈ Finset.Icc A B, f m = 0 := by
  intro m hm
  set N : ℕ := (-A).toNat
  have hN : -A ≤ N := Int.self_le_toNat _
  set p : K[X] := ∑ k ∈ Finset.Icc A B, Polynomial.monomial (k + N).toNat (f k)
  have hp : lsumM α β n f A B * tt ^ (N : ℤ) = aeval tt p := by
    rw [lsumM, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : 0 ≤ k + N := by have := (Finset.mem_Icc.mp hk).1; omega
    have hj : (((k + N).toNat : ℕ) : ℤ) = k + N := Int.toNat_of_nonneg hk0
    rw [mul_assoc, ← zpow_add₀ (tt_ne_zero α β n), ← hj, zpow_natCast, aeval_monomial]
    rfl
  rw [h, zero_mul] at hp
  have hp0 : p = 0 := by
    have := (MonomialExt.transcendental_t (bernoulliEta α β n))
    rw [transcendental_iff_injective] at this
    exact this (by rw [← hp, map_zero])
  have := congrArg (fun q => Polynomial.coeff q (m + N).toNat) hp0
  simp only [p, finsetSum_coeff, coeff_monomial, coeff_zero] at this
  rw [Finset.sum_eq_single m (fun b hb hbm => by
      rw [if_neg]; intro h'; have := (Finset.mem_Icc.mp hb).1; have := (Finset.mem_Icc.mp hm).1
      exact hbm (by omega)) (fun h' => absurd hm h'), if_pos rfl] at this
  exact this

lemma lsumM_inj {f g : ℤ → K} {A B : ℤ} (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0)
    (hg : ∀ m, m ∉ Finset.Icc A B → g m = 0) (h : lsumM α β n f A B = lsumM α β n g A B) :
    ∀ m, f m = g m := by
  intro m
  by_cases hm : m ∈ Finset.Icc A B
  · have h' : lsumM α β n (fun m => f m - g m) A B = 0 := by
      have := lsumM_add α β n f (fun m => -g m) A B
      simp only [← sub_eq_add_neg] at this
      rw [← this, show lsumM α β n (fun m => -g m) A B = -lsumM α β n g A B by
        simp [lsumM, Finset.sum_neg_distrib], h, add_neg_cancel]
    exact sub_eq_zero.mp (lsumM_eq_zero α β n h' m hm)
  · rw [hf m hm, hg m hm]

variable [Differential K]

/-- The coefficients of `D v` in the model. -/
def dK (f : ℤ → K) (m : ℤ) : K := (f m)′ + (m : K) * α * f m + ((m - n : ℤ) : K) * β * f (m - n)

lemma deriv_tt : tt′ = algebraMap K Mη α * tt + algebraMap K Mη β * tt ^ (n + 1) := by
  rw [MonomialExt.deriv_t, bernoulliEta, map_add, map_mul, map_mul, aeval_C, aeval_C, aeval_X,
    map_pow, aeval_X]

lemma deriv_term (c : K) (m : ℤ) :
    (algebraMap K Mη c * tt ^ m)′ = algebraMap K Mη (c′ + (m : K) * α * c) * tt ^ m +
      algebraMap K Mη ((m : K) * β * c) * tt ^ (m + n) := by
  have ht := tt_ne_zero α β n
  rw [Derivation.leibniz, Derivation.leibniz_zpow, deriv_tt, DifferentialAlgebra.deriv_algebraMap]
  simp only [smul_eq_mul, zsmul_eq_mul, map_add, map_mul, map_intCast]
  have e1 : tt ^ (m - 1) * tt = tt ^ m := by rw [zpow_sub_one₀ ht, inv_mul_cancel_right₀ ht]
  have e2 : tt ^ (m - 1) * tt ^ (n + 1) = tt ^ (m + n) := by
    rw [← zpow_natCast, ← zpow_add₀ ht]; congr 1; push_cast; ring
  linear_combination (algebraMap K Mη c * (m : Mη) * algebraMap K Mη α) * e1 +
    (algebraMap K Mη c * (m : Mη) * algebraMap K Mη β) * e2

lemma deriv_lsumM (f : ℤ → K) (A B : ℤ) (hf : ∀ m, m ∉ Finset.Icc A B → f m = 0) :
    (lsumM α β n f A B)′ = lsumM α β n (dK α β n f) A (B + n) := by
  have hsplit : (lsumM α β n f A B)′ =
      lsumM α β n (fun m => (f m)′ + (m : K) * α * f m) A B +
      ∑ m ∈ Finset.Icc A B, algebraMap K Mη ((m : K) * β * f m) * tt ^ (m + n) := by
    rw [lsumM, map_sum, lsumM, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => deriv_term α β n (f m) m
  have hshift : ∑ m ∈ Finset.Icc A B, algebraMap K Mη ((m : K) * β * f m) * tt ^ (m + n) =
      lsumM α β n (fun m => ((m - n : ℤ) : K) * β * f (m - n)) (A + n) (B + n) := by
    unfold lsumM
    refine Finset.sum_nbij' (· + n) (· - n) (fun m hm => ?_) (fun m hm => ?_) (fun m _ => by ring)
      (fun m _ => by ring) (fun m _ => by simp)
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
  rw [hsplit, hshift]
  rw [← lsumM_widen α β n (A' := A) (B' := B + n) le_rfl (by omega)
      (f := fun m => (f m)′ + (m : K) * α * f m) (fun m hm => by
        rw [hf m hm, Derivation.map_zero, mul_zero, add_zero]),
    ← lsumM_widen α β n (A' := A) (B' := B + n) (by omega) le_rfl
      (f := fun m => ((m - n : ℤ) : K) * β * f (m - n)) (fun m hm => by
        rw [hf (m - n) (fun h => hm (by simp only [Finset.mem_Icc] at h ⊢; omega)), mul_zero]),
    lsumM_add]
  rfl

/-- A Laurent `v` (N4) is a Laurent sum. -/
lemma laurent_lsumM {v : Mη} (hv : IsLaurent v) :
    ∃ (V : ℤ → K) (A B : ℤ), A ≤ 0 ∧ (∀ m, m ∉ Finset.Icc A B → V m = 0) ∧
      v = lsumM α β n V A B := by
  obtain ⟨s, p, hp⟩ := hv
  refine ⟨fun m => if 0 ≤ m + s then p.coeff (m + s).toNat else 0, -(s : ℤ),
    (p.natDegree : ℤ) - s, by omega, fun m hm => ?_, ?_⟩
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    dsimp only
    split_ifs with h0
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  · have ht := tt_ne_zero α β n
    apply mul_right_cancel₀ (pow_ne_zero s ht)
    rw [hp, aeval_eq_sum_range, lsumM, Finset.sum_mul]
    refine Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - s) (fun m : ℤ => (m + s).toNat)
      (fun i hi => ?_) (fun m hm => ?_) (fun i hi => ?_) (fun m hm => ?_) (fun i hi => ?_)
    · simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · simp
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hm; omega
    · have h0 : 0 ≤ (i : ℤ) - s + s := by omega
      rw [if_pos h0, show ((i : ℤ) - s + s).toNat = i by omega, Algebra.smul_def, mul_assoc,
        ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ht, sub_add_cancel]

lemma logDeriv_tt : Differential.logDeriv tt =
    algebraMap K Mη α + algebraMap K Mη β * tt ^ n := by
  have ht := tt_ne_zero α β n
  rw [Differential.logDeriv, deriv_tt]
  field_simp
  ring

/-- **B4's right side as coefficient equations.** -/
lemma coeffs_of_B4 (hn : 0 < n) (Fk : ℤ → K) (A' B' : ℤ)
    (hFk : ∀ m, m ∉ Finset.Icc A' B' → Fk m = 0) (v : Mη) (hv : IsLaurent v) (c w : K)
    (h : lsumM α β n Fk A' B' = v′ + algebraMap K Mη c * Differential.logDeriv tt +
      algebraMap K Mη w) :
    ∃ (V : ℤ → K) (A B : ℤ), (∀ m, m ∉ Finset.Icc A B → V m = 0) ∧
      ∀ m, dK α β n V m + (if m = 0 then w + c * α else 0) + (if m = n then c * β else 0) =
        Fk m := by
  obtain ⟨V, A, B, hA, hV, rfl⟩ := laurent_lsumM α β n hv
  refine ⟨V, A, B, hV, ?_⟩
  set H := max (max B B') 0 + n
  set A0 := min A A'
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hdz : ∀ k, k ∉ Finset.Icc A (B + n) → dK α β n V k = 0 := fun k hk => by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have h1 : V k = 0 := hV k (by simp only [Finset.mem_Icc]; omega)
    have h2 : V (k - n) = 0 := hV _ (by simp only [Finset.mem_Icc]; omega)
    simp [dK, h1, h2]
  have e1 : (lsumM α β n V A B)′ = lsumM α β n (dK α β n V) A0 H := by
    rw [deriv_lsumM α β n V A B hV]
    exact (lsumM_widen α β n (by omega) (by omega) hdz).symm
  have e2 : algebraMap K Mη c * Differential.logDeriv tt + algebraMap K Mη w =
      lsumM α β n (fun m => if m = 0 then w + c * α else 0) A0 H +
      lsumM α β n (fun m => if m = n then c * β else 0) A0 H := by
    rw [lsumM_single α β n (by simp only [Finset.mem_Icc]; omega),
      lsumM_single α β n (by simp only [Finset.mem_Icc]; omega), logDeriv_tt]
    simp only [map_add, map_mul, zpow_zero, zpow_natCast]
    ring
  have e3 : lsumM α β n Fk A' B' = lsumM α β n Fk A0 H :=
    (lsumM_widen α β n (by omega) (by omega) hFk).symm
  rw [e3, add_assoc, e1, e2, lsumM_add, lsumM_add] at h
  have := lsumM_inj α β n (fun m hm => ?_) (fun m hm => ?_) h
  · intro m; rw [this m]; ring
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    have h1 : Fk m = 0 := hFk m (by simp only [Finset.mem_Icc]; omega)
    exact h1
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    have h1 : dK α β n V m = 0 := hdz m (by simp only [Finset.mem_Icc]; omega)
    have h2 : m ≠ 0 := by omega
    have h3 : m ≠ n := by omega
    simp [h1, h2, h3]

end LaurentM

end Risch.NLM.Core
