import Risch.NLM.Sound

/-!
# ADR 0028 stage X4b (part 3): the descent from `C(x)` to `ℚ(x)` (X-S7, review L-2)

For the class-0 RDEs of the chain (and, through them, the whole Laurent solution), a solution
over `C(x)` must give one over `ℚ(x)` (the ADR's per-exit argument). Two pieces:
* **`Λ`**: a ℚ-linear `λ : C → ℚ` with `λ(1) = 1` (`exists_lam`), applied coefficientwise
  (`lamP`), extends to `Λ(P/Dᴺ) = λ(P)/Dᴺ` on the fractions whose denominators are powers of a
  fixed `D ∈ ℚ[x]` (`InR`, `LamR`, well defined: `lamR_eq`); `Λ` is additive, `ℚ(x)`-linear for
  such coefficients, fixes `ℚ(x)`, and commutes with `d/dx` (`InR_add`, `InR_kmul`, `InR_kappa`,
  `InR_Ckappa`, `InR_deriv`).
* **The pole lemma** (`pole_InR`): a solution of `y′ + f·y = g` with `f`, `g` of that kind is
  of that kind (a pole outside `D`'s roots would leave `(X − r)ᵏ ∣ P·Q′·Dᵃ`, of multiplicity
  `k − 1`).
-/

namespace Risch.NLM.Core

open Polynomial

universe u

section Lambda

variable {C : Type u} [Field C] [CharZero C]

/-- A ℚ-linear functional `C → ℚ` with `λ(1) = 1` (extended from `ℚ·1`). -/
lemma exists_lam : ∃ lam : C →ₗ[ℚ] ℚ, lam 1 = 1 := by
  let f := LinearPMap.mkSpanSingleton (K := ℚ) (L := ℚ) (σ := RingHom.id ℚ) (1 : C) (1 : ℚ)
    one_ne_zero
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (K := ℚ) (V := C) (V' := ℚ) f.toFun
  refine ⟨g, ?_⟩
  have := congrArg (fun f => f ⟨1, Submodule.mem_span_singleton_self 1⟩) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
  rw [this]
  exact LinearPMap.mkSpanSingleton_apply ℚ ℚ (σ := RingHom.id ℚ) (one_ne_zero : (1 : C) ≠ 0) (1 : ℚ)

variable (lam : C →ₗ[ℚ] ℚ)

/-- `λ` coefficientwise: `C[X] → ℚ[X]`. -/
noncomputable def lamP (P : C[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), monomial k (lam (P.coeff k))

@[simp] lemma lamP_coeff (P : C[X]) (k : ℕ) : (lamP lam P).coeff k = lam (P.coeff k) := by
  rw [lamP, finsetSum_coeff]
  by_cases hk : k < P.natDegree + 1
  · rw [Finset.sum_eq_single k (fun b _ hb => by rw [coeff_monomial, if_neg hb])
      (fun h => absurd (Finset.mem_range.mpr hk) h), coeff_monomial, if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => by
      rw [coeff_monomial, if_neg (by have := Finset.mem_range.mp hb; omega)]),
      coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

lemma lamP_add (P Q : C[X]) : lamP lam (P + Q) = lamP lam P + lamP lam Q := by
  ext k; simp

lemma lamP_neg (P : C[X]) : lamP lam (-P) = -lamP lam P := by
  ext k; simp

lemma lam_algebraMap (q : ℚ) (c : C) : lam (algebraMap ℚ C q * c) = q * lam c := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma lamP_map_mul (q : ℚ[X]) (P : C[X]) :
    lamP lam (q.map (algebraMap ℚ C) * P) = q * lamP lam P := by
  ext k
  rw [lamP_coeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, lam_algebraMap, lamP_coeff]

lemma lamP_C (c : C) : lamP lam (Polynomial.C c) = Polynomial.C (lam c) := by
  ext k; rw [lamP_coeff, coeff_C, coeff_C]; split_ifs <;> simp

lemma lamP_map (hlam : lam 1 = 1) (q : ℚ[X]) : lamP lam (q.map (algebraMap ℚ C)) = q := by
  have := lamP_map_mul lam q 1
  rw [mul_one] at this
  rw [this, ← Polynomial.C_1, lamP_C, hlam, Polynomial.C_1, mul_one]

lemma lamP_C_mul_map (c : C) (q : ℚ[X]) :
    lamP lam (Polynomial.C c * q.map (algebraMap ℚ C)) = Polynomial.C (lam c) * q := by
  rw [mul_comm, lamP_map_mul, mul_comm, lamP_C]

lemma lamP_derivative (P : C[X]) : lamP lam (derivative P) = derivative (lamP lam P) := by
  ext k
  rw [lamP_coeff, coeff_derivative, coeff_derivative, lamP_coeff]
  have : P.coeff (k + 1) * ((k : C) + 1) = algebraMap ℚ C ((k : ℚ) + 1) * P.coeff (k + 1) := by
    push_cast; ring
  rw [this, lam_algebraMap]; ring

end Lambda

/-! ## Fractions with denominator a power of `D ∈ ℚ[X]`, and `Λ` on them -/

section RD

variable {C : Type u} [Field C] [CharZero C] (lam : C →ₗ[ℚ] ℚ) (D : ℚ[X])

local notation "ι" => algebraMap ℚ C
local notation "ιC" => algebraMap C[X] (RatFunc C)
local notation "ιQ" => algebraMap ℚ[X] (RatFunc ℚ)
local notation "κ" => ratFuncMap (algebraMap ℚ C)

/-- `y = P / Dᴺ` with `P ∈ C[X]`. -/
def InR (y : RatFunc C) : Prop := ∃ (P : C[X]) (N : ℕ), y = ιC P / ιC ((D.map ι) ^ N)

/-- `q = Q / Dᴺ` with `Q ∈ ℚ[X]`. -/
def InRq (q : RatFunc ℚ) : Prop := ∃ (Q : ℚ[X]) (N : ℕ), q = ιQ Q / ιQ (D ^ N)

open Classical in
/-- `Λ(P / Dᴺ) = λ(P) / Dᴺ` (`λ` coefficientwise). -/
noncomputable def LamR (y : RatFunc C) : RatFunc ℚ :=
  if h : InR D y then ιQ (lamP lam h.choose) / ιQ (D ^ h.choose_spec.choose) else 0

variable {D}

lemma ιC_ne {p : C[X]} (hp : p ≠ 0) : ιC p ≠ 0 := RatFunc.algebraMap_ne_zero hp
lemma ιQ_ne {p : ℚ[X]} (hp : p ≠ 0) : ιQ p ≠ 0 := RatFunc.algebraMap_ne_zero hp

lemma Dc_ne (hD : D ≠ 0) (N : ℕ) : (D.map ι) ^ N ≠ 0 :=
  pow_ne_zero _ ((Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hD)

lemma lamR_eq (hD : D ≠ 0) {y : RatFunc C} {P : C[X]} {N : ℕ}
    (hy : y = ιC P / ιC ((D.map ι) ^ N)) : LamR lam D y = ιQ (lamP lam P) / ιQ (D ^ N) := by
  have h : InR D y := ⟨P, N, hy⟩
  rw [LamR, dif_pos h]
  set P' := h.choose
  set N' := h.choose_spec.choose
  have hy' : y = ιC P' / ιC ((D.map ι) ^ N') := h.choose_spec.choose_spec
  have key : P' * (D.map ι) ^ N = P * (D.map ι) ^ N' := by
    apply RatFunc.algebraMap_injective C
    rw [hy] at hy'
    rw [div_eq_div_iff (ιC_ne (Dc_ne hD N)) (ιC_ne (Dc_ne hD N'))] at hy'
    simp only [map_mul]; exact hy'.symm
  have key' := congrArg (lamP lam) key
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, mul_comm P', mul_comm P, lamP_map_mul,
    lamP_map_mul] at key'
  rw [div_eq_div_iff (ιQ_ne (pow_ne_zero _ hD)) (ιQ_ne (pow_ne_zero _ hD)), ← map_mul, ← map_mul,
    mul_comm (lamP lam P'), mul_comm (lamP lam P), key']

lemma InR_add {y z : RatFunc C} (hD : D ≠ 0) (hy : InR D y) (hz : InR D z) :
    InR D (y + z) ∧ LamR lam D (y + z) = LamR lam D y + LamR lam D z := by
  obtain ⟨P, N, rfl⟩ := hy
  obtain ⟨P', N', rfl⟩ := hz
  have e : ιC P / ιC ((D.map ι) ^ N) + ιC P' / ιC ((D.map ι) ^ N') =
      ιC (P * (D.map ι) ^ N' + P' * (D.map ι) ^ N) / ιC ((D.map ι) ^ (N + N')) := by
    rw [div_add_div _ _ (ιC_ne (Dc_ne hD N)) (ιC_ne (Dc_ne hD N')), pow_add]
    simp only [map_add, map_mul]; ring
  refine ⟨⟨_, _, e⟩, ?_⟩
  rw [lamR_eq lam hD e, lamR_eq lam hD rfl, lamR_eq lam hD rfl, lamP_add,
    ← Polynomial.map_pow, ← Polynomial.map_pow, mul_comm P, mul_comm P', lamP_map_mul,
    lamP_map_mul, div_add_div _ _ (ιQ_ne (pow_ne_zero _ hD)) (ιQ_ne (pow_ne_zero _ hD)), pow_add]
  simp only [map_add, map_mul]; ring

lemma kappa_frac (Q : ℚ[X]) (N : ℕ) :
    κ (ιQ Q / ιQ (D ^ N)) = ιC (Q.map ι) / ιC ((D.map ι) ^ N) := by
  rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap, Polynomial.map_pow]

lemma InR_kmul {q : RatFunc ℚ} {y : RatFunc C} (hD : D ≠ 0) (hq : InRq D q) (hy : InR D y) :
    InR D (κ q * y) ∧ LamR lam D (κ q * y) = q * LamR lam D y := by
  obtain ⟨Q, k, rfl⟩ := hq
  obtain ⟨P, N, rfl⟩ := hy
  have e : κ (ιQ Q / ιQ (D ^ k)) * (ιC P / ιC ((D.map ι) ^ N)) =
      ιC (Q.map ι * P) / ιC ((D.map ι) ^ (k + N)) := by
    rw [kappa_frac, div_mul_div_comm, pow_add, map_mul, map_mul]
  refine ⟨⟨_, _, e⟩, ?_⟩
  rw [lamR_eq lam hD e, lamR_eq lam hD rfl, lamP_map_mul, pow_add, map_mul, map_mul,
    div_mul_div_comm]

lemma InR_kappa (hlam : lam 1 = 1) {q : RatFunc ℚ} (hD : D ≠ 0) (hq : InRq D q) :
    InR D (κ q) ∧ LamR lam D (κ q) = q := by
  obtain ⟨Q, k, rfl⟩ := hq
  refine ⟨⟨_, _, kappa_frac Q k⟩, ?_⟩
  rw [lamR_eq lam hD (kappa_frac Q k), lamP_map lam hlam]

lemma InR_Ckappa {q : RatFunc ℚ} (c : C) (hD : D ≠ 0) (hq : InRq D q) :
    InR D (RatFunc.C c * κ q) ∧ LamR lam D (RatFunc.C c * κ q) = RatFunc.C (lam c) * q := by
  obtain ⟨Q, k, rfl⟩ := hq
  have e : RatFunc.C c * κ (ιQ Q / ιQ (D ^ k)) =
      ιC (Polynomial.C c * Q.map ι) / ιC ((D.map ι) ^ k) := by
    rw [kappa_frac, ← RatFunc.algebraMap_C, map_mul, mul_div_assoc]
  refine ⟨⟨_, _, e⟩, ?_⟩
  rw [lamR_eq lam hD e, lamP_C_mul_map, map_mul, RatFunc.algebraMap_C, mul_div_assoc]

lemma ratDeriv_frac {K : Type*} [Field K] (P Q : K[X]) :
    ratDeriv (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      (algebraMap K[X] (RatFunc K) (derivative P) * algebraMap K[X] (RatFunc K) Q -
        algebraMap K[X] (RatFunc K) P * algebraMap K[X] (RatFunc K) (derivative Q)) /
        algebraMap K[X] (RatFunc K) Q ^ 2 := by
  show ratDerivation (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = _
  rw [Derivation.leibniz_div]
  show (algebraMap K[X] (RatFunc K) Q)⁻¹ ^ 2 •
    (algebraMap K[X] (RatFunc K) Q • ratDeriv (algebraMap K[X] (RatFunc K) P) -
    algebraMap K[X] (RatFunc K) P • ratDeriv (algebraMap K[X] (RatFunc K) Q)) = _
  rw [ratDeriv_algebraMap, ratDeriv_algebraMap, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

lemma InR_deriv {y : RatFunc C} (hD : D ≠ 0) (hy : InR D y) :
    InR D (ratDeriv y) ∧ LamR lam D (ratDeriv y) = ratDeriv (LamR lam D y) := by
  obtain ⟨P, N, rfl⟩ := hy
  set Dc := D.map ι
  have hDc : Dc ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hD
  have e : ratDeriv (ιC P / ιC (Dc ^ N)) =
      ιC (derivative P * Dc - (N : C[X]) * P * derivative Dc) / ιC (Dc ^ (N + 1)) := by
    rw [ratDeriv_frac]
    rcases N with _ | N
    · simp; rw [mul_div_assoc, div_self (ιC_ne hDc), mul_one]
    · rw [derivative_pow]
      field_simp [ιC_ne hDc]
      simp only [map_sub, map_mul, map_pow, map_natCast]
      push_cast
      ring
  refine ⟨⟨_, _, e⟩, ?_⟩
  rw [lamR_eq lam hD e, lamR_eq lam hD rfl, ratDeriv_frac]
  have hl : lamP lam (derivative P * Dc - (N : C[X]) * P * derivative Dc) =
      derivative (lamP lam P) * D - (N : ℚ[X]) * lamP lam P * derivative D := by
    rw [sub_eq_add_neg, lamP_add, lamP_neg, show Dc = D.map ι from rfl, mul_comm (derivative P),
      lamP_map_mul, lamP_derivative, derivative_map,
      show (N : C[X]) * P * (derivative D).map ι = ((N : ℚ[X]) * derivative D).map ι * P by
        simp only [Polynomial.map_mul, Polynomial.map_natCast]; ring,
      lamP_map_mul]
    ring
  rw [hl]
  rcases N with _ | N
  · simp; rw [mul_div_assoc, div_self (ιQ_ne hD), mul_one]
  · rw [derivative_pow]
    field_simp [ιQ_ne hD]
    simp only [map_sub, map_mul, map_pow, map_natCast]
    push_cast
    ring

/-- **The pole lemma** (ADR 0028 X-S7's descent): over an algebraically closed `C`, a solution
`y ∈ C(x)` of `y′ + f·y = g`, with `f`, `g` having denominators powers of `D ∈ ℚ[x]`, has its
poles among `D`'s roots, so its denominator is a power of `D` too. -/
lemma pole_InR [IsAlgClosed C] (hD : D ≠ 0) {y f g : RatFunc C} (hf : InR D f) (hg : InR D g)
    (h : ratDeriv y + f * y = g) : InR D y := by
  classical
  obtain ⟨F1, a, rfl⟩ := hf
  obtain ⟨G1, b, rfl⟩ := hg
  set Dc := D.map ι with hDcdef
  have hDc : Dc ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hD
  set P := y.num
  set Q := y.denom
  have hQ : Q ≠ 0 := y.denom_ne_zero
  have hy : y = ιC P / ιC Q := (RatFunc.num_div_denom y).symm
  -- every root of `Q` is a root of `Dc`
  have hroots : ∀ r, Q.IsRoot r → Dc.IsRoot r := by
    intro r hr
    by_contra hDr
    have hy0 : y ≠ 0 := by
      intro h0
      have : Q = 1 := by rw [show Q = y.denom from rfl, h0, RatFunc.denom_zero]
      rw [this] at hr; simp at hr
    have hP : P ≠ 0 := fun h0 => hy0 (RatFunc.num_eq_zero_iff.mp h0)
    have hPr : ¬ P.IsRoot r := not_root_of_coprime (RatFunc.isCoprime_num_denom y).symm hr
    have key : (derivative P * Q - P * derivative Q) * Dc ^ a * Dc ^ b + F1 * P * Q * Dc ^ b =
        G1 * Q ^ 2 * Dc ^ a := by
      apply RatFunc.algebraMap_injective C
      rw [hy, ratDeriv_frac] at h
      have hQι := ιC_ne hQ
      have ha := ιC_ne (C := C) (pow_ne_zero a hDc)
      have hb := ιC_ne (C := C) (pow_ne_zero b hDc)
      simp only [map_pow] at ha hb h ⊢
      field_simp at h
      simp only [map_add, map_sub, map_mul, map_pow]
      linear_combination h
    set k := rootMultiplicity r Q
    have hk : 1 ≤ k := (rootMultiplicity_pos hQ).mpr hr
    have hdvdQ : (X - Polynomial.C r) ^ k ∣ Q := (le_rootMultiplicity_iff hQ).mp le_rfl
    have hdvd : (X - Polynomial.C r) ^ k ∣ P * derivative Q * Dc ^ (a + b) := by
      have e : P * derivative Q * Dc ^ (a + b) =
          derivative P * Q * Dc ^ a * Dc ^ b + F1 * P * Q * Dc ^ b - G1 * Q ^ 2 * Dc ^ a := by
        rw [← key, pow_add]; ring
      rw [e]
      refine dvd_sub (dvd_add ?_ ?_) ?_
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hdvdQ _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hdvdQ _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow hdvdQ two_ne_zero) _) _
    have hQ' : derivative Q ≠ 0 := by
      intro h0
      have h1 := natDegree_eq_zero_of_derivative_eq_zero h0
      have h2 := eq_C_of_natDegree_eq_zero h1
      rw [h2] at hr hQ
      simp only [IsRoot, eval_C] at hr
      rw [hr, Polynomial.C_0] at hQ
      exact hQ rfl
    have hne : P * derivative Q * Dc ^ (a + b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hP hQ') (pow_ne_zero _ hDc)
    have hle := (le_rootMultiplicity_iff hne).mpr hdvd
    rw [rootMultiplicity_mul hne, rootMultiplicity_mul (mul_ne_zero hP hQ'),
      rootMultiplicity_eq_zero hPr, derivative_rootMultiplicity_of_root hr,
      rootMult_pow r hDc, rootMultiplicity_eq_zero hDr] at hle
    omega
  -- so `Q ∣ Dcᴺ`
  set N := Q.natDegree
  have hdvd : Q ∣ Dc ^ N := by
    refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits Q) hQ ?_
    rw [Multiset.le_iff_count]
    intro r
    rw [count_roots, count_roots]
    by_cases hr : Q.IsRoot r
    · rw [rootMult_pow r hDc]
      have h1 : rootMultiplicity r Q ≤ N := by
        rw [← count_roots]
        exact (Multiset.count_le_card _ _).trans (card_roots' Q)
      have h2 : 1 ≤ rootMultiplicity r Dc := (rootMultiplicity_pos hDc).mpr (hroots r hr)
      nlinarith
    · rw [rootMultiplicity_eq_zero hr]; exact Nat.zero_le _
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨P * R, N, ?_⟩
  rw [hy, hR, map_mul, map_mul, mul_div_mul_right _ _ (ιC_ne (by
    rintro rfl; rw [mul_zero] at hR; exact pow_ne_zero _ hDc hR))]

end RD

end Risch.NLM.Core
