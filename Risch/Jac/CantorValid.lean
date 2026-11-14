import Risch.Jac.Cantor
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Cantor's algorithm keeps pairs valid (ADR 0023 V1, `cadd_valid`; stage J5a)

The algebra is done in Mathlib's `Polynomial` (`compose_core`, `reduceStep_core`), then transported
through CompPoly's bridge lemmas (`div_toPoly_eq_div`, `mod_toPoly_eq_smul_mod`, `xgcd_bezout`,
`xgcd_toPoly_eq_gcd`, `leadingCoeff_toPoly`, `natDegree_toPoly`).
-/

open Polynomial

namespace Risch.Jac

namespace CantorCore

variable {F : Type*} [Field F]

/-- **Cantor's composition, the algebra.** With `d = s₁u₁ + s₂u₂ + s₃(v₁ + v₂)` dividing `u₁` and
`u₂`, and `uᵢ ∣ P − vᵢ²`: `d` divides `N = s₁u₁v₂ + s₂u₂v₁ + s₃(v₁v₂ + P)`, and with `w = N/d`,
`u₁u₂/d²` divides `P − w²`. -/
theorem compose_core {P u₁ u₂ v₁ v₂ s₁ s₂ s₃ d : F[X]}
    (hd : d = s₁ * u₁ + s₂ * u₂ + s₃ * (v₁ + v₂)) (hd1 : d ∣ u₁) (hd2 : d ∣ u₂) (hd0 : d ≠ 0)
    (h₁ : u₁ ∣ P - v₁ ^ 2) (h₂ : u₂ ∣ P - v₂ ^ 2) :
    d ∣ s₁ * u₁ * v₂ + s₂ * u₂ * v₁ + s₃ * (v₁ * v₂ + P) ∧
    u₁ * u₂ / (d * d) ∣ P - ((s₁ * u₁ * v₂ + s₂ * u₂ * v₁ + s₃ * (v₁ * v₂ + P)) / d) ^ 2 := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  obtain ⟨e₁, he₁⟩ := hd1
  obtain ⟨e₂, he₂⟩ := hd2
  set N := s₁ * u₁ * v₂ + s₂ * u₂ * v₁ + s₃ * (v₁ * v₂ + P) with hN
  -- `N = d·v₂ + s₂u₂(v₁ − v₂) + s₃(P − v₂²)`, all divisible by `d`
  have hdN : d ∣ N := by
    refine ⟨v₂ + s₂ * e₂ * (v₁ - v₂) + s₃ * e₂ * a₂, ?_⟩
    have : N = d * v₂ + s₂ * u₂ * (v₁ - v₂) + s₃ * (P - v₂ ^ 2) := by rw [hN, hd]; ring
    rw [this, ha₂, he₂]; ring
  obtain ⟨w, hw⟩ := hdN
  have hwd : N / d = w := by rw [hw, mul_div_cancel_left₀ _ hd0]
  have hu : u₁ * u₂ / (d * d) = e₁ * e₂ := by
    rw [he₁, he₂, show d * e₁ * (d * e₂) = (d * d) * (e₁ * e₂) by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero hd0 hd0)]
  refine ⟨⟨w, hw⟩, ?_⟩
  rw [hwd, hu]
  -- `d(w − v₁) = u₁·X₁`, `d(w − v₂) = u₂·X₂`, `d·Q = u₁u₂·c₂` with `w² − P = (w − v₁)(w − v₂) + Q`
  refine ⟨-((s₁ * (v₂ - v₁) + s₃ * a₁) * (s₂ * (v₁ - v₂) + s₃ * a₂) + d * (-(s₁ * a₂) - s₂ * a₁)), ?_⟩
  have key : (d * d) * (P - w ^ 2) =
      (d * d) * (e₁ * e₂ * -((s₁ * (v₂ - v₁) + s₃ * a₁) * (s₂ * (v₁ - v₂) + s₃ * a₂) +
        d * (-(s₁ * a₂) - s₂ * a₁))) := by
    have h1 : d * (w - v₁) = u₁ * (s₁ * (v₂ - v₁) + s₃ * a₁) := by
      rw [mul_sub, ← hw, hN, hd]; linear_combination s₃ * ha₁
    have h2 : d * (w - v₂) = u₂ * (s₂ * (v₁ - v₂) + s₃ * a₂) := by
      rw [mul_sub, ← hw, hN, hd]; linear_combination s₃ * ha₂
    have h3 : d * ((v₁ + v₂) * w - v₁ * v₂ - P) = u₁ * u₂ * (-(s₁ * a₂) - s₂ * a₁) := by
      have : d * ((v₁ + v₂) * w - v₁ * v₂ - P) = (v₁ + v₂) * N - d * (v₁ * v₂ + P) := by
        rw [hw]; ring
      rw [this, hN, hd]; linear_combination (-(s₁ * u₁)) * ha₂ - s₂ * u₂ * ha₁
    have : (d * d) * (P - w ^ 2) = -((d * (w - v₁)) * (d * (w - v₂)) +
        d * (d * ((v₁ + v₂) * w - v₁ * v₂ - P))) := by ring
    rw [this, h1, h2, h3, he₁, he₂]; ring
  exact mul_left_cancel₀ (mul_ne_zero hd0 hd0) key

/-- **One reduction step, the algebra.** If `u ∣ P − v²` and `P − v² = u·q`, then `q ∣ P − v′²` for
any `v′ ≡ −v (mod q)`. -/
theorem reduceStep_core {P u v q v' : F[X]} (h : P - v ^ 2 = u * q) (hv' : q ∣ v' + v) :
    q ∣ P - v' ^ 2 := by
  obtain ⟨k, hk⟩ := hv'
  refine ⟨u - k * (v' - v), ?_⟩
  have : P - v' ^ 2 = (P - v ^ 2) - (v' + v) * (v' - v) := by ring
  rw [this, h, hk]; ring

end CantorCore

open CompPoly

section Bridge

variable {K : Type} [Field K] [DecidableEq K]

local notation "tp" => CompPoly.CPolynomial.toPoly

lemma tp_div (p q : Poly K) : tp (p / q) = tp p / tp q := CPolynomial.div_toPoly_eq_div p q

lemma tp_mod_monic (p q : Poly K) (hq : (tp q).Monic) : tp (p % q) = tp p % tp q := by
  have h1 := CPolynomial.mod_toPoly_eq_smul_mod p q
  rw [CPolynomial.leadingCoeff_toPoly, hq.leadingCoeff, inv_one, one_smul] at h1
  exact h1

omit [DecidableEq K] in
lemma mod_monic_eq (p q : K[X]) (hq : q.Monic) : p % q = p %ₘ q := by
  rw [Polynomial.mod_def, hq.leadingCoeff, inv_one, Polynomial.C_1, mul_one]

lemma tp_monicize (p : Poly K) : tp (monicize p) = Polynomial.C (tp p).leadingCoeff⁻¹ * tp p := by
  rw [monicize, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.leadingCoeff_toPoly]

lemma monic_tp_monicize {p : Poly K} (hp : tp p ≠ 0) : (tp (monicize p)).Monic := by
  rw [tp_monicize]; exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))

/-- `MP.Valid` in Mathlib's terms. -/
lemma valid_iff (P : Poly K) (D : MP K) :
    D.Valid P ↔ (tp D.u).Monic ∧ (tp D.v = 0 ∨ (tp D.v).natDegree < (tp D.u).natDegree) ∧
      tp D.u ∣ tp P - tp D.v ^ 2 := by
  have hv0 : D.v = 0 ↔ tp D.v = 0 := by
    constructor
    · intro h; rw [h]; exact CPolynomial.toPoly_zero
    · intro h; exact CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm)
  unfold MP.Valid
  rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly,
    hv0]
  constructor
  · rintro ⟨hlc, hv, hm⟩
    refine ⟨hlc, hv, ?_⟩
    have := congrArg tp hm
    rw [tp_mod_monic _ _ hlc, CPolynomial.toPoly_zero, CPolynomial.toPoly_sub,
      CPolynomial.toPoly_mul, mod_monic_eq _ _ hlc, Polynomial.modByMonic_eq_zero_iff_dvd hlc] at this
    rwa [sq]
  · rintro ⟨hlc, hv, hm⟩
    refine ⟨hlc, hv, CPolynomial.toPoly_injective ?_⟩
    rw [tp_mod_monic _ _ hlc, CPolynomial.toPoly_zero, CPolynomial.toPoly_sub,
      CPolynomial.toPoly_mul, mod_monic_eq _ _ hlc, Polynomial.modByMonic_eq_zero_iff_dvd hlc, ← sq]
    exact hm

omit [DecidableEq K] in
lemma tp_ne_zero_of_monic {p : K[X]} (h : p.Monic) : p ≠ 0 := h.ne_zero

lemma mod_valid (w U : K[X]) (hU : U.Monic) : w % U = 0 ∨ (w % U).natDegree < U.natDegree := by
  rw [mod_monic_eq _ _ hU]
  by_cases h1 : U = 1
  · left; rw [h1, Polynomial.modByMonic_one]
  · right; exact Polynomial.natDegree_modByMonic_lt w hU h1

omit [DecidableEq K] in
/-- `U ∣ P − w²` and `v = w mod U` give `U ∣ P − v²`. -/
lemma dvd_of_mod {P w U : K[X]} (h : U ∣ P - w ^ 2) : U ∣ P - (w % U) ^ 2 := by
  have e : w % U = w - U * (w / U) := EuclideanDomain.mod_eq_sub_mul_div w U
  have : P - (w % U) ^ 2 = (P - w ^ 2) + U * ((w / U) * (2 * w - U * (w / U))) := by
    rw [e]; ring
  rw [this]; exact dvd_add h (dvd_mul_right _ _)

/-- **Composition** keeps pairs valid, and `deg u ≤ deg u₁ + deg u₂`. -/
lemma compose_valid {P : Poly K} {D₁ D₂ : MP K} (h₁ : D₁.Valid P) (h₂ : D₂.Valid P) :
    (compose P D₁ D₂).Valid P ∧
      (tp (compose P D₁ D₂).u).natDegree ≤ (tp D₁.u).natDegree + (tp D₂.u).natDegree := by
  rw [valid_iff] at h₁ h₂
  obtain ⟨hm₁, -, hd₁⟩ := h₁
  obtain ⟨hm₂, -, hd₂⟩ := h₂
  have hb1 := CPolynomial.xgcd_bezout D₁.u D₂.u 0
  have hg1 := CPolynomial.xgcd_toPoly_eq_gcd D₁.u D₂.u
  rcases hR1 : CPolynomial.xgcd D₁.u D₂.u with ⟨g₁, a₁, b₁⟩
  rw [hR1] at hb1 hg1
  have hb2 := CPolynomial.xgcd_bezout g₁ (D₁.v + D₂.v) 0
  have hg2 := CPolynomial.xgcd_toPoly_eq_gcd g₁ (D₁.v + D₂.v)
  rcases hR2 : CPolynomial.xgcd g₁ (D₁.v + D₂.v) with ⟨g₂, a₂, b₂⟩
  rw [hR2] at hb2 hg2
  change g₁ = a₁ * D₁.u + b₁ * D₂.u at hb1
  change g₂ = a₂ * g₁ + b₂ * (D₁.v + D₂.v) at hb2
  simp only at hg1 hg2
  have hc : compose P D₁ D₂ = ⟨monicize ((D₁.u * D₂.u) / (g₂ * g₂)),
      ((a₂ * a₁ * D₁.u * D₂.v + a₂ * b₁ * D₂.u * D₁.v + b₂ * (D₁.v * D₂.v + P)) / g₂) %
        monicize ((D₁.u * D₂.u) / (g₂ * g₂))⟩ := by
    simp only [compose, hR1, hR2]
  rw [hc]
  -- Mathlib side
  have hd : tp g₂ = tp (a₂ * a₁) * tp D₁.u + tp (a₂ * b₁) * tp D₂.u + tp b₂ * (tp D₁.v + tp D₂.v) := by
    rw [← CPolynomial.toPoly_add, ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_mul,
      ← CPolynomial.toPoly_mul, ← CPolynomial.toPoly_add, ← CPolynomial.toPoly_add]
    congr 1; rw [hb2, hb1]; ring
  have hdg1 : tp g₂ ∣ tp g₁ := by rw [hg2]; exact EuclideanDomain.gcd_dvd_left _ _
  have hdu1 : tp g₂ ∣ tp D₁.u := hdg1.trans (by rw [hg1]; exact EuclideanDomain.gcd_dvd_left _ _)
  have hdu2 : tp g₂ ∣ tp D₂.u := hdg1.trans (by rw [hg1]; exact EuclideanDomain.gcd_dvd_right _ _)
  have hu1 : tp D₁.u ≠ 0 := hm₁.ne_zero
  have hu2 : tp D₂.u ≠ 0 := hm₂.ne_zero
  have hd0 : tp g₂ ≠ 0 := by
    intro h0; exact hu1 (zero_dvd_iff.1 (h0 ▸ hdu1))
  obtain ⟨hdN, hcore⟩ := CantorCore.compose_core hd hdu1 hdu2 hd0 hd₁ hd₂
  set q := tp D₁.u * tp D₂.u / (tp g₂ * tp g₂) with hq
  have hq_tp : tp ((D₁.u * D₂.u) / (g₂ * g₂)) = q := by
    rw [tp_div, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul]
  have hddu : tp g₂ * tp g₂ ∣ tp D₁.u * tp D₂.u := mul_dvd_mul hdu1 hdu2
  have hq0 : q ≠ 0 := by
    intro h0
    have := EuclideanDomain.mul_div_cancel' (mul_ne_zero hd0 hd0) hddu
    rw [← hq, h0, mul_zero] at this
    exact mul_ne_zero hu1 hu2 this.symm
  have hU : tp (monicize ((D₁.u * D₂.u) / (g₂ * g₂))) = Polynomial.C q.leadingCoeff⁻¹ * q := by
    rw [tp_monicize, hq_tp]
  have hUm : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hq0))
  have hUq : Polynomial.C q.leadingCoeff⁻¹ * q ∣ q :=
    ⟨Polynomial.C q.leadingCoeff, by
      rw [mul_comm, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hq0),
        Polynomial.C_1, one_mul]⟩
  have hNtp : tp ((a₂ * a₁ * D₁.u * D₂.v + a₂ * b₁ * D₂.u * D₁.v + b₂ * (D₁.v * D₂.v + P)) / g₂) =
      (tp (a₂ * a₁) * tp D₁.u * tp D₂.v + tp (a₂ * b₁) * tp D₂.u * tp D₁.v +
        tp b₂ * (tp D₁.v * tp D₂.v + tp P)) / tp g₂ := by
    rw [tp_div]; congr 1
    simp only [CPolynomial.toPoly_add, CPolynomial.toPoly_mul]
  refine ⟨(valid_iff _ _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hU]; exact hUm
  · rw [tp_mod_monic _ _ (hU ▸ hUm), hU, hNtp]; exact mod_valid _ _ hUm
  · rw [tp_mod_monic _ _ (hU ▸ hUm), hU, hNtp]
    exact dvd_of_mod (hUq.trans hcore)
  · rw [hU, Polynomial.natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.2 hq0))]
    have e := EuclideanDomain.mul_div_cancel' (mul_ne_zero hd0 hd0) hddu
    rw [← hq] at e
    have := congrArg Polynomial.natDegree e
    rw [Polynomial.natDegree_mul (mul_ne_zero hd0 hd0) hq0,
      Polynomial.natDegree_mul hu1 hu2] at this
    omega

/-- **One reduction step** keeps pairs valid and lowers `deg u` while `deg u > g`. -/
lemma reduceStep_valid {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1) {D : MP K}
    (h : D.Valid P) (hg : g < (tp D.u).natDegree) :
    (reduceStep P D).Valid P ∧ (tp (reduceStep P D).u).natDegree < (tp D.u).natDegree := by
  rw [valid_iff] at h
  obtain ⟨hm, hv, hdv⟩ := h
  have hu0 : tp D.u ≠ 0 := hm.ne_zero
  have hPv : tp P - tp D.v ^ 2 ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree (sub_eq_zero.1 h0)
    rw [Polynomial.natDegree_pow, hP] at this; omega
  set q := (tp P - tp D.v ^ 2) / tp D.u with hq
  have hfac : tp P - tp D.v ^ 2 = tp D.u * q := (EuclideanDomain.mul_div_cancel' hu0 hdv).symm
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hfac; exact hPv hfac
  have hq_tp : tp ((P - D.v * D.v) / D.u) = q := by
    rw [tp_div, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, ← sq]
  have hU : tp (monicize ((P - D.v * D.v) / D.u)) = Polynomial.C q.leadingCoeff⁻¹ * q := by
    rw [tp_monicize, hq_tp]
  have hlc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hq0)
  have hUm : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hq0))
  have hfac' : tp P - tp D.v ^ 2 = (tp D.u * Polynomial.C q.leadingCoeff) *
      (Polynomial.C q.leadingCoeff⁻¹ * q) := by
    rw [hfac, show tp D.u * Polynomial.C q.leadingCoeff * (Polynomial.C q.leadingCoeff⁻¹ * q) =
      tp D.u * (Polynomial.C (q.leadingCoeff * q.leadingCoeff⁻¹) * q) by rw [Polynomial.C_mul]; ring,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hq0), Polynomial.C_1, one_mul]
  have hrs : reduceStep P D = ⟨monicize ((P - D.v * D.v) / D.u),
      (-D.v) % monicize ((P - D.v * D.v) / D.u)⟩ := rfl
  rw [hrs]
  have hv' : tp ((-D.v) % monicize ((P - D.v * D.v) / D.u)) =
      (-tp D.v) % (Polynomial.C q.leadingCoeff⁻¹ * q) := by
    rw [tp_mod_monic _ _ (hU ▸ hUm), hU, CPolynomial.toPoly_neg]
  refine ⟨(valid_iff _ _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hU]; exact hUm
  · rw [hv', hU]; exact mod_valid _ _ hUm
  · rw [hv', hU]
    refine CantorCore.reduceStep_core hfac' ⟨-((-tp D.v) / (Polynomial.C q.leadingCoeff⁻¹ * q)), ?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]; ring
  · rw [hU, Polynomial.natDegree_C_mul hlc]
    have hdeg : (tp D.u).natDegree + q.natDegree = (tp P - tp D.v ^ 2).natDegree := by
      rw [hfac, Polynomial.natDegree_mul hu0 hq0]
    have hle : (tp P - tp D.v ^ 2).natDegree ≤ max (2 * g + 1) (2 * (tp D.v).natDegree) := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [hP, Polynomial.natDegree_pow]
    rcases hv with hv0 | hvlt
    · have h0 : (tp D.v).natDegree = 0 := by rw [hv0, Polynomial.natDegree_zero]
      rw [h0] at hle
      have : (tp P - tp D.v ^ 2).natDegree ≤ 2 * g + 1 := by simpa using hle
      omega
    · rcases le_max_iff.1 hle with h1 | h1 <;> omega

/-- **Reduction** with enough fuel ends valid with `deg u ≤ g`. -/
lemma reduce_valid {g : ℕ} {P : Poly K} (hP : (tp P).natDegree = 2 * g + 1) :
    ∀ (n : ℕ) (D : MP K), D.Valid P → (tp D.u).natDegree ≤ g + n →
      (reduce g P n D).Valid P ∧ (reduce g P n D).u.natDegree ≤ g := by
  intro n
  induction n with
  | zero =>
    intro D h hle
    refine ⟨h, ?_⟩
    show D.u.natDegree ≤ g
    rw [CPolynomial.natDegree_toPoly]; simpa using hle
  | succ n ih =>
    intro D h hle
    by_cases hg : D.u.natDegree ≤ g
    · have e : reduce g P (n + 1) D = D := by simp [reduce, hg]
      rw [e]; exact ⟨h, hg⟩
    · have e : reduce g P (n + 1) D = reduce g P n (reduceStep P D) := by simp [reduce, hg]
      rw [e]
      rw [CPolynomial.natDegree_toPoly] at hg
      obtain ⟨h', hlt⟩ := reduceStep_valid hP h (by omega)
      exact ih _ h' (by omega)

end Bridge

section V1

/-- **V1 (Cantor is closed).** Valid pairs stay valid under `compose`, `reduceStep` (for
`deg u > g`), `cadd`, `cnsmul`; `reduce` ends with `deg u ≤ g`. -/
theorem cadd_valid {K : Type} [Field K] [DecidableEq K] {g : ℕ} {P : Poly K}
    (hP : (CPolynomial.toPoly P).natDegree = 2 * g + 1) {D₁ D₂ : MP K}
    (h₁ : D₁.Valid P) (h₂ : D₂.Valid P) :
    (cadd g P D₁ D₂).Valid P ∧ (cadd g P D₁ D₂).u.natDegree ≤ g := by
  obtain ⟨hc, hdeg⟩ := compose_valid h₁ h₂
  refine reduce_valid hP _ _ hc ?_
  rw [CPolynomial.natDegree_toPoly D₁.u, CPolynomial.natDegree_toPoly D₂.u]
  omega

end V1

end Risch.Jac
