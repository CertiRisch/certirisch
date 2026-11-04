import Risch.Exp.LogLevel
import Risch.Exp.Spec.CancelExpSpec
import Risch.Exp.Spec.BoundSpec

/-!
# P11a item (3): the log-level stages (P9's off-path stages, Appendix G)

* `boundPrim_sound` (RdeBoundDegreePrim, p.198): **revised** under the standing authorization
  (ADR 0005 "P11a status 5"): `[CharZero k]` added; it is false in characteristic 2
  (`Test/BoundPrimCex.lean`).
* `cancelPrimStage_spec`, `cancelPrimStage_ne_reject` (PolyRischDECancelPrim, p.212), as signed
  off.
* `boundPrimX_agree`, `cancelPrimStageX_agree`: the executable twins compute the model stages.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

set_option linter.unusedVariables false

/-! ## G1: the log-level stages (Appendix G) -/

section Model

open Classical

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- Appendix G: a level-below RDE oracle whose `none` answers are correct. -/
def RdeNoneCorrect (b : k) (rde : k → Option k) : Prop :=
  ∀ γ, rde γ = none → ¬ ∃ s : k, s′ + b * s = γ

/-! ### Helpers -/

theorem coeff_DP (η₀ b : k) (q : k[X]) (i : ℕ) :
    ((𝒟 (C η₀)) q + C b * q).coeff i =
      (q.coeff i)′ + b * q.coeff i + η₀ * (q.coeff (i + 1) * (i + 1)) := by
  rw [coeff_add, Risch.coeff_implicitDeriv_C, coeff_C_mul]; ring

theorem ne_zero_of_not_logDeriv {b : k} (hb : ¬ IsLogDerivElt b) {w : k} (hw : w ≠ 0) :
    w′ + b * w ≠ 0 := by
  intro h
  apply hb
  refine ⟨w⁻¹, inv_ne_zero hw, ?_⟩
  rw [Derivation.leibniz_inv, smul_eq_mul]
  have hw' : w′ = -(b * w) := by linear_combination h
  rw [hw']
  field_simp

theorem eq_of_not_logDeriv {b : k} (hb : ¬ IsLogDerivElt b) {s t γ : k}
    (hs : s′ + b * s = γ) (ht : t′ + b * t = γ) : s = t := by
  by_contra hne
  apply ne_zero_of_not_logDeriv hb (sub_ne_zero.2 hne)
  rw [map_sub]
  linear_combination hs - ht

theorem deg_eq_of_not_logDeriv (η₀ : k) {b : k} (hb : ¬ IsLogDerivElt b) {r c : k[X]}
    (hr : r ≠ 0) (h : (𝒟 (C η₀)) r + C b * r = c) :
    c.natDegree = r.natDegree ∧ c.leadingCoeff = r.leadingCoeff′ + b * r.leadingCoeff := by
  have hd : c.coeff r.natDegree = r.leadingCoeff′ + b * r.leadingCoeff := by
    rw [← h, coeff_DP, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
    simp only [zero_mul, mul_zero, add_zero]; rfl
  have hne : c.coeff r.natDegree ≠ 0 :=
    hd ▸ ne_zero_of_not_logDeriv hb (leadingCoeff_ne_zero.2 hr)
  have hle : c.natDegree ≤ r.natDegree := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [← h, coeff_DP, coeff_eq_zero_of_natDegree_lt hN,
      coeff_eq_zero_of_natDegree_lt (hN.trans (Nat.lt_succ_self _))]
    simp
  have heq := natDegree_eq_of_le_of_coeff_ne_zero hle hne
  refine ⟨heq, ?_⟩
  rw [leadingCoeff, heq, hd]

/-- The loop's step lowers the degree. -/
theorem step_degree_lt (η₀ b : k) (c : k[X]) (s : k) (hs : s′ + b * s = c.leadingCoeff) :
    (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀)) (C s * X ^ c.natDegree)).degree <
      (c.natDegree : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  have e : c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀)) (C s * X ^ c.natDegree) =
      c - ((𝒟 (C η₀)) (C s * X ^ c.natDegree) + C b * (C s * X ^ c.natDegree)) := by ring
  rw [e, coeff_sub, coeff_DP, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    if_neg (by omega : i + 1 ≠ c.natDegree)]
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst h
    simp only [if_true, mul_zero, zero_mul, add_zero]
    rw [hs, leadingCoeff, sub_self]
  · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt h]; simp

theorem step_cases (η₀ b : k) (c : k[X]) (s : k) (hs : s′ + b * s = c.leadingCoeff) :
    let c' := c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀)) (C s * X ^ c.natDegree)
    c' = 0 ∨ c'.natDegree < c.natDegree := by
  intro c'
  have h := step_degree_lt η₀ b c s hs
  by_cases h0 : c' = 0
  · exact Or.inl h0
  · right
    rw [degree_eq_natDegree h0] at h
    exact_mod_cast h

theorem solvable_step_prim (η₀ : k) {b : k} (hb : ¬ IsLogDerivElt b) {c : k[X]} (hc : c ≠ 0)
    {n : ℤ} {s : k} (hs : s′ + b * s = c.leadingCoeff)
    (hsol : PolyRdeSolvable (C η₀) 1 (C b) c n) :
    PolyRdeSolvable (C η₀) 1 (C b)
      (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀)) (C s * X ^ c.natDegree))
      ((c.natDegree : ℤ) - 1) := by
  obtain ⟨r, -, h⟩ := hsol
  rw [one_mul] at h
  have r0 : r ≠ 0 := by rintro rfl; simp at h; exact hc h.symm
  obtain ⟨hdeg, hlc⟩ := deg_eq_of_not_logDeriv η₀ hb r0 h
  have hsr : s = r.leadingCoeff := eq_of_not_logDeriv hb hs hlc.symm
  refine ⟨r.eraseLead, ?_, ?_⟩
  · rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero r with h' | h'
    · right; rw [hdeg]; omega
    · left; exact h'
  · rw [one_mul, hdeg, hsr, ← self_sub_C_mul_X_pow r, ← h, map_sub]
    ring

/-- What the loop's output means (with accumulator `acc`), under `¬ IsLogDerivElt b` and a
correct `none`. -/
def LoopOkP (η₀ b : k) (c : k[X]) (n : ℤ) (acc : k[X]) : SolOut k[X] → Prop
  | .sol q => ∃ r, q = acc + r ∧ (r = 0 ∨ (r.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) r + C b * r = c
  | .no => ¬ PolyRdeSolvable (C η₀) 1 (C b) c n
  | .reject => True

theorem cancelPrimLoop_ok (η₀ b : k) (hb : ¬ IsLogDerivElt b) (rde : k → Option k)
    (hrde : RdeNoneCorrect b rde) :
    ∀ (fuel : ℕ) (c : k[X]) (n : ℤ) (acc : k[X]),
      LoopOkP η₀ b c n acc (cancelPrimLoop η₀ b rde fuel c n acc)
  | 0, _, _, _ => trivial
  | fuel + 1, c, n, acc => by
    rw [cancelPrimLoop]
    split_ifs with h1 h2
    · exact ⟨0, by simp, Or.inl rfl, by simp [h1]⟩
    · rintro ⟨r, hr, h⟩
      rw [one_mul] at h
      have r0 : r ≠ 0 := by rintro rfl; simp at h; exact h1 h.symm
      obtain ⟨hdeg, -⟩ := deg_eq_of_not_logDeriv η₀ hb r0 h
      rcases hr with hr | hr
      · exact r0 hr
      · omega
    · cases hr : rde c.leadingCoeff with
      | some s =>
        dsimp only
        split_ifs with h3
        · have ih := cancelPrimLoop_ok η₀ b hb rde hrde fuel
            (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀)) (C s * X ^ c.natDegree))
            ((c.natDegree : ℤ) - 1) (acc + C s * X ^ c.natDegree)
          generalize cancelPrimLoop η₀ b rde fuel _ _ _ = o at ih
          cases o with
          | sol q =>
            obtain ⟨r, rfl, hr', h⟩ := ih
            refine ⟨C s * X ^ c.natDegree + r, by ring, Or.inr ?_, ?_⟩
            · have h4 := natDegree_add_le (C s * X ^ c.natDegree) r
              have h5 := natDegree_C_mul_X_pow_le s c.natDegree
              rcases hr' with hr' | hr'
              · subst hr'; simp only [natDegree_zero] at h4; omega
              · omega
            · rw [map_add]
              linear_combination h
          | no => exact fun hsol => ih (solvable_step_prim η₀ hb h1 h3 hsol)
          | reject => trivial
        · trivial
      | none =>
        dsimp only
        intro hsol
        apply hrde _ hr
        obtain ⟨r, -, h⟩ := hsol
        rw [one_mul] at h
        have r0 : r ≠ 0 := by rintro rfl; simp at h; exact h1 h.symm
        obtain ⟨-, hlc⟩ := deg_eq_of_not_logDeriv η₀ hb r0 h
        exact ⟨r.leadingCoeff, hlc.symm⟩

theorem cancelPrimLoop_ne_reject (η₀ b : k) (rde : k → Option k)
    (hrde : ∀ β γ s, rde γ = some s → s′ + β * s = γ) :
    ∀ (fuel : ℕ) (c : k[X]) (n : ℤ) (acc : k[X]), 1 ≤ fuel → (c ≠ 0 → c.natDegree + 2 ≤ fuel) →
      cancelPrimLoop η₀ b rde fuel c n acc ≠ .reject
  | 0, _, _, _, h, _ => absurd h (by omega)
  | fuel + 1, c, n, acc, _, hf => by
    rw [cancelPrimLoop]
    split_ifs with h1 h2
    · simp
    · simp
    · cases hr : rde c.leadingCoeff with
      | some s =>
        dsimp only
        have hs : s′ + b * s = c.leadingCoeff := hrde b _ s hr
        simp only [hs, ↓reduceIte]
        have hd := hf h1
        apply cancelPrimLoop_ne_reject η₀ b rde hrde fuel _ _ _ (by omega)
        intro he
        rcases step_cases η₀ b c s hs with h' | h'
        · exact absurd h' he
        · omega
      | none => simp

theorem yes_sol {η₀ b z : k} (hz : z ≠ 0) (hbz : b = z′ / z) {c p : k[X]} {n : ℤ}
    (hp : (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c) :
    (C z⁻¹ * p = 0 ∨ ((C z⁻¹ * p).natDegree : ℤ) ≤ n) ∧
      (𝒟 (C η₀)) (C z⁻¹ * p) + C b * (C z⁻¹ * p) = c := by
  obtain ⟨hp1, hp2⟩ := hp
  refine ⟨?_, ?_⟩
  · rcases hp1 with h | h
    · left; rw [h, mul_zero]
    · right; rwa [natDegree_C_mul (inv_ne_zero hz)]
  · have h1 : C z⁻¹ * C z = (1 : k[X]) := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
    have key : (z⁻¹)′ + b * z⁻¹ = 0 := by
      rw [Derivation.leibniz_inv, smul_eq_mul, hbz]
      field_simp
      ring
    have h2 : C ((z⁻¹)′) + C b * C z⁻¹ = (0 : k[X]) := by
      rw [← map_mul, ← map_add, key, map_zero]
    rw [Risch.implicitDeriv_mul, Differential.implicitDeriv_C, hp2]
    linear_combination c * h1 + p * h2

theorem yes_no {η₀ b z : k} (hz : z ≠ 0) (hbz : b = z′ / z) {c : k[X]} {n : ℤ}
    (hsol : PolyRdeSolvable (C η₀) 1 (C b) c n) :
    ∃ p : k[X], (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c := by
  obtain ⟨q, hq, h⟩ := hsol
  refine ⟨C z * q, ?_, ?_⟩
  · rcases hq with h' | h'
    · left; rw [h', mul_zero]
    · right; rwa [natDegree_C_mul hz]
  · have key : z′ = z * b := by rw [hbz]; field_simp
    rw [Risch.implicitDeriv_mul, Differential.implicitDeriv_C, ← h, key, map_mul]
    ring

theorem cancelPrimStage_spec (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ)
    (hb : ansb = .no → ¬ IsLogDerivElt b)
    (hrde : ansb = .no → RdeNoneCorrect b rde)
    (hint : ∀ z, ansb = .yes z → intAns = none →
      ¬ ∃ p : k[X], (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c) :
    match cancelPrimStage η₀ b ansb intAns rde c n with
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) q + C b * q = c
    | .no => ¬ PolyRdeSolvable (C η₀) 1 (C b) c n
    | .reject => True := by
  cases ansb with
  | yes z =>
    simp only [cancelPrimStage]
    split_ifs with hy
    · obtain ⟨hz, hbz⟩ := hy
      cases intAns with
      | some p =>
        dsimp only
        split_ifs with hp
        · exact yes_sol hz hbz hp
        · trivial
      | none => exact fun hsol => hint z rfl rfl (yes_no hz hbz hsol)
    · trivial
  | no =>
    have hl := cancelPrimLoop_ok η₀ b (hb rfl) rde (hrde rfl) (c.natDegree + 2) c n 0
    simp only [cancelPrimStage]
    generalize cancelPrimLoop η₀ b rde (c.natDegree + 2) c n 0 = o at hl ⊢
    cases o with
    | sol q => obtain ⟨r, rfl, h⟩ := hl; simpa using h
    | no => exact hl
    | reject => trivial

theorem cancelPrimStage_ne_reject (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ)
    (hyes : ∀ z, ansb = .yes z → z ≠ 0 ∧ b = z′ / z)
    (hint : ∀ z p, ansb = .yes z → intAns = some p →
      (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c)
    (hrde : ∀ β γ s, rde γ = some s → s′ + β * s = γ) :
    cancelPrimStage η₀ b ansb intAns rde c n ≠ .reject := by
  cases ansb with
  | yes z =>
    obtain ⟨hz, hbz⟩ := hyes z rfl
    simp only [cancelPrimStage, hz, hbz, ne_eq, not_true_eq_false, and_self, not_false_eq_true,
      ↓reduceIte]
    cases intAns with
    | some p =>
      have hi := hint z p rfl rfl
      simp [hi]
    | none => simp
  | no =>
    exact cancelPrimLoop_ne_reject η₀ b rde hrde (c.natDegree + 2) c n 0 (by omega)
      (fun _ => le_refl _)

end Model

section BoundPrim

open Classical

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

theorem coeff_mul_of_le {p q : k[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ h₁ h₂
    have h₁ : i + j = m + n := Finset.HasAntidiagonal.mem_antidiagonal.1 h₁
    by_cases H : m < i
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt H), zero_mul]
    · have : n < j := by
        by_contra H'
        apply h₂
        simp only [Prod.mk.injEq]
        omega
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt this), mul_zero]
  · intro h; simp at h

theorem deriv_div_of_deriv_eq_zero {x w : k} (hw : w′ = 0) : (x / w)′ = x′ / w := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hw]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem natDegree_D_le (η₀ : k) (q : k[X]) : ((𝒟 (C η₀)) q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [Risch.coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hN,
      coeff_eq_zero_of_natDegree_lt (hN.trans (Nat.lt_succ_self _))]
    simp

theorem coeff_D_top (η₀ : k) (q : k[X]) : ((𝒟 (C η₀)) q).coeff q.natDegree = q.leadingCoeff′ := by
  rw [Risch.coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
  simp only [zero_mul, mul_zero, add_zero]; rfl

variable [CharZero k]

theorem intLim_unique (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) {m m' : ℤ} {w z : k}
    (h : (m : k) * η₀ + w′ = (m' : k) * η₀ + z′) : m = m' := by
  by_contra hne
  have hd : ((m - m' : ℤ) : k) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hne)
  apply hη₀ ((z - w) / ((m - m' : ℤ) : k))
  rw [deriv_div_of_deriv_eq_zero (Derivation.map_intCast _ _), div_eq_iff hd, map_sub]
  push_cast
  linear_combination -h

/-- The second coefficient: for `A·Dr + B·r = c` with `deg B < deg A` and a constant leading
coefficient of `r`, either the bound `deg r ≤ dc − deg A + 1`, or the limited-integration
condition on `−lc B / lc A`. -/
theorem sub_bound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) {A B r c : k[X]} (hA : A ≠ 0)
    (hB : B = 0 ∨ B.natDegree < A.natDegree) {j : ℕ} (hr : r.natDegree = j + 1)
    (hκ : (r.leadingCoeff)′ = 0) (h : A * (𝒟 (C η₀)) r + B * r = c) {dc : ℕ}
    (hc : c.natDegree ≤ dc) :
    (((j + 1 : ℕ) : ℤ) ≤ (dc : ℤ) - A.natDegree + 1) ∨
      (B ≠ 0 ∧ B.natDegree + 1 = A.natDegree ∧
        ∃ w : k, -B.leadingCoeff / A.leadingCoeff = ((j + 1 : ℕ) : k) * η₀ + w′) := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  set κ := r.leadingCoeff with hκdef
  have hκ0 : κ ≠ 0 := leadingCoeff_ne_zero.2 hr0
  have hκc : r.coeff (j + 1) = κ := by rw [hκdef, leadingCoeff, hr]
  have hDr : ((𝒟 (C η₀)) r).natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [Risch.coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < N + 1)]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN' | hN'
    · rw [← hN', hκc, hκ]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < N)]; simp
  have hDrj : ((𝒟 (C η₀)) r).coeff j = (r.coeff j)′ + η₀ * (κ * ((j : k) + 1)) := by
    rw [Risch.coeff_implicitDeriv_C, hκc]
  have hAlc : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA
  have hAt : (A * (𝒟 (C η₀)) r).coeff (A.natDegree + j) =
      A.leadingCoeff * ((r.coeff j)′ + η₀ * (κ * ((j : k) + 1))) := by
    rw [coeff_mul_of_le le_rfl hDr, hDrj]; rfl
  by_cases hcoef : c.coeff (A.natDegree + j) = 0
  · by_cases hBtop : B ≠ 0 ∧ B.natDegree + 1 = A.natDegree
    · right
      refine ⟨hBtop.1, hBtop.2, r.coeff j / κ, ?_⟩
      have hBt : (B * r).coeff (A.natDegree + j) = B.leadingCoeff * κ := by
        rw [show A.natDegree + j = B.natDegree + (j + 1) by omega,
          coeff_mul_of_le le_rfl hr.le, hκc]; rfl
      have hsum := hcoef
      rw [← h, coeff_add, hAt, hBt] at hsum
      rw [deriv_div_of_deriv_eq_zero hκ, div_eq_iff hAlc]
      field_simp
      push_cast
      linear_combination -hsum
    · have hBt : (B * r).coeff (A.natDegree + j) = 0 := by
        by_cases hB0 : B = 0
        · rw [hB0, zero_mul, coeff_zero]
        · have hB : B.natDegree < A.natDegree := hB.resolve_left hB0
          have : B.natDegree + 1 ≠ A.natDegree := fun e => hBtop ⟨hB0, e⟩
          apply coeff_eq_zero_of_natDegree_lt
          have := natDegree_mul_le (p := B) (q := r)
          omega
      have hsum := hcoef
      rw [← h, coeff_add, hAt, hBt, add_zero] at hsum
      have h0 : (r.coeff j)′ + η₀ * (κ * ((j : k) + 1)) = 0 :=
        (mul_eq_zero.1 hsum).resolve_left hAlc
      have hj : (κ * ((j : k) + 1)) ≠ 0 := mul_ne_zero hκ0 (by exact_mod_cast Nat.succ_ne_zero j)
      have hj' : (κ * ((j : k) + 1))′ = 0 := by
        rw [Derivation.leibniz, hκ, map_add, Derivation.map_natCast, Derivation.map_one_eq_zero]
        simp
      exfalso
      apply hη₀ (-(r.coeff j) / (κ * ((j : k) + 1)))
      rw [deriv_div_of_deriv_eq_zero hj', div_eq_iff hj, map_neg]
      linear_combination -h0
  · left
    have := le_natDegree_of_ne_zero hcoef
    push_cast
    omega


omit [CharZero k] in
theorem boundPrim_nonneg (a b : k[X]) (dc : ℕ) (ans1 : IntLimAns k) (ansL : LogDerivAns k)
    (ans2 : IntLimAns k) : 0 ≤ boundPrim a b dc ans1 ansL ans2 := by
  unfold boundPrim
  dsimp only
  split_ifs <;> (try cases ans1) <;> (try cases ansL) <;> (try cases ans2) <;> simp

omit [CharZero k] in
theorem boundPrim_ge_A {a b : k[X]} (dc : ℕ) (ans1 : IntLimAns k) (ansL : LogDerivAns k)
    (ans2 : IntLimAns k) (hA : b ≠ 0 ∧ (b.natDegree : ℤ) > a.natDegree) :
    (dc : ℤ) - b.natDegree ≤ boundPrim a b dc ans1 ansL ans2 := by
  unfold boundPrim
  dsimp only
  split_ifs <;> (try cases ans1) <;> (try cases ansL) <;> (try cases ans2) <;> simp

omit [CharZero k] in
theorem boundPrim_ge_notA {a b : k[X]} (dc : ℕ) (ans1 : IntLimAns k) (ansL : LogDerivAns k)
    (ans2 : IntLimAns k) (hA : ¬ (b ≠ 0 ∧ (b.natDegree : ℤ) > a.natDegree)) :
    (dc : ℤ) - a.natDegree + 1 ≤ boundPrim a b dc ans1 ansL ans2 := by
  unfold boundPrim
  dsimp only
  split_ifs <;> (try cases ans1) <;> (try cases ansL) <;> (try cases ans2) <;> simp

omit [CharZero k] in
theorem boundPrim_ge_C {a b : k[X]} (dc : ℕ) (ansL : LogDerivAns k) (ans2 : IntLimAns k)
    (hb : b ≠ 0) (hd : (b.natDegree : ℤ) = a.natDegree - 1) (m : ℤ) (z : k) :
    m ≤ boundPrim a b dc (.yes m z) ansL ans2 := by
  unfold boundPrim
  simp [hb, hd]

omit [CharZero k] in
theorem boundPrim_ge_D {a b : k[X]} (dc : ℕ) (ans1 : IntLimAns k) (hb : b ≠ 0)
    (hd : b.natDegree = a.natDegree) (z : k) (m : ℤ) (w : k) :
    m ≤ boundPrim a b dc ans1 (.yes z) (.yes m w) := by
  have : ¬ ((a.natDegree : ℤ) = a.natDegree - 1) := by omega
  unfold boundPrim
  simp [hb, hd, this]

/-- **`boundPrim_sound` in characteristic zero** (the statement of `boundPrim_sound` plus
`[CharZero k]`; without it the statement is false, `boundPrim_sound_false_char_two`). -/
theorem boundPrim_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (a b c : k[X]) (ha : a ≠ 0)
    (dc : ℕ) (hc : c.natDegree ≤ dc)
    (ans1 : IntLimAns k)
    (h1 : b ≠ 0 → (b.natDegree : ℤ) = a.natDegree - 1 →
      ans1.Correct (-b.leadingCoeff / a.leadingCoeff) η₀)
    (ansL : LogDerivAns k)
    (hL : b ≠ 0 → b.natDegree = a.natDegree → ansL.Correct (-b.leadingCoeff / a.leadingCoeff))
    (ans2 : IntLimAns k) (h2 : b ≠ 0 → b.natDegree = a.natDegree → ∀ z, ansL = .yes z →
      ans2.Correct (-(a * (𝒟 (C η₀)) (C z) + b * C z).leadingCoeff / (z * a.leadingCoeff)) η₀)
    (q : k[X]) (hq : a * (𝒟 (C η₀)) q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ boundPrim a b dc ans1 ansL ans2 := by
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  right
  by_cases hm0 : q.natDegree = 0
  · rw [hm0, Nat.cast_zero]; exact boundPrim_nonneg _ _ _ _ _ _
  obtain ⟨j, hj⟩ : ∃ j, q.natDegree = j + 1 := ⟨q.natDegree - 1, by omega⟩
  have hcoef : ∀ N, c.coeff N = (a * (𝒟 (C η₀)) q).coeff N + (b * q).coeff N := by
    intro N; rw [← hq, coeff_add]
  have hcN : ∀ N, c.coeff N ≠ 0 → N ≤ dc := fun N h => (le_natDegree_of_ne_zero h).trans hc
  have hqlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq0
  have halc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 ha
  have hDq := natDegree_D_le η₀ q
  have haTop : (a * (𝒟 (C η₀)) q).coeff (a.natDegree + q.natDegree) =
      a.leadingCoeff * q.leadingCoeff′ := by
    rw [coeff_mul_of_le le_rfl hDq, coeff_D_top]; rfl
  -- case deg b > deg a
  by_cases hA : b ≠ 0 ∧ (b.natDegree : ℤ) > a.natDegree
  · have h0 : (a * (𝒟 (C η₀)) q).coeff (b.natDegree + q.natDegree) = 0 :=
      coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
    have hne : c.coeff (b.natDegree + q.natDegree) ≠ 0 := by
      rw [hcoef, h0, zero_add, coeff_mul_degree_add_degree]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hA.1) hqlc
    have := hcN _ hne
    exact le_trans (by omega) (boundPrim_ge_A dc ans1 ansL ans2 hA)
  have hn0 := boundPrim_ge_notA dc ans1 ansL ans2 hA
  by_cases hD : b ≠ 0 ∧ b.natDegree = a.natDegree
  · -- case deg b = deg a
    have hc0 : c.coeff (a.natDegree + q.natDegree) =
        a.leadingCoeff * q.leadingCoeff′ + b.leadingCoeff * q.leadingCoeff := by
      rw [hcoef, haTop, ← hD.2, coeff_mul_degree_add_degree]
    by_cases hne : c.coeff (a.natDegree + q.natDegree) ≠ 0
    · have := hcN _ hne
      exact le_trans (by omega) hn0
    rw [not_not, hc0] at hne
    have hlog : IsLogDerivElt (-b.leadingCoeff / a.leadingCoeff) := by
      refine ⟨q.leadingCoeff, hqlc, ?_⟩
      field_simp
      linear_combination -hne
    have hL' := hL hD.1 hD.2
    cases ansL with
    | no => exact absurd hlog hL'
    | yes z =>
      obtain ⟨hz, hbz⟩ := hL'
      have hbz' : -b.leadingCoeff * z = z′ * a.leadingCoeff := (div_eq_div_iff halc hz).1 hbz
      obtain ⟨r, hrdef⟩ : ∃ r, r = C z⁻¹ * q := ⟨_, rfl⟩
      have hqr : q = C z * r := by
        rw [hrdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]
      have hr : r.natDegree = j + 1 := by rw [hrdef, natDegree_C_mul (inv_ne_zero hz), hj]
      have hrlc : r.leadingCoeff = z⁻¹ * q.leadingCoeff := by
        rw [hrdef, leadingCoeff_mul, leadingCoeff_C]
      have hκ : (r.leadingCoeff)′ = 0 := by
        rw [hrlc, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul]
        have hq' : q.leadingCoeff′ = z′ * q.leadingCoeff / z := by
          rw [eq_div_iff hz]
          apply mul_left_cancel₀ halc
          linear_combination z * hne + q.leadingCoeff * hbz'
        rw [hq', div_eq_mul_inv]
        ring
      have hA0 : a * C z ≠ 0 := mul_ne_zero ha (C_ne_zero.2 hz)
      have hAd : (a * C z).natDegree = a.natDegree := natDegree_mul_C hz
      have hAlc : (a * C z).leadingCoeff = a.leadingCoeff * z := by
        rw [leadingCoeff_mul, leadingCoeff_C]
      have hBle : (a * C z′ + b * C z).natDegree ≤ a.natDegree :=
        (natDegree_add_le _ _).trans (max_le (natDegree_mul_C_le _ _)
          ((natDegree_mul_C_le _ _).trans hD.2.le))
      have hbc : b.coeff a.natDegree = b.leadingCoeff := by rw [← hD.2]; rfl
      have hBtop : (a * C z′ + b * C z).coeff a.natDegree = 0 := by
        rw [coeff_add, coeff_mul_C, coeff_mul_C, hbc]
        show a.leadingCoeff * z′ + b.leadingCoeff * z = 0
        linear_combination -hbz'
      have hB : (a * C z′ + b * C z) = 0 ∨
          (a * C z′ + b * C z).natDegree < (a * C z).natDegree := by
        by_cases hB0 : a * C z′ + b * C z = 0
        · exact Or.inl hB0
        · right
          rw [hAd]
          refine lt_of_le_of_ne hBle fun e => ?_
          apply leadingCoeff_ne_zero.2 hB0
          rw [leadingCoeff, e, hBtop]
      have heq : (a * C z) * (𝒟 (C η₀)) r + (a * C z′ + b * C z) * r = c := by
        rw [← hq, hqr, Risch.implicitDeriv_mul, Differential.implicitDeriv_C]
        ring
      rcases sub_bound η₀ hη₀ hA0 hB hr hκ heq hc with h | ⟨hB0, -, w, hw⟩
      · rw [hj]; rw [hAd] at h; exact le_trans h hn0
      · have h2' := h2 hD.1 hD.2 z rfl
        rw [Differential.implicitDeriv_C] at h2'
        rw [hAlc, mul_comm a.leadingCoeff z] at hw
        cases ans2 with
        | no => exact absurd ⟨((j + 1 : ℕ) : ℤ), w, by rw [hw]; push_cast; ring⟩ h2'
        | yes m' w' =>
          have hu := intLim_unique η₀ hη₀ (m := ((j + 1 : ℕ) : ℤ)) (m' := m') (w := w) (z := w')
            (by rw [← h2']; rw [hw]; push_cast; ring)
          rw [hj, hu]
          exact boundPrim_ge_D dc ans1 hD.1 hD.2 z m' w'
  · -- deg b < deg a or b = 0
    have hBlt : b = 0 ∨ b.natDegree < a.natDegree := by
      by_cases hb0 : b = 0
      · exact Or.inl hb0
      · right
        have h3 : ¬ (b.natDegree : ℤ) > a.natDegree := fun h => hA ⟨hb0, h⟩
        have h4 : b.natDegree ≠ a.natDegree := fun h => hD ⟨hb0, h⟩
        omega
    by_cases htop : q.leadingCoeff′ = 0
    · rcases sub_bound η₀ hη₀ ha hBlt hj htop hq hc with h | ⟨hb0, hdb, w, hw⟩
      · rw [hj]; exact le_trans h hn0
      · have h1' := h1 hb0 (by omega)
        cases ans1 with
        | no => exact absurd ⟨((j + 1 : ℕ) : ℤ), w, by rw [hw]; push_cast; ring⟩ h1'
        | yes m' z =>
          have hu := intLim_unique η₀ hη₀ (m := ((j + 1 : ℕ) : ℤ)) (m' := m') (w := w) (z := z)
            (by rw [← h1']; rw [hw]; push_cast; ring)
          rw [hj, hu]
          exact boundPrim_ge_C dc ansL ans2 hb0 (by omega) m' z
    · have h0 : (b * q).coeff (a.natDegree + q.natDegree) = 0 := by
        rcases hBlt with hb | hb
        · rw [hb, zero_mul, coeff_zero]
        · exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
      have hne : c.coeff (a.natDegree + q.natDegree) ≠ 0 := by
        rw [hcoef, h0, add_zero, haTop]
        exact mul_ne_zero halc htop
      have := hcN _ hne
      exact le_trans (by omega) hn0

end BoundPrim


section Agree

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

/-- Map a terminal answer. -/
def solOutMap {A B : Type*} (f : A → B) : SolOut A → SolOut B
  | .sol q => .sol (f q)
  | .no => .no
  | .reject => .reject

local notation "τ" => CompPoly.CPolynomial.toPoly
local notation "𝒟" η => Differential.implicitDeriv η

theorem boundPrimX_agree (a b : Poly K) (dc : ℕ) (ans1 : IntLimAns K) (ansL : LogDerivAns K)
    (ans2 : IntLimAns K) :
    boundPrimX a b dc ans1 ansL ans2 =
      boundPrim (CompPoly.CPolynomial.toPoly a) (CompPoly.CPolynomial.toPoly b) dc ans1 ansL ans2 := by
  unfold boundPrimX boundPrim
  have hb : (τ b = 0) ↔ b = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff b
  simp only [← CompPoly.CPolynomial.natDegree_toPoly, ne_eq, hb]
  split_ifs <;> rfl

theorem toPoly_dMonoPX (η₀ s : K) (m : ℕ) :
    τ (dMonoPX η₀ s m) = (𝒟 (C η₀)) (C s * X ^ m) := by
  rw [dMonoPX, Poly.toPoly_polyDM, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
    CompPoly.CPolynomial.X_toPoly]

theorem cancelPrimLoopX_agree (η₀ b : K) (rde : K → Option K) :
    ∀ (fuel : ℕ) (c : Poly K) (n : ℤ) (acc : Poly K),
      solOutMap τ (cancelPrimLoopX η₀ b rde fuel c n acc) =
        cancelPrimLoop η₀ b rde fuel (τ c) n (τ acc)
  | 0, _, _, _ => rfl
  | fuel + 1, c, n, acc => by
    have hc : (τ c = 0) ↔ c = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff c
    rw [cancelPrimLoopX, cancelPrimLoop]
    simp only [← CompPoly.CPolynomial.natDegree_toPoly, ← CompPoly.CPolynomial.leadingCoeff_toPoly,
      hc]
    split_ifs with h1 h2
    · rfl
    · rfl
    · generalize rde _ = r
      cases r with
      | some s =>
        dsimp only
        split_ifs with h3
        · rw [cancelPrimLoopX_agree η₀ b rde fuel]
          congr 1
          · rw [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_sub,
              CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul,
              CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly,
              CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, toPoly_dMonoPX]
          · rw [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
              CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
              CompPoly.CPolynomial.X_toPoly]
        · rfl
      | none => rfl

theorem cancelPrimStageX_agree (η₀ b : K) (ansb : LogDerivAns K) (intAns : Option (Poly K))
    (rde : K → Option K) (c : Poly K) (n : ℤ) :
    solOutMap CompPoly.CPolynomial.toPoly (cancelPrimStageX η₀ b ansb intAns rde c n) =
      cancelPrimStage η₀ b ansb (intAns.map CompPoly.CPolynomial.toPoly) rde
        (CompPoly.CPolynomial.toPoly c) n := by
  cases ansb with
  | yes z =>
    simp only [cancelPrimStageX, cancelPrimStage]
    split_ifs with h
    swap
    · rfl
    · cases intAns with
      | some p =>
        simp only [Option.map]
        have hq0 : (τ p = 0) ↔ p = 0 := CompPoly.CPolynomial.toPoly_eq_zero_iff p
        have he : (Poly.polyDM (CompPoly.CPolynomial.C η₀) p = CompPoly.CPolynomial.C z * c) ↔
            ((𝒟 (C η₀)) (τ p) = C z * τ c) := by
          rw [← CompPoly.CPolynomial.C_toPoly, ← CompPoly.CPolynomial.C_toPoly,
            ← Poly.toPoly_polyDM, ← CompPoly.CPolynomial.toPoly_mul]
          exact (CompPoly.CPolynomial.toPoly_inj).symm
        simp only [← CompPoly.CPolynomial.natDegree_toPoly, hq0, he]
        split_ifs
        · simp only [solOutMap, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly]
        · rfl
      | none => rfl
  | no =>
    have := cancelPrimLoopX_agree η₀ b rde (c.natDegree + 2) c n 0
    rw [CompPoly.CPolynomial.toPoly_zero] at this
    simp only [cancelPrimStageX, cancelPrimStage]
    rw [this, CompPoly.CPolynomial.natDegree_toPoly]

end Agree

end Risch.Exp


