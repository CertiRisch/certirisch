import Risch.Rde.Basic

/-!
# The no-cancellation cases (Bronstein Lemma 6.5.1, p.206; PolyRischDENoCancel1–2, pp.208–209)

ADR 0005, P8; signed off 2026-11-02 (the domains as revised after review 2, M-1). For
`Dq + b·q = c` in `k[t]` with a degree bound `n`:

* `noCancel1`, for `b ≠ 0` and (`D = d/dt` or `deg b > max(0, δ(t) − 1)`). The leading monomial
  of `Dq + bq` is `lc(b)·lc(q)·t^{deg b + deg q}` (Lemma 6.5.1(i)), so `q` is found term by term.
  `noCancel1_spec` gives soundness of a returned `q` and completeness of "no".
* `noCancel2`, for `deg b < δ(t) − 1` (with `deg 0 = −∞`) and (`D = d/dt` or `δ(t) ≥ 2`). The
  leading monomial of `Dq + bq` for `deg q > 0` is `deg(q)·lc(q)·λ·t^{deg q + δ − 1}`
  (Lemma 6.5.1(ii)). A constant remainder is handed back to `k` (the cancellation case, P9).

**Departure** (recorded in ADR 0005, P8 status). In the degree-0 step, Bronstein's pseudo-code
(p.209) answers "no solution" when `deg b ≠ deg c`. That is wrong for `b = 0`, `deg c = 0` and
`δ ≥ 2`: `Dq = c` may have a solution `q ∈ k`. `noCancel2` hands that case back with `b₀ = 0`. On
log/exp towers (`δ ≤ 1`) the case does not arise.

Both are spec-level, well-founded recursions on the bound (`n` drops at each step); no
witnesses.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **`D = d/dt`**: the derivation is zero on `k` and `Dt = 1` (Bronstein's "base case"). -/
def IsDdt (η : k[X]) : Prop := η = 1 ∧ ∀ c : k, c′ = 0

/-- `δ(t) = deg Dt`. -/
def delta (η : k[X]) : ℤ := η.natDegree

omit [CharZero k] in
theorem implicitDeriv_apply (η q : k[X]) :
    (𝒟 η) q = Differential.mapCoeffs q + η * derivative q := by
  simp [Differential.implicitDeriv, smul_eq_mul]

omit [CharZero k] in
theorem natDegree_mapCoeffs_le (q : k[X]) : (Differential.mapCoeffs q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [Differential.coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hi, map_zero]

omit [CharZero k] in
theorem implicitDeriv_of_isDdt {η : k[X]} (h : IsDdt η) (q : k[X]) : (𝒟 η) q = derivative q := by
  rw [implicitDeriv_apply, h.1, one_mul]
  have : Differential.mapCoeffs q = 0 := by
    ext i; rw [Differential.coeff_mapCoeffs, h.2, coeff_zero]
  rw [this, zero_add]

/-- **Lemma 6.5.1(i)**: on NoCancel1's domain, `deg(Dq + bq) = deg b + deg q` with leading
coefficient `lc b · lc q`. -/
theorem lead_noCancel1 {η b q : k[X]} (hb : b ≠ 0) (hq : q ≠ 0)
    (hdom : IsDdt η ∨ (b.natDegree : ℤ) > max 0 (delta η - 1)) :
    ((𝒟 η) q + b * q).natDegree = b.natDegree + q.natDegree ∧
      ((𝒟 η) q + b * q).leadingCoeff = b.leadingCoeff * q.leadingCoeff := by
  have hbq : (b * q).natDegree = b.natDegree + q.natDegree := natDegree_mul hb hq
  by_cases hD : (𝒟 η) q = 0
  · rw [hD, zero_add, hbq, leadingCoeff_mul]; exact ⟨rfl, rfl⟩
  have hlt : ((𝒟 η) q).natDegree < (b * q).natDegree := by
    rw [hbq]
    rcases hdom with hd | hd
    · rw [implicitDeriv_of_isDdt hd] at hD ⊢
      have hq1 : q.natDegree ≠ 0 := derivative_ne_zero.mp hD
      have := natDegree_derivative_le q
      omega
    · have h0 : 0 < b.natDegree := by have := le_max_left 0 (delta η - 1); omega
      have hδ : (η.natDegree : ℤ) - 1 < b.natDegree := by
        have := le_max_right (0 : ℤ) (delta η - 1)
        simp only [delta] at this hd
        omega
      rw [implicitDeriv_apply]
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (natDegree_mapCoeffs_le q).trans_lt (by omega)
      · by_cases hq' : derivative q = 0
        · rw [hq', mul_zero, natDegree_zero]; omega
        · have h1 := natDegree_mul_le (p := η) (q := derivative q)
          have h2 := natDegree_derivative_le q
          have h3 : q.natDegree ≠ 0 := derivative_ne_zero.mp hq'
          omega
  have hdeg : ((𝒟 η) q).degree < (b * q).degree := by
    by_cases h0 : (b * q).natDegree = 0
    · omega
    exact degree_lt_degree hlt
  rw [natDegree_add_eq_right_of_natDegree_lt hlt, hbq, leadingCoeff_add_of_degree_lt hdeg,
    leadingCoeff_mul]
  exact ⟨rfl, rfl⟩

/-! ## PolyRischDENoCancel1 (p.208) -/

open Classical in
/-- PolyRischDENoCancel1 (p.208): `none` is "no solution of degree `≤ n`". -/
noncomputable def noCancel1 (η b c : k[X]) (n : ℤ) : Option k[X] :=
  if c = 0 then some 0
  else if h : n < 0 ∨ (c.natDegree : ℤ) - b.natDegree < 0 ∨ (c.natDegree : ℤ) - b.natDegree > n then
    none
  else
    let m : ℤ := (c.natDegree : ℤ) - b.natDegree
    let p := C (c.leadingCoeff / b.leadingCoeff) * X ^ m.toNat
    (noCancel1 η b (c - (𝒟 η) p - b * p) (m - 1)).map (· + p)
termination_by (n + 1).toNat
decreasing_by
  push Not at h
  omega

/-- **PolyRischDENoCancel1 is correct** on its domain (p.208; Lemma 6.5.1(i)): a returned `q` solves
`Dq + bq = c` with `deg q ≤ n`, and `none` means there is no such solution. The bound is
`n : ℤ` where Bronstein allows `+∞` (review 2, L-2): callers supply a finite bound. -/
theorem noCancel1_spec (η b c : k[X]) (n : ℤ) (hb : b ≠ 0)
    (hdom : IsDdt η ∨ (b.natDegree : ℤ) > max 0 (delta η - 1)) :
    (∀ q, noCancel1 η b c n = some q → (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧
      (𝒟 η) q + b * q = c) ∧
    (noCancel1 η b c n = none → ¬ PolyRdeSolvable η 1 b c n) := by
  suffices H : ∀ N : ℕ, ∀ (n : ℤ) (c : k[X]), (n + 1).toNat = N →
      (∀ q, noCancel1 η b c n = some q → (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧
        (𝒟 η) q + b * q = c) ∧
      (noCancel1 η b c n = none → ¬ PolyRdeSolvable η 1 b c n) from H _ n c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro n c hN
  rw [noCancel1]
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, and_true]
    rintro q rfl
    exact ⟨Or.inl rfl, by simp⟩
  -- any solution of degree `≤ n` has degree `deg c − deg b` and leading coefficient `lc c/lc b`
  have hsol : ∀ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) → (𝒟 η) q + b * q = c →
      q ≠ 0 ∧ (q.natDegree : ℤ) = (c.natDegree : ℤ) - b.natDegree ∧ (q.natDegree : ℤ) ≤ n ∧
        q.leadingCoeff = c.leadingCoeff / b.leadingCoeff := by
    intro q hqn hq
    have hq0 : q ≠ 0 := by rintro rfl; apply hc; rw [← hq]; simp
    obtain ⟨hd, hl⟩ := lead_noCancel1 hb hq0 hdom
    rw [hq] at hd hl
    refine ⟨hq0, by omega, hqn.resolve_left hq0, ?_⟩
    rw [hl, mul_div_cancel_left₀ _ (leadingCoeff_ne_zero.mpr hb)]
  by_cases h : n < 0 ∨ (c.natDegree : ℤ) - b.natDegree < 0 ∨ (c.natDegree : ℤ) - b.natDegree > n
  · simp only [hc, ↓reduceIte, h, ↓reduceDIte, reduceCtorEq, IsEmpty.forall_iff, implies_true,
      true_and]
    rintro - ⟨q, hqn, hq⟩
    rw [one_mul] at hq
    obtain ⟨-, h1, h2, -⟩ := hsol q hqn hq
    omega
  simp only [hc, ↓reduceIte, h, ↓reduceDIte]
  push Not at h
  set m : ℤ := (c.natDegree : ℤ) - b.natDegree with hm
  set p : k[X] := C (c.leadingCoeff / b.leadingCoeff) * X ^ m.toNat with hp
  have hlc : c.leadingCoeff / b.leadingCoeff ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr hc) (leadingCoeff_ne_zero.mpr hb)
  have hpdeg : p.natDegree = m.toNat := by rw [hp, natDegree_C_mul_X_pow _ _ hlc]
  have hp0 : p ≠ 0 := by rw [hp]; exact mul_ne_zero (C_ne_zero.mpr hlc) (pow_ne_zero _ X_ne_zero)
  obtain ⟨ih1, ih2⟩ := IH _ (by omega) (m - 1) (c - (𝒟 η) p - b * p) rfl
  constructor
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨hq'n, hq'e⟩ := ih1 q' hq'
    refine ⟨Or.inr ?_, ?_⟩
    · rcases hq'n with rfl | hq'n
      · rw [zero_add, hpdeg]; omega
      · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hpdeg]; omega), hpdeg]; omega
    · rw [map_add]; linear_combination hq'e
  · intro hnone ⟨q, hqn, hq⟩
    rw [one_mul] at hq
    obtain ⟨hq0, hqd, -, hql⟩ := hsol q hqn hq
    apply ih2 (Option.map_eq_none_iff.mp hnone)
    refine ⟨q - p, ?_, by rw [one_mul, map_sub, ← hq]; ring⟩
    by_cases hqp : q - p = 0
    · exact Or.inl hqp
    · right
      have hdp : q.degree = p.degree := by
        rw [degree_eq_natDegree hq0, degree_eq_natDegree hp0, hpdeg]; congr 1; omega
      have hlt := degree_sub_lt_left hdp hq0 (by rw [hql, hp, leadingCoeff_C_mul_X_pow])
      rw [degree_eq_natDegree hqp, degree_eq_natDegree hq0] at hlt
      have h3 : (q - p).natDegree < q.natDegree := by exact_mod_cast hlt
      omega

end Risch.Rde
