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


/-! ## PolyRischDENoCancel2 (p.209) -/

/-- **Lemma 6.5.1(ii)**: on NoCancel2's domain, for `deg q > 0`, the leading monomial of `Dq + bq`
is `deg(q)·λ·lc(q)·t^{deg q + δ − 1}` (`λ = lc(Dt)`). -/
theorem lead_noCancel2 {η b q : k[X]} (hq : 0 < q.natDegree)
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η)) :
    ((𝒟 η) q + b * q).natDegree = q.natDegree + η.natDegree - 1 ∧
      ((𝒟 η) q + b * q).leadingCoeff = q.natDegree * η.leadingCoeff * q.leadingCoeff := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hd0 : derivative q ≠ 0 := derivative_ne_zero.mpr (by omega)
  obtain ⟨hb, hD⟩ := hdom
  rcases hD with hD | hD
  · -- `D = d/dt`: `δ = 0`, so `b = 0`
    have hb0 : b = 0 := by
      rcases hb with hb | hb
      · exact hb
      · exfalso; simp only [delta, hD.1, natDegree_one] at hb; omega
    rw [hb0, zero_mul, add_zero, implicitDeriv_of_isDdt hD, hD.1, natDegree_one, leadingCoeff_one,
      natDegree_derivative, leadingCoeff_derivative]
    exact ⟨by omega, by ring⟩
  · have hη : η ≠ 0 := by rintro rfl; simp [delta] at hD
    have hT : (η * derivative q).natDegree = η.natDegree + (q.natDegree - 1) := by
      rw [natDegree_mul hη hd0, natDegree_derivative]
    have hR : (Differential.mapCoeffs q + b * q).natDegree < (η * derivative q).natDegree := by
      rw [hT]
      refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · have := natDegree_mapCoeffs_le q; simp only [delta] at hD; omega
      · rcases hb with rfl | hb
        · rw [zero_mul, natDegree_zero]; simp only [delta] at hD; omega
        · have := natDegree_mul_le (p := b) (q := q); simp only [delta] at hb; omega
    have e : (𝒟 η) q + b * q = η * derivative q + (Differential.mapCoeffs q + b * q) := by
      rw [implicitDeriv_apply]; ring
    have hdeg : (Differential.mapCoeffs q + b * q).degree < (η * derivative q).degree := by
      by_cases h0 : (η * derivative q).natDegree = 0
      · omega
      exact degree_lt_degree hR
    rw [e, natDegree_add_eq_left_of_natDegree_lt hR, hT, leadingCoeff_add_of_degree_lt' hdeg,
      leadingCoeff_mul, leadingCoeff_derivative]
    exact ⟨by omega, by ring⟩

/-- PolyRischDENoCancel2's outputs: "no", a solution, or a hand-back `(h, b₀, c₀)` to `k`. -/
inductive NoCancel2Out (k : Type*) [Field k] where
  | no
  | sol (q : k[X])
  | handBack (h : k[X]) (b₀ c₀ : k)

open Classical in
/-- PolyRischDENoCancel2 (p.209) with the accumulated part `acc` of the solution. **Departures**
(both for `δ ≥ 2` only): every `m ≤ 0` goes to the degree-0 branch, and a constant remainder
with `b = 0` is handed back (see the module docstring). -/
noncomputable def noCancel2Aux (η b c : k[X]) (n : ℤ) (acc : k[X]) : NoCancel2Out k :=
  if c = 0 then .sol acc
  else if hn : n < 0 then .no
  else
    let m : ℤ := if n = 0 then 0 else (c.natDegree : ℤ) - delta η + 1
    if hmn : m > n then .no
    else if hm : 0 < m then
      let p := C (c.leadingCoeff / ((m : k) * η.leadingCoeff)) * X ^ m.toNat
      noCancel2Aux η b (c - (𝒟 η) p - b * p) (m - 1) (acc + p)
    else if c.natDegree = 0 ∧ (b = 0 ∨ b.natDegree = 0) then .handBack acc (b.coeff 0) (c.coeff 0)
    else if b ≠ 0 ∧ b.natDegree = c.natDegree then
      let p := C (c.leadingCoeff / b.leadingCoeff)
      noCancel2Aux η b (c - (𝒟 η) p - b * p) (-1) (acc + p)
    else .no
termination_by (n + 1).toNat
decreasing_by
  · omega
  · omega

/-- PolyRischDENoCancel2 (p.209). -/
noncomputable def noCancel2 (η b c : k[X]) (n : ℤ) : NoCancel2Out k := noCancel2Aux η b c n 0


/-- The `λ = lc(Dt)` of NoCancel2's domain is nonzero. -/
theorem leadingCoeff_ne_zero_of_dom {η b : k[X]}
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η)) :
    η.leadingCoeff ≠ 0 := by
  rcases hdom.2 with h | h
  · rw [h.1, leadingCoeff_one]; exact one_ne_zero
  · refine leadingCoeff_ne_zero.mpr ?_
    rintro rfl; simp [delta] at h

omit [CharZero k] in
/-- On NoCancel2's domain, a degree-0 solution `q = y` gives `c = y′ + b·y`; then
`deg c − δ + 1 ≤ 0` (or `c = 0`). -/
theorem const_sol_deg {η b c : k[X]} (y : k)
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η))
    (hc : c ≠ 0) (hq : (𝒟 η) (C y) + b * C y = c) :
    (c.natDegree : ℤ) - delta η + 1 ≤ 0 := by
  rw [Differential.implicitDeriv_C] at hq
  have hle : c.natDegree ≤ max 0 b.natDegree := by
    rw [← hq]
    refine (natDegree_add_le _ _).trans (max_le_max (by rw [natDegree_C]) ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero])
  rcases hdom with ⟨hb, hD | hD⟩
  · exfalso
    have hb0 : b = 0 := by
      rcases hb with hb | hb
      · exact hb
      · exfalso; simp only [delta, hD.1, natDegree_one] at hb; omega
    rw [hb0, zero_mul, add_zero, hD.2, C_0] at hq
    exact hc hq.symm
  · rcases hb with rfl | hb
    · simp only [natDegree_zero, max_self, nonpos_iff_eq_zero] at hle
      omega
    · omega

theorem noCancel2Aux_spec (η b : k[X])
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η)) :
    ∀ (n : ℤ) (c acc : k[X]), match noCancel2Aux η b c n acc with
    | .no => ¬ PolyRdeSolvable η 1 b c n
    | .sol q => ∃ q₀, q = acc + q₀ ∧ (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) ∧ (𝒟 η) q₀ + b * q₀ = c
    | .handBack h b₀ c₀ => ∀ q₀ : k[X], (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) →
        (𝒟 η) q₀ + b * q₀ = c → ∃ y : k, acc + q₀ - h = C y ∧ y′ + b₀ * y = c₀ := by
  suffices H : ∀ N : ℕ, ∀ (n : ℤ) (c acc : k[X]), (n + 1).toNat = N →
      match noCancel2Aux η b c n acc with
      | .no => ¬ PolyRdeSolvable η 1 b c n
      | .sol q => ∃ q₀, q = acc + q₀ ∧ (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) ∧
          (𝒟 η) q₀ + b * q₀ = c
      | .handBack h b₀ c₀ => ∀ q₀ : k[X], (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) →
          (𝒟 η) q₀ + b * q₀ = c → ∃ y : k, acc + q₀ - h = C y ∧ y′ + b₀ * y = c₀ from
    fun n c acc => H _ n c acc rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro n c acc hN
  have hlam := leadingCoeff_ne_zero_of_dom hdom
  rw [noCancel2Aux]
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    exact ⟨0, by rw [add_zero], Or.inl rfl, by simp⟩
  simp only [hc, ↓reduceIte]
  -- a nonzero solution of positive degree has degree `deg c − δ + 1` and a known leading term
  have hpos : ∀ q₀ : k[X], 0 < q₀.natDegree → (𝒟 η) q₀ + b * q₀ = c →
      (q₀.natDegree : ℤ) = (c.natDegree : ℤ) - delta η + 1 ∧
        q₀.leadingCoeff = c.leadingCoeff / ((q₀.natDegree : k) * η.leadingCoeff) := by
    intro q₀ hq hq₀
    obtain ⟨h1, h2⟩ := lead_noCancel2 hq hdom
    rw [hq₀] at h1 h2
    refine ⟨by simp only [delta]; omega, ?_⟩
    rw [h2]
    have : (q₀.natDegree : k) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  by_cases hn : n < 0
  · simp only [hn, ↓reduceDIte]
    rintro ⟨q₀, hqn, hq₀⟩
    rcases hqn with rfl | hqn
    · apply hc; rw [← hq₀]; simp
    · omega
  simp only [hn, ↓reduceDIte]
  push Not at hn
  set m : ℤ := if n = 0 then 0 else (c.natDegree : ℤ) - delta η + 1 with hm
  -- a solution of degree `≤ n` has degree `0`, or degree `m > 0`
  have hdq : ∀ q₀ : k[X], (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) → (𝒟 η) q₀ + b * q₀ = c →
      q₀ ≠ 0 ∧ (q₀.natDegree = 0 ∨ (0 < q₀.natDegree ∧ (q₀.natDegree : ℤ) = m ∧ m ≤ n)) := by
    intro q₀ hqn hq₀
    have hq0 : q₀ ≠ 0 := by rintro rfl; apply hc; rw [← hq₀]; simp
    refine ⟨hq0, ?_⟩
    by_cases hz : q₀.natDegree = 0
    · exact Or.inl hz
    right
    have hq' := hqn.resolve_left hq0
    obtain ⟨h1, -⟩ := hpos q₀ (Nat.pos_of_ne_zero hz) hq₀
    have hn0 : n ≠ 0 := by omega
    refine ⟨Nat.pos_of_ne_zero hz, ?_, ?_⟩ <;> simp only [hm, hn0, ↓reduceIte] <;> omega
  by_cases hmn : m > n
  · simp only [hmn, ↓reduceDIte]
    rintro ⟨q₀, hqn, hq₀⟩
    rw [one_mul] at hq₀
    obtain ⟨hq0, hz | ⟨-, -, hmn'⟩⟩ := hdq q₀ hqn hq₀
    · rw [eq_C_of_natDegree_eq_zero hz] at hq₀
      have := const_sol_deg _ hdom hc hq₀
      by_cases hn0 : n = 0
      · simp only [hm, hn0, ↓reduceIte] at hmn; omega
      · simp only [hm, hn0, ↓reduceIte] at hmn; omega
    · omega
  simp only [hmn, ↓reduceDIte]
  push Not at hmn
  by_cases hm0 : 0 < m
  · -- the leading-term step
    simp only [hm0, ↓reduceDIte]
    set p : k[X] := C (c.leadingCoeff / ((m : k) * η.leadingCoeff)) * X ^ m.toNat with hp
    have hmk : (m : k) ≠ 0 := by exact_mod_cast hm0.ne'
    have hlc : c.leadingCoeff / ((m : k) * η.leadingCoeff) ≠ 0 :=
      div_ne_zero (leadingCoeff_ne_zero.mpr hc) (mul_ne_zero hmk hlam)
    have hpdeg : p.natDegree = m.toNat := by rw [hp, natDegree_C_mul_X_pow _ _ hlc]
    have hp0 : p ≠ 0 := by
      rw [hp]; exact mul_ne_zero (C_ne_zero.mpr hlc) (pow_ne_zero _ X_ne_zero)
    have ih := IH _ (by omega) (m - 1) (c - (𝒟 η) p - b * p) (acc + p) rfl
    -- a current solution minus `p` solves the next problem
    have hstep : ∀ q₀ : k[X], (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) → (𝒟 η) q₀ + b * q₀ = c →
        (q₀ - p = 0 ∨ ((q₀ - p).natDegree : ℤ) ≤ m - 1) ∧
          (𝒟 η) (q₀ - p) + b * (q₀ - p) = c - (𝒟 η) p - b * p := by
      intro q₀ hqn hq₀
      refine ⟨?_, by rw [map_sub, ← hq₀]; ring⟩
      obtain ⟨hq0, hz | ⟨hpos', hqm, -⟩⟩ := hdq q₀ hqn hq₀
      · exfalso
        rw [eq_C_of_natDegree_eq_zero hz] at hq₀
        have := const_sol_deg _ hdom hc hq₀
        have hn0 : n ≠ 0 := by intro h0; simp only [hm, h0, ↓reduceIte] at hm0; omega
        simp only [hm, hn0, ↓reduceIte] at hm0; omega
      · by_cases hqp : q₀ - p = 0
        · exact Or.inl hqp
        · right
          obtain ⟨-, hl⟩ := hpos q₀ hpos' hq₀
          have hdp : q₀.degree = p.degree := by
            rw [degree_eq_natDegree hq0, degree_eq_natDegree hp0, hpdeg]; congr 1; omega
          have hlc' : q₀.leadingCoeff = p.leadingCoeff := by
            rw [hl, hp, leadingCoeff_C_mul_X_pow]
            congr 2
            exact_mod_cast hqm
          have hlt := degree_sub_lt_left hdp hq0 hlc'
          rw [degree_eq_natDegree hqp, degree_eq_natDegree hq0] at hlt
          have h3 : (q₀ - p).natDegree < q₀.natDegree := by exact_mod_cast hlt
          omega
    revert ih
    cases noCancel2Aux η b (c - (𝒟 η) p - b * p) (m - 1) (acc + p) with
    | no =>
      intro ih ⟨q₀, hqn, hq₀⟩
      rw [one_mul] at hq₀
      obtain ⟨h1, h2⟩ := hstep q₀ hqn hq₀
      exact ih ⟨q₀ - p, h1, by rw [one_mul]; exact h2⟩
    | sol q =>
      rintro ⟨q₁, rfl, hq₁n, hq₁⟩
      refine ⟨p + q₁, by ring, Or.inr ?_, by rw [map_add]; linear_combination hq₁⟩
      rcases hq₁n with rfl | hq₁n
      · rw [add_zero, hpdeg]; omega
      · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hpdeg]; omega), hpdeg]; omega
    | handBack h b₀ c₀ =>
      intro ih q₀ hqn hq₀
      obtain ⟨h1, h2⟩ := hstep q₀ hqn hq₀
      obtain ⟨y, hy, hy'⟩ := ih (q₀ - p) h1 h2
      exact ⟨y, by rw [← hy]; ring, hy'⟩
  simp only [hm0, ↓reduceDIte]
  push Not at hm0
  -- every solution is a constant `y` with `c = y′ + b·y`
  have hconst : ∀ q₀ : k[X], (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) → (𝒟 η) q₀ + b * q₀ = c →
      ∃ y : k, y ≠ 0 ∧ q₀ = C y ∧ c = C y′ + b * C y := by
    intro q₀ hqn hq₀
    obtain ⟨hq0, hz | ⟨hp', hqm, -⟩⟩ := hdq q₀ hqn hq₀
    · refine ⟨q₀.coeff 0, ?_, eq_C_of_natDegree_eq_zero hz, ?_⟩
      · intro h0; apply hq0; rw [eq_C_of_natDegree_eq_zero hz, h0, C_0]
      · rw [← hq₀]
        conv_lhs => rw [eq_C_of_natDegree_eq_zero hz]
        rw [Differential.implicitDeriv_C]
    · omega
  by_cases hk : c.natDegree = 0 ∧ (b = 0 ∨ b.natDegree = 0)
  · simp only [hk, and_self, ↓reduceIte]
    intro q₀ hqn hq₀
    obtain ⟨y, -, rfl, hcy⟩ := hconst q₀ hqn hq₀
    refine ⟨y, by ring, ?_⟩
    have := congrArg (fun r => r.coeff 0) hcy
    simp only [coeff_add, coeff_C_zero, coeff_mul_C] at this
    rw [this]
  simp only [hk, ↓reduceIte]
  by_cases hbc : b ≠ 0 ∧ b.natDegree = c.natDegree
  · simp only [hbc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    set p : k[X] := C (c.leadingCoeff / b.leadingCoeff) with hp
    have ih := IH _ (by omega) (-1) (c - (𝒟 η) p - b * p) (acc + p) rfl
    -- the only candidate is `y = lc c / lc b`
    have hstep : ∀ q₀ : k[X], (q₀ = 0 ∨ (q₀.natDegree : ℤ) ≤ n) → (𝒟 η) q₀ + b * q₀ = c →
        q₀ = p := by
      intro q₀ hqn hq₀
      obtain ⟨y, hy0, rfl, hcy⟩ := hconst q₀ hqn hq₀
      have hd : 0 < c.natDegree := by
        rcases Nat.eq_zero_or_pos c.natDegree with h0 | h0
        · exact absurd ⟨h0, Or.inr (hbc.2.trans h0)⟩ hk
        · exact h0
      have := congrArg (fun r => r.coeff c.natDegree) hcy
      simp only [coeff_add, coeff_C, hd.ne', ↓reduceIte, zero_add, coeff_mul_C] at this
      have h1 : c.leadingCoeff = b.leadingCoeff * y := by
        rw [leadingCoeff, this, ← hbc.2]; rfl
      rw [hp, h1]
      congr 1
      field_simp [leadingCoeff_ne_zero.mpr hbc.1]
    revert ih
    cases noCancel2Aux η b (c - (𝒟 η) p - b * p) (-1) (acc + p) with
    | no =>
      intro ih ⟨q₀, hqn, hq₀⟩
      rw [one_mul] at hq₀
      have := hstep q₀ hqn hq₀
      subst this
      exact ih ⟨0, Or.inl rfl, by rw [← hq₀]; simp⟩
    | sol q =>
      rintro ⟨q₁, rfl, hq₁n, hq₁⟩
      have hq₁0 : q₁ = 0 := by
        rcases hq₁n with h | h
        · exact h
        · omega
      subst hq₁0
      refine ⟨p, by ring, Or.inr (by rw [hp, natDegree_C]; omega), ?_⟩
      rw [map_zero, mul_zero, add_zero] at hq₁
      linear_combination hq₁
    | handBack h b₀ c₀ =>
      intro ih q₀ hqn hq₀
      have := hstep q₀ hqn hq₀
      subst this
      obtain ⟨y, hy, hy'⟩ := ih 0 (Or.inl rfl) (by rw [← hq₀]; simp)
      exact ⟨y, by rw [← hy]; ring, hy'⟩
  · simp only [hbc, ↓reduceIte]
    rintro ⟨q₀, hqn, hq₀⟩
    rw [one_mul] at hq₀
    obtain ⟨y, hy0, rfl, hcy⟩ := hconst q₀ hqn hq₀
    apply hk
    by_cases hb0 : b = 0
    · refine ⟨?_, Or.inl hb0⟩
      rw [hcy, hb0, zero_mul, add_zero, natDegree_C]
    · by_cases hbd : b.natDegree = 0
      · refine ⟨?_, Or.inr hbd⟩
        rw [hcy, eq_C_of_natDegree_eq_zero hbd, ← C_mul, ← C_add, natDegree_C]
      · exfalso
        apply hbc
        refine ⟨hb0, ?_⟩
        rw [hcy, natDegree_add_eq_right_of_natDegree_lt]
        · rw [natDegree_mul_C hy0]
        · rw [natDegree_C, natDegree_mul_C hy0]; omega

/-- **PolyRischDENoCancel2 is correct** on its domain (p.209, with the departures above). -/
theorem noCancel2_spec (η b c : k[X]) (n : ℤ)
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η)) :
    match noCancel2 η b c n with
    | .no => ¬ PolyRdeSolvable η 1 b c n
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 η) q + b * q = c
    | .handBack h b₀ c₀ => ∀ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) →
        (𝒟 η) q + b * q = c → ∃ y : k, q - h = C y ∧ y′ + b₀ * y = c₀ := by
  have H := noCancel2Aux_spec η b hdom n c 0
  unfold noCancel2
  revert H
  cases noCancel2Aux η b c n 0 with
  | no => exact id
  | sol q =>
    rintro ⟨q₀, rfl, h1, h2⟩
    rw [zero_add]; exact ⟨h1, h2⟩
  | handBack h b₀ c₀ =>
    intro H q hq hq'
    obtain ⟨y, hy, hy'⟩ := H q hq hq'
    exact ⟨y, by rw [← hy]; ring, hy'⟩

end Risch.Rde
