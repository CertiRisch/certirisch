import Risch.B1.Integrate

/-!
# B1 (ADR 0007, signed off 2026-11-07): D3a, the ℚ-system, its stage lemmas, and S2

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- `Π ℓᵢ^{eᵢ}`. -/
def logProd {n : ℕ} (ls : List (ℤ × Lvl n)) : Lvl n := (ls.map fun p => p.2 ^ p.1).prod

/-- The common denominator of a list of rationals. -/
def denList (qs : List ℚ) : ℕ := qs.foldr (fun q acc => Nat.lcm q.den acc) 1

/-- `Σ qᵢ·Dℓᵢ/ℓᵢ` over a list of rational logs. -/
def sumLogs {n : ℕ} (T : Tower n) (ls : List (ℚ × Lvl n)) : Lvl n :=
  (ls.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

theorem radical_of_sumLogs {n : ℕ} (T : Tower n) :
    ∀ ls : List (ℚ × Lvl n), (∀ p ∈ ls, p.2 ≠ 0) →
      ∃ (N : ℤ) (u : Lvl n), N ≠ 0 ∧ u ≠ 0 ∧ (N : Lvl n) * sumLogs T ls = T.D u / u
  | [], _ => ⟨1, 1, one_ne_zero, one_ne_zero, by
      simp [sumLogs, show T.D (1 : Lvl n) = 0 from T.D.map_one_eq_zero]⟩
  | p :: ls, h => by
    letI : Differential (Lvl n) := ⟨T.D⟩
    obtain ⟨N, u, hN, hu, hNu⟩ := radical_of_sumLogs T ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.2 ≠ 0 := h p List.mem_cons_self
    have hden : (p.1.den : ℤ) ≠ 0 := by exact_mod_cast p.1.den_nz
    refine ⟨N * p.1.den, p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ), mul_ne_zero hN hden,
      mul_ne_zero (zpow_ne_zero _ hp) (zpow_ne_zero _ hu), ?_⟩
    have hlog : ∀ (a : Lvl n) (k : ℤ), a ≠ 0 →
        T.D (a ^ k) / a ^ k = (k : Lvl n) * (T.D a / a) := by
      intro a k ha
      show Differential.logDeriv (a ^ k) = (k : Lvl n) * Differential.logDeriv a
      rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
      · rw [zpow_natCast, Differential.logDeriv_pow]; push_cast; ring
      · rw [zpow_neg, zpow_natCast, Risch.Exp.OracleSpec.logDeriv_inv', Differential.logDeriv_pow]
        push_cast; ring
    have hmul : T.D (p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ)) /
        (p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ)) =
        T.D (p.2 ^ (p.1.num * N)) / p.2 ^ (p.1.num * N) +
          T.D (u ^ (p.1.den : ℤ)) / u ^ (p.1.den : ℤ) :=
      Differential.logDeriv_mul _ _ (zpow_ne_zero _ hp) (zpow_ne_zero _ hu)
    rw [hmul, hlog _ _ hp, hlog _ _ hu, ← hNu]
    simp only [sumLogs, List.map_cons, List.sum_cons]
    have hq : (p.1 : Lvl n) = (p.1.num : Lvl n) / (p.1.den : Lvl n) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hd : (p.1.den : Lvl n) ≠ 0 := by exact_mod_cast p.1.den_nz
    rw [hq]
    push_cast
    field_simp

theorem sumLogs_append {n : ℕ} (T : Tower n) (a b : List (ℚ × Lvl n)) :
    sumLogs T (a ++ b) = sumLogs T a + sumLogs T b := by
  simp [sumLogs, List.map_append, List.sum_append]

theorem sumLogs_scale {n : ℕ} (T : Tower n) (c : ℚ) (a : List (ℚ × Lvl n)) :
    sumLogs T (a.map fun p => (c * p.1, p.2)) = (c : Lvl n) * sumLogs T a := by
  induction a with
  | nil => simp [sumLogs]
  | cons p a ih =>
    simp only [sumLogs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- **A solution gives a solution of the ℚ-system** (S1). -/
theorem b1_system {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (η α vη vα : Lvl n)
    (Lη Lα : List (ℚ × Lvl n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogs T Lη) (hα : α = T.D vα + sumLogs T Lα)
    (m : ℤ) (z : Lvl n) (hz : z ≠ 0) (hsol : α = (m : Lvl n) * η + T.D z / z) :
    ∃ (r : Fin n → ℚ) (q : ℚ), vα - (m : Lvl n) * vη + combQ r T.theta = (q : Lvl n) := by
  let ls : List (ℚ × Lvl n) :=
    [((1 : ℚ), z)] ++ Lα.map (fun p => ((-1 : ℚ) * p.1, p.2)) ++ Lη.map (fun p => ((m : ℚ) * p.1, p.2))
  have hls : ∀ p ∈ ls, p.2 ≠ 0 := by
    intro p hp
    simp only [ls, List.mem_append, List.mem_singleton, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hz
    · exact hLα q hq
    · exact hLη q hq
  obtain ⟨N, u, hN, hu, hNu⟩ := radical_of_sumLogs T ls hls
  refine structure_radical T hT N hN _ u ?_
  rw [← hNu]
  congr 1
  have hD : T.D (vα - (m : Lvl n) * vη) = T.D vα - (m : Lvl n) * T.D vη := by
    letI : Differential (Lvl n) := ⟨T.D⟩
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show T.D ((m : ℤ) : Lvl n) = 0 by rw [← Rat.cast_intCast]; exact Run.deriv_ratCast (L := Lvl n) _,
      MulZeroClass.mul_zero, add_zero]
  rw [hD, sumLogs_append, sumLogs_append, sumLogs_scale, sumLogs_scale]
  simp only [sumLogs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have : T.D vα = α - sumLogs T Lα := by rw [hα]; ring
  have h2 : T.D vη = η - sumLogs T Lη := by rw [hη]; ring
  rw [this, h2, hsol]
  simp only [sumLogs]
  push_cast
  ring

/-- `D` of a ℚ-combination of the `θᵢ` is a ℚ-combination of log-derivatives of the `ρᵢ`. -/
theorem D_combQ_theta_eq_sumLogs {n : ℕ} (T : Tower n) (r : Fin n → ℚ) :
    T.D (combQ r T.theta) = sumLogs T (List.ofFn fun i => (r i, T.rad i)) := by
  rw [D_combQ]
  simp only [combQ, sumLogs, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tower.D_theta, (Tower.rad_spec T i).2, mul_div_assoc, div_self (Tower.rad_spec T i).1, mul_one]

/-- **The system's `m` is unique** when `η` is not the log-derivative of a radical. -/
theorem b1_m_unique {n : ℕ} (T : Tower n) (η vη : Lvl n) (Lη : List (ℚ × Lvl n))
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hη : η = T.D vη + sumLogs T Lη)
    (hηr : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (vα : Lvl n) (m₁ m₂ : ℚ) (r₁ r₂ : Fin n → ℚ) (q₁ q₂ : ℚ)
    (h₁ : vα - (m₁ : Lvl n) * vη + combQ r₁ T.theta = (q₁ : Lvl n))
    (h₂ : vα - (m₂ : Lvl n) * vη + combQ r₂ T.theta = (q₂ : Lvl n)) : m₁ = m₂ := by
  by_contra hne
  apply hηr
  have hd : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  -- `(m₂ − m₁)·vη = combQ (r₂ − r₁) θ + (q₁ − q₂)`, so `vη = combQ s θ + const`
  let s : Fin n → ℚ := fun i => (r₂ i - r₁ i) / (m₂ - m₁)
  have hv : (m₂ - m₁ : ℚ) • vη = combQ (fun i => r₂ i - r₁ i) T.theta + ((q₁ - q₂ : ℚ) : Lvl n) := by
    have : ((m₂ - m₁ : ℚ) : Lvl n) * vη =
        (combQ r₂ T.theta - combQ r₁ T.theta) + ((q₁ - q₂ : ℚ) : Lvl n) := by
      push_cast; linear_combination h₁ - h₂
    rw [Rat.smul_def, this]
    congr 1
    simp only [combQ]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hDv : T.D vη = combQ s (fun i => T.D (T.theta i)) := by
    letI : Differential (Lvl n) := ⟨T.D⟩
    have hc : ((m₂ - m₁ : ℚ) : Lvl n) ≠ 0 := by exact_mod_cast hd
    have := congrArg T.D hv
    rw [Rat.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show T.D (((m₂ - m₁ : ℚ)) : Lvl n) = 0 from Run.deriv_ratCast (L := Lvl n) _, MulZeroClass.mul_zero,
      add_zero, map_add, show T.D (((q₁ - q₂ : ℚ)) : Lvl n) = 0 from Run.deriv_ratCast (L := Lvl n) _,
      add_zero, D_combQ] at this
    rw [show T.D vη = ((m₂ - m₁ : ℚ) : Lvl n)⁻¹ * (((m₂ - m₁ : ℚ) : Lvl n) * T.D vη) by
      field_simp, this]
    simp only [combQ, s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; field_simp
  have hη' : η = sumLogs T (List.ofFn fun i => (s i, T.rad i) ) + sumLogs T Lη := by
    rw [hη, hDv, ← D_combQ, D_combQ_theta_eq_sumLogs]
  obtain ⟨N, u, hN, hu, hNu⟩ := radical_of_sumLogs T ((List.ofFn fun i => (s i, T.rad i)) ++ Lη)
    (by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact (Tower.rad_spec T i).1
      · exact hLη p hp)
  exact ⟨N, u, hN, hu, by rw [hη', ← sumLogs_append]; exact hNu⟩

/-- The B1 family `(v_η, θ₁, …, θₙ, 1)`, split. -/
theorem combQ_cons_snoc {n : ℕ} (c : Fin (n + 2) → ℚ) (a : Lvl n) (g : Fin n → Lvl n) :
    combQ c (Fin.cons a (Fin.snoc g 1) : Fin (n + 2) → Lvl n) =
      (c 0 : Lvl n) * a + combQ (fun i => c i.castSucc.succ) g + (c (Fin.last _) : Lvl n) := by
  unfold combQ
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← Fin.succ_last]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  ring

/-- **No, by an inconsistent system.** -/
theorem b1_no_of_spanQ_none {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (η α vη vα : Lvl n)
    (Lη Lα : List (ℚ × Lvl n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogs T Lη) (hα : α = T.D vα + sumLogs T Lα)
    (h : spanQ (Fin.cons vη (Fin.snoc T.theta 1) : Fin (n + 2) → Lvl n) vα = none) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m, z, hz, hsol⟩
  obtain ⟨r, q, hrq⟩ := b1_system T hT η α vη vα Lη Lα hLη hLα hη hα m z hz hsol
  apply (spanQ_spec _ vα).2 h (Fin.cons (m : ℚ) (Fin.snoc (-r) q))
  rw [combQ_cons_snoc]
  have hl : (Fin.cons (m : ℚ) (Fin.snoc (-r) q) : Fin (n + 2) → ℚ) (Fin.last (n + 1)) = q := by
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hr : combQ (fun i => (Fin.cons (m : ℚ) (Fin.snoc (-r) q) : Fin (n + 2) → ℚ) i.castSucc.succ)
      T.theta = -combQ r T.theta := by
    simp only [Fin.cons_succ, Fin.snoc_castSucc]; exact combQ_neg r T.theta
  rw [hl, hr, Fin.cons_zero]
  push_cast
  linear_combination -hrq

/-- **No, by a non-integer `m`.** Any solution of the system has the unique `m`, which a solution of
the question makes an integer. -/
theorem b1_no_of_m_not_int {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (η α vη vα : Lvl n)
    (Lη Lα : List (ℚ × Lvl n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogs T Lη) (hα : α = T.D vα + sumLogs T Lα)
    (hηr : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (c : Fin (n + 2) → ℚ)
    (hc : combQ c (Fin.cons vη (Fin.snoc T.theta 1) : Fin (n + 2) → Lvl n) = vα)
    (hm : (c 0).den ≠ 1) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m, z, hz, hsol⟩
  obtain ⟨r, q, hrq⟩ := b1_system T hT η α vη vα Lη Lα hLη hLα hη hα m z hz hsol
  have h2 : vα - ((c 0 : ℚ) : Lvl n) * vη + combQ (fun i => -c i.castSucc.succ) T.theta =
      ((c (Fin.last _) : ℚ) : Lvl n) := by
    rw [← hc, combQ_cons_snoc, show (fun i => -c i.castSucc.succ) = -(fun i : Fin n => c i.castSucc.succ)
      from rfl, combQ_neg]
    ring
  have := b1_m_unique T η vη Lη hLη hη hηr vα (m : ℚ) (c 0) r _ q _ (by push_cast; exact hrq) h2
  exact hm (by rw [← this]; rfl)

/-- **D3a. The ℚ-system** (step 2): from root-sum-free certificates of `η` and `α`, solve
`v_α = m·v_η + Σ rᵢθᵢ + q` over `ℚ` (`spanQ` on `(v_η, θ₁, …, θⱼ, 1)`). `none`: no solution or
`m ∉ ℤ` (answer **no**); `some (m, N, u)`: the root-extraction target, `N·(α − m·η) = Du/u`. -/
def b1Target {j : ℕ} (T : Tower j) {η α : Lvl j} (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α) :
    Option (ℤ × ℕ × Lvl j) :=
  let fam : Fin (j + 2) → Lvl j := Fin.cons cη.v (Fin.snoc T.theta 1)
  match spanQ fam cα.v with
  | none => none
  | some c =>
    let m : ℚ := c 0
    if m.den ≠ 1 then none else
    let r : Fin j → ℚ := fun i => c i.castSucc.succ
    let N : ℕ := denList ((List.ofFn r) ++ cα.logs.map (·.1) ++ cη.logs.map (fun p => m * p.1))
    let e : ℚ → ℤ := fun q => ((N : ℚ) * q).num
    some (m.num, N, logProd ((List.ofFn fun i => (e (r i), T.rad i)) ++
      cα.logs.map (fun p => (e p.1, p.2)) ++ cη.logs.map (fun p => (e (-(m * p.1)), p.2))))

theorem cert_eq {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    (h : checkTowerIntegral T f c = true) (hr : c.roots = []) :
    (∀ p ∈ c.logs, p.2 ≠ 0) ∧ f = T.D c.v + sumLogs T c.logs := by
  unfold checkTowerIntegral at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  refine ⟨fun p hp => ((h1 p hp)).2, ?_⟩
  rw [hr] at h3; simpa [sumLogs] using h3

/-- **S2. `b1Target`'s `none` is a correct no** (from `b1_no_of_spanQ_none`, `b1_no_of_m_not_int`),
on root-sum-free certificates. **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1Target T cη cα = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  obtain ⟨hLη, hη⟩ := cert_eq hcη hrη
  obtain ⟨hLα, hα⟩ := cert_eq hcα hrα
  cases hs : spanQ (Fin.cons cη.v (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) cα.v with
  | none =>
    exact b1_no_of_spanQ_none T hreg η α cη.v cα.v cη.logs cα.logs hLη hLα hη hα hs
  | some c =>
    have hm : (c 0).den ≠ 1 := by
      intro hm
      simp only [b1Target, hs, hm, ne_eq, not_true_eq_false, if_false] at h
      exact absurd h (by simp)
    exact b1_no_of_m_not_int T hreg η α cη.v cα.v cη.logs cα.logs hLη hLα hη hα hηr c
      ((spanQ_spec _ _).1 c hs) hm

end Risch.B1
