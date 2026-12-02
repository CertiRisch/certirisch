import Risch.StructureK.Statements
import Risch.Structure.CC.Tower

/-!
# ADR 0051 (S2b), stage S2b-E1: the B1 system over `K₀` (the spike's item 2, corrected; item 3)

B1 over `K₀` decides `α = m·η + Dz/z` (`m ∈ ℤ`, `z ≠ 0`) on a regular tower over `K` from the
integrals `η = D vη + Σ aₜ·Duₜ/uₜ` and `α = D vα + Σ bₖ·Dwₖ/wₖ` with **`K` coefficients**. With `γ` a
`ℚ`-basis of the coefficients' span, `γ 0 = 1`, and coordinates `co`, a solution is equivalent to
`r ∈ ℚ^{(s+1)×n}` with:
- **(A)** `D vα − m·D vη = Σ_l γ_l·Σᵢ r_{l,i}·wᵢ` (the derivative form: no constant offset);
- **(B)** for `l ≠ 0`, the `γ_l`-component of the log parts plus `Σᵢ r_{l,i}·wᵢ` vanishes. The
  non-rational components cancel **modulo the tower's `wᵢ`**, not separately: over
  `K(x)(eˣ)(e^{cx})`, `Dt₂/t₂ − c·Dt₁/t₁ = 0`;
- **(C)** the rational component plus `Σᵢ r_{0,i}·wᵢ` is `Dz/z`.

Necessity is `cc_tower` (ADR 0007) with a general `γ`, the pattern of K3 (`structure_radicalK`).
Sufficiency is algebra. `m` is unique where `η` is not a log-derivative radical, and `r` is unique
since the `wᵢ` are `ℚ`-independent on a regular tower (`w_linIndep`). No `ConstCoords` is assumed,
so the results hold over `FQ k`.

This is the spike's `~/scratch/adr51/b1k/SystemK.lean`; the lead's decision (R3), 2026-12-01.
-/

set_option linter.unusedSectionVars false

namespace Risch.S2b

open Risch Risch.Run Risch.StructureK
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- `cc_tower`'s `Algebra K (LvlK K n)` through `LvlK.cst n` (as in `CCBridgeK`; local)
attribute [local instance] StructureK.algK

/-- `Σ cᵢ·Dhᵢ/hᵢ` for `K`-coefficient logs. -/
def sumLogsK {n : ℕ} (T : TowerK K n) (ls : List (K × LvlK K n)) : LvlK K n :=
  (ls.map fun p => LvlK.cst n p.1 * (T.D p.2 / p.2)).sum

/-- `Σ qᵢ·Dhᵢ/hᵢ` for rational-coefficient logs. -/
def ratLogsK {n : ℕ} (T : TowerK K n) (ls : List (ℚ × LvlK K n)) : LvlK K n :=
  (ls.map fun p => (p.1 : LvlK K n) * (T.D p.2 / p.2)).sum

/-- The `l`-th rational component of a log list: `Σ (co cᵢ l)·Dhᵢ/hᵢ`. -/
def compLogs {n s : ℕ} (T : TowerK K n) (co : K → Fin s → ℚ) (l : Fin s)
    (ls : List (K × LvlK K n)) : LvlK K n :=
  (ls.map fun p => ((co p.1 l : ℚ) : LvlK K n) * (T.D p.2 / p.2)).sum

theorem compLogs_eq {n s : ℕ} (T : TowerK K n) (co : K → Fin s → ℚ) (l : Fin s)
    (ls : List (K × LvlK K n)) : compLogs T co l ls = ratLogsK T (ls.map fun p => (co p.1 l, p.2)) := by
  simp only [compLogs, ratLogsK, List.map_map, Function.comp_def]

/-- **`sumLogsK` splits along `γ`.** -/
theorem sumLogsK_split {n s : ℕ} (T : TowerK K n) (γ : Fin s → K) (co : K → Fin s → ℚ)
    (ls : List (K × LvlK K n)) (hco : ∀ p ∈ ls, p.1 = ∑ l, (co p.1 l : K) * γ l) :
    sumLogsK T ls = ∑ l, LvlK.cst n (γ l) * compLogs T co l ls := by
  induction ls with
  | nil => simp [sumLogsK, compLogs]
  | cons p ls ih =>
    have ih := ih (fun q hq => hco q (List.mem_cons_of_mem _ hq))
    simp only [sumLogsK, compLogs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    conv_lhs => rw [hco p List.mem_cons_self]
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_ratCast]
    ring

/-- **A rational combination of log-derivatives is a log-derivative radical** (`radical_of_sumLogs`
over `K`). -/
theorem radicalK_of_ratLogs {n : ℕ} (T : TowerK K n) :
    ∀ ls : List (ℚ × LvlK K n), (∀ p ∈ ls, p.2 ≠ 0) →
      ∃ (N : ℤ) (u : LvlK K n), N ≠ 0 ∧ u ≠ 0 ∧ (N : LvlK K n) * ratLogsK T ls = T.D u / u
  | [], _ => ⟨1, 1, one_ne_zero, one_ne_zero, by
      simp [ratLogsK, show T.D (1 : LvlK K n) = 0 from T.D.map_one_eq_zero]⟩
  | p :: ls, h => by
    let _ : Differential (LvlK K n) := ⟨T.D⟩
    obtain ⟨N, u, hN, hu, hNu⟩ := radicalK_of_ratLogs T ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.2 ≠ 0 := h p List.mem_cons_self
    have hden : (p.1.den : ℤ) ≠ 0 := by exact_mod_cast p.1.den_nz
    refine ⟨N * p.1.den, p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ), mul_ne_zero hN hden,
      mul_ne_zero (zpow_ne_zero _ hp) (zpow_ne_zero _ hu), ?_⟩
    have hmul : T.D (p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ)) /
        (p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ)) =
        T.D (p.2 ^ (p.1.num * N)) / p.2 ^ (p.1.num * N) +
          T.D (u ^ (p.1.den : ℤ)) / u ^ (p.1.den : ℤ) :=
      Differential.logDeriv_mul _ _ (zpow_ne_zero _ hp) (zpow_ne_zero _ hu)
    rw [hmul, D_zpow_div T.D _ _ hp, D_zpow_div T.D _ _ hu, ← hNu]
    simp only [ratLogsK, List.map_cons, List.sum_cons]
    have hq : (p.1 : LvlK K n) = (p.1.num : LvlK K n) / (p.1.den : LvlK K n) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hd : (p.1.den : LvlK K n) ≠ 0 := by exact_mod_cast p.1.den_nz
    rw [hq]
    push_cast
    field_simp

/-- `cc_tower`'s step derivative is the tower's `wᵢ`. -/
theorem ccW {n : ℕ} (T : TowerK K n) (i : Fin n) :
    (letI : Differential (LvlK K n) := ⟨T.D⟩;
      if ccExp T i then (ccArg T i)′ else Differential.logDeriv (ccArg T i)) = T.w i := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  have hθ := ccTheta T i
  have hs := ccStep T i
  rw [← TowerK.D_theta T i, ← hθ]
  split_ifs at hs ⊢ with he
  · rfl
  · show T.D (ccArg T i) / ccArg T i = T.D (ccGen T i)
    rw [hs.2]

/-- The new `w` of a step: `Du/u` (log) or `Db` (exp). -/
def stepW {n : ℕ} (T : TowerK K n) : StepK K n → LvlK K n
  | .log u _ => T.D u / u
  | .exp b => T.D b

theorem combQK_w_snoc {n : ℕ} (T : TowerK K n) (s : StepK K n) (q : Fin (n + 1) → ℚ) :
    combQK q (T.snoc s).w =
      LvlK.up (combQK (fun i => q i.castSucc) T.w) +
        (q (Fin.last n) : LvlK K (n + 1)) * LvlK.up (stepW T s) := by
  unfold combQK
  rw [Fin.sum_univ_castSucc, map_sum]
  cases s <;> simp [TowerK.w, stepW, Fin.lastCases_castSucc, Fin.lastCases_last, map_mul,
    map_ratCast]

/-- **The tower's `wᵢ` are `ℚ`-independent on a regular tower.** A relation at the top step would
make a log step's `Du/u` a derivative, or an exp step's `Db` a log-derivative radical, refuting
regularity (`snoc_log_iffK`, `snoc_exp_iffK`). -/
theorem w_linIndep : ∀ {n : ℕ} (T : TowerK K n), IsRegularTowerK T → ∀ q : Fin n → ℚ,
    combQK q T.w = 0 → q = 0
  | 0, .base, _, q, _ => funext fun i => i.elim0
  | n + 1, .snoc T s, hT, q, h => by
    have hT' : IsRegularTowerK T := IsRegularTowerK.of_snoc hT
    rw [combQK_w_snoc] at h
    by_cases hl : q (Fin.last n) = 0
    · have h0 : combQK (fun i => q i.castSucc) T.w = 0 := by
        rw [hl, Rat.cast_zero, zero_mul, add_zero] at h
        exact LvlK.up_injective (by rw [h, map_zero])
      have hq0 := w_linIndep T hT' _ h0
      funext i
      refine Fin.lastCases hl (fun j => ?_) i
      exact congrFun hq0 j
    · exfalso
      set r : Fin n → ℚ := fun i => -(q i.castSucc / q (Fin.last n)) with hr
      have hc : (q (Fin.last n) : LvlK K n) ≠ 0 := by exact_mod_cast hl
      have hw : stepW T s = combQK r T.w := by
        have h' : LvlK.up ((q (Fin.last n) : LvlK K n) * stepW T s +
            combQK (fun i => q i.castSucc) T.w) = 0 := by
          rw [map_add, map_mul, map_ratCast, ← h]; ring
        have h'' := LvlK.up_injective (h'.trans (map_zero _).symm)
        have hrq : (q (Fin.last n) : LvlK K n) * combQK r T.w =
            -combQK (fun i => q i.castSucc) T.w := by
          unfold combQK
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hr]
          push_cast
          field_simp
        apply mul_left_cancel₀ hc
        rw [hrq]
        linear_combination h''
      cases s with
      | log u hu =>
        refine (IsRegularTowerK.snoc_log_iffK hT' hu).mp hT (combQK r T.theta) ?_
        rw [D_combQK]
        simp only [TowerK.D_theta]
        exact hw.symm
      | exp b =>
        refine (IsRegularTowerK.snoc_exp_iffK hT').mp hT ?_
        obtain ⟨hz, hlog⟩ := radProdK_denL_spec T r
        refine ⟨denL r, _, ?_, hz, ?_⟩
        · exact_mod_cast (denL_pos r).ne'
        · show _ = T.D _ / _
          rw [hlog]
          simp only [stepW] at hw
          rw [hw]
          push_cast
          rfl

/-- **B1 over `K₀`, sufficiency** (algebra): (A), (B) and (C) solve `α = m·η + Dz/z`. -/
theorem b1_systemK_suff {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (r : Fin (s + 1) → Fin n → ℚ) (z : LvlK K n)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hC : compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z) :
    α = (m : LvlK K n) * η + T.D z / z := by
  have hs : ∀ ls, (∀ p ∈ ls, p ∈ Lη ++ Lα) → sumLogsK T ls = ∑ l, LvlK.cst n (γ l) * compLogs T co l ls :=
    fun ls hls => sumLogsK_split T γ co ls fun p hp => hco p (hls p hp)
  have hsα := hs Lα fun p hp => List.mem_append_right _ hp
  have hsη := hs Lη fun p hp => List.mem_append_left _ hp
  have key : α - (m : LvlK K n) * η =
      ∑ l, LvlK.cst n (γ l) * (compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη +
        combQK (r l) T.w) := by
    rw [hα, hη, hsα, hsη]
    have : T.D vα + ∑ l, LvlK.cst n (γ l) * compLogs T co l Lα -
        (m : LvlK K n) * (T.D vη + ∑ l, LvlK.cst n (γ l) * compLogs T co l Lη) =
        (T.D vα - (m : LvlK K n) * T.D vη) +
          ∑ l, LvlK.cst n (γ l) * (compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη) := by
      rw [mul_add, Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ i, (m : LvlK K n) * (LvlK.cst n (γ i) * compLogs T co i Lη) =
          ∑ i, LvlK.cst n (γ i) * ((m : LvlK K n) * compLogs T co i Lη) from
        Finset.sum_congr rfl fun _ _ => by ring]
      ring
    rw [this, hA, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hsplit : ∑ l, LvlK.cst n (γ l) * (compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη +
        combQK (r l) T.w) = T.D z / z := by
    rw [Fin.sum_univ_succ, hC, hγ0, map_one, one_mul]
    rw [Finset.sum_eq_zero fun l _ => by rw [hB l.succ (Fin.succ_ne_zero l), mul_zero], add_zero]
  linear_combination key + hsplit

/-- **`r` is unique given `m`:** two solutions of (A) and (B) with the same `m` have the same `r`,
for `ℚ`-independent `γ` and a regular tower (`w_linIndep`). -/
theorem b1_systemK_r_unique {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ)
    (co : K → Fin (s + 1) → ℚ) (vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (m : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    r = r' := by
  have hsub : ∀ l, combQK (r l) T.w - combQK (r' l) T.w = combQK (r l - r' l) T.w := by
    intro l; unfold combQK
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; push_cast; ring
  have hl : ∀ l : Fin (s + 1), l ≠ 0 → r l = r' l := by
    intro l hl0
    have h0 : combQK (r l - r' l) T.w = 0 := by
      rw [← hsub]; linear_combination hB l hl0 - hB' l hl0
    exact sub_eq_zero.mp (w_linIndep T hT _ h0)
  have h0 : r 0 = r' 0 := by
    have hsum : ∑ l, LvlK.cst n (γ l) * combQK (r l - r' l) T.w = 0 := by
      have : ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w - ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w = 0 := by
        rw [← hA, ← hA', sub_self]
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [← hsub]; ring
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by
      rw [hl l.succ (Fin.succ_ne_zero l), sub_self]
      simp [combQK], add_zero] at hsum
    have hc0 : LvlK.cst n (γ 0) ≠ 0 := by
      rw [map_ne_zero]; exact hγ.ne_zero 0
    exact sub_eq_zero.mp (w_linIndep T hT _ ((mul_eq_zero.mp hsum).resolve_left hc0))
  funext l
  refine Fin.cases h0 (fun l => ?_) l
  exact hl l.succ (Fin.succ_ne_zero l)

theorem ratLogsK_append {n : ℕ} (T : TowerK K n) (a b : List (ℚ × LvlK K n)) :
    ratLogsK T (a ++ b) = ratLogsK T a + ratLogsK T b := by
  simp [ratLogsK, List.map_append, List.sum_append]

/-- A rational combination of the tower's `wᵢ` as rational logs of the `ρᵢ`. -/
theorem ratLogsK_rad {n : ℕ} (T : TowerK K n) (c : Fin n → ℚ) :
    ratLogsK T (List.ofFn fun i => (c i, T.rad i)) = combQK c T.w := by
  simp only [ratLogsK, List.map_ofFn, List.sum_ofFn, combQK, Function.comp_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(TowerK.rad_spec T i).2, mul_div_cancel_right₀ _ (TowerK.rad_spec T i).1]

/-- **`m` is unique** where `η` is not a log-derivative radical (at a regular exp step, `η = Db`:
`snoc_exp_iffK`): two solutions of (A) and (B) have the same `m`. Otherwise their difference makes
`η` a rational combination of log-derivatives. -/
theorem b1_systemK_m_unique {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l) (hLη : ∀ p ∈ Lη, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη)
    (hηr : letI : Differential (LvlK K n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (m m' : ℚ) (r r' : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hA' : T.D vα - (m' : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0)
    (hB' : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m' : LvlK K n) * compLogs T co l Lη + combQK (r' l) T.w = 0) :
    m = m' := by
  by_contra hm
  have hΔ : ((m - m' : ℚ) : LvlK K n) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hm
  set Δ : LvlK K n := ((m - m' : ℚ) : LvlK K n) with hΔdef
  have hsub : ∀ l, combQK (r l) T.w - combQK (r' l) T.w = combQK (r l - r' l) T.w := by
    intro l; unfold combQK
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; push_cast; ring
  -- the differences of (B) and (A)
  have hBd : ∀ l : Fin (s + 1), l ≠ 0 →
      Δ * compLogs T co l Lη = combQK (r l - r' l) T.w := by
    intro l hl0
    rw [← hsub, hΔdef]; push_cast
    linear_combination hB' l hl0 - hB l hl0
  have hAd : -(Δ * T.D vη) = ∑ l, LvlK.cst n (γ l) * combQK (r l - r' l) T.w := by
    have : ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w - ∑ l, LvlK.cst n (γ l) * combQK (r' l) T.w =
        -(Δ * T.D vη) := by
      rw [← hA, ← hA', hΔdef]; push_cast; ring
    rw [← this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← hsub]; ring
  -- `Δ·η = Δ·compLogs₀(Lη) − Σ (Δr₀)ᵢ wᵢ`
  have hηΔ : Δ * η = Δ * compLogs T co 0 Lη - combQK (r 0 - r' 0) T.w := by
    rw [hη, sumLogsK_split T γ co Lη fun p hp => hco p (List.mem_append_left _ hp), mul_add, Finset.mul_sum, Fin.sum_univ_succ, hγ0, map_one,
      one_mul]
    have h1 : ∑ i : Fin s, Δ * (LvlK.cst n (γ i.succ) * compLogs T co i.succ Lη) =
        ∑ i : Fin s, LvlK.cst n (γ i.succ) * combQK (r i.succ - r' i.succ) T.w :=
      Finset.sum_congr rfl fun i _ => by
        rw [← hBd i.succ (Fin.succ_ne_zero i)]; ring
    rw [h1]
    have h2 := hAd
    rw [Fin.sum_univ_succ, hγ0, map_one, one_mul] at h2
    linear_combination -h2
  -- so `η` is a rational combination of log-derivatives
  have hηL : η = ratLogsK T ((Lη.map fun p => (co p.1 0, p.2)) ++
      List.ofFn fun i => (-(r 0 i - r' 0 i) / (m - m'), T.rad i)) := by
    rw [ratLogsK_append, ratLogsK_rad, ← compLogs_eq]
    apply mul_left_cancel₀ hΔ
    rw [hηΔ, mul_add]
    have : Δ * combQK (fun i => -(r 0 i - r' 0 i) / (m - m')) T.w = -combQK (r 0 - r' 0) T.w := by
      unfold combQK
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmm : (m : LvlK K n) - (m' : LvlK K n) ≠ 0 := by rw [← Rat.cast_sub]; exact hΔ
      rw [hΔdef]; simp only [Pi.sub_apply]; push_cast
      field_simp [hmm]
    rw [this]; ring
  have hne : ∀ p ∈ ((Lη.map fun p => (co p.1 0, p.2)) ++
      List.ofFn fun i => (-(r 0 i - r' 0 i) / (m - m'), T.rad i)), p.2 ≠ 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLη q hq
    · rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact (TowerK.rad_spec T i).1
  obtain ⟨N, u, hN, hu, hNu⟩ := radicalK_of_ratLogs T _ hne
  exact hηr ⟨N, u, hN, hu, by rw [hηL]; exact hNu⟩

theorem ratLogsK_map_comp {n s : ℕ} (T : TowerK K n) (c : ℚ) (co : K → Fin s → ℚ) (l : Fin s)
    (ls : List (K × LvlK K n)) :
    ratLogsK T (ls.map fun p => (c * co p.1 l, p.2)) = (c : LvlK K n) * compLogs T co l ls := by
  induction ls with
  | nil => simp [ratLogsK, compLogs]
  | cons p ls ih =>
    simp only [ratLogsK, compLogs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- The `l`-th rational log list of `δ_{l0}·Dz/z − (compLogs_l Lα − m·compLogs_l Lη)`. -/
def b1P {n s : ℕ} (co : K → Fin (s + 1) → ℚ) (Lη Lα : List (K × LvlK K n)) (m : ℤ)
    (z : LvlK K n) (l : Fin (s + 1)) : List (ℚ × LvlK K n) :=
  (Lα.map fun p => (-1 * co p.1 l, p.2)) ++ (Lη.map fun p => ((m : ℚ) * co p.1 l, p.2)) ++
    (if l = 0 then [(1, z)] else [])

theorem ratLogsK_b1P {n s : ℕ} (T : TowerK K n) (co : K → Fin (s + 1) → ℚ)
    (Lη Lα : List (K × LvlK K n)) (m : ℤ) (z : LvlK K n) (l : Fin (s + 1)) :
    ratLogsK T (b1P co Lη Lα m z l) =
      (if l = 0 then T.D z / z else 0) -
        (compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη) := by
  unfold b1P
  rw [ratLogsK_append, ratLogsK_append, ratLogsK_map_comp, ratLogsK_map_comp]
  split_ifs with h
  · simp [ratLogsK]; ring
  · simp [ratLogsK]; ring

/-- **B1 over `K₀`, necessity** (`cc_tower` with a general `γ`, K3's pattern): a solution of
`α = m·η + Dz/z` gives `r` with (A), (B) and (C). -/
theorem b1_systemK {n s : ℕ} (T : TowerK K n) (hT : IsRegularTowerK T)
    (γ : Fin (s + 1) → K) (hγ : LinearIndependent ℚ γ) (hγ0 : γ 0 = 1)
    (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℤ) (z : LvlK K n) (hz : z ≠ 0) (hsol : α = (m : LvlK K n) * η + T.D z / z) :
    ∃ r : Fin (s + 1) → Fin n → ℚ,
      T.D vα - (m : LvlK K n) * T.D vη =
          ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w ∧
      (∀ l : Fin (s + 1), l ≠ 0 →
          compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) ∧
      compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w = T.D z / z := by
  let _ : Differential (LvlK K n) := ⟨T.D⟩
  set v : LvlK K n := vα - (m : LvlK K n) * vη with hv
  have hDm : T.D (m : LvlK K n) = 0 := by
    rw [← map_intCast (LvlK.cst (K := K) n)]; exact D_cst T _
  have hDv : T.D v = T.D vα - (m : LvlK K n) * T.D vη := by
    rw [hv, map_sub, Derivation.leibniz, hDm, smul_zero, add_zero, smul_eq_mul]
  -- `Dv = Σ_l γ_l·ratLogs(P_l)`
  have hsα := sumLogsK_split T γ co Lα fun p hp => hco p (List.mem_append_right _ hp)
  have hsη := sumLogsK_split T γ co Lη fun p hp => hco p (List.mem_append_left _ hp)
  have hDvP : T.D v = ∑ l, LvlK.cst n (γ l) * ratLogsK T (b1P co Lη Lα m z l) := by
    simp only [ratLogsK_b1P, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hγ0, map_one, one_mul]
    rw [hDv]
    have h1 : α - (m : LvlK K n) * η = T.D z / z := by rw [hsol]; ring
    rw [hα, hη, hsα, hsη] at h1
    have hm' : ∑ x, LvlK.cst n (γ x) * ((m : LvlK K n) * compLogs T co x Lη) =
        (m : LvlK K n) * ∑ x, LvlK.cst n (γ x) * compLogs T co x Lη := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hm']
    linear_combination h1
  -- per-`l` radicals, then a common `N`
  have hP : ∀ l, ∀ p ∈ b1P co Lη Lα m z l, p.2 ≠ 0 := by
    intro l p hp
    simp only [b1P, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hp
    · exact hLα q hq
    · exact hLη q hq
    · split_ifs at hp
      · rw [List.mem_singleton] at hp; rw [hp]; exact hz
      · simp at hp
  choose Nf Uf hNf hUf hNU using fun l => radicalK_of_ratLogs T (b1P co Lη Lα m z l) (hP l)
  set N : ℤ := ∏ l, Nf l with hNdef
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hNf l
  have hdvd : ∀ l, Nf l ∣ N := fun l => Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
  set U : Fin (s + 1) → LvlK K n := fun l => Uf l ^ (N / Nf l) with hUdef
  have hU : ∀ l, U l ≠ 0 := fun l => zpow_ne_zero _ (hUf l)
  have hLU : ∀ l, T.D (U l) / U l = (N : LvlK K n) * ratLogsK T (b1P co Lη Lα m z l) := by
    intro l
    rw [hUdef, D_zpow_div T.D _ _ (hUf l), ← hNU l, ← mul_assoc]
    congr 1
    rw [← Int.cast_mul, Int.ediv_mul_cancel (hdvd l)]
  -- `cc_tower` on `N·v`
  have hDN : T.D (N : LvlK K n) = 0 := by
    rw [← map_intCast (LvlK.cst (K := K) n)]; exact D_cst T _
  obtain ⟨hgen, ha, htr⟩ := genData T
  obtain ⟨r, c, hr, hvc⟩ := CC.cc_tower (C := K) (L := LvlK K n) (fun c => D_cst T c)
    (fun y hy => by obtain ⟨c, hc⟩ := hT y hy; exact ⟨c, hc.symm⟩)
    (LvlK.x n) (D_x T) (x_transcendental n) (ccGen T) (ccArg T) (ccExp T) ha (ccStep T) htr hgen
    γ hγ U hU ((N : LvlK K n) * v) (by
      show T.D ((N : LvlK K n) * v) = ∑ k, LvlK.cst n (γ k) * (T.D (U k) / U k)
      rw [Derivation.leibniz, hDN, smul_zero, add_zero, smul_eq_mul, hDvP, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hLU l]; ring)
  have hrw : ∀ l, T.D (U l) / U l = combQK (r l) T.w := by
    intro l
    have h := hr l
    simp only [ccW] at h
    exact h
  have hNv : (N : LvlK K n) * v =
      ∑ l, LvlK.cst n (γ l) * combQK (r l) T.theta + LvlK.cst n c := by
    have h := hvc
    simp only [ccTheta] at h
    exact h
  have hNn : (N : LvlK K n) ≠ 0 := Int.cast_ne_zero.mpr hN
  refine ⟨fun l i => r l i / N, ?_, ?_, ?_⟩
  · -- (A): differentiate `N·v`
    have hD := congrArg T.D hNv
    rw [Derivation.leibniz, hDN, smul_zero, add_zero, smul_eq_mul, map_add, D_cst, add_zero,
      map_sum] at hD
    have hterm : ∀ l, T.D (LvlK.cst n (γ l) * combQK (r l) T.theta) =
        LvlK.cst n (γ l) * combQK (r l) T.w := by
      intro l
      rw [Derivation.leibniz, D_cst, smul_zero, add_zero, smul_eq_mul, D_combQK]
      simp only [TowerK.D_theta]
    simp only [hterm] at hD
    rw [← hDv]
    apply mul_left_cancel₀ hNn
    rw [hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold combQK
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  · -- (B)
    intro l hl
    have h := (hrw l).symm.trans (hLU l)
    simp only [ratLogsK_b1P, hl, ↓reduceIte, zero_sub] at h
    have hc : combQK (fun i => r l i / N) T.w = combQK (r l) T.w / (N : LvlK K n) := by
      unfold combQK
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; field_simp
    rw [hc, h]
    field_simp
    ring
  · -- (C)
    have h := (hrw 0).symm.trans (hLU 0)
    simp only [ratLogsK_b1P, ↓reduceIte] at h
    have hc : combQK (fun i => r 0 i / N) T.w = combQK (r 0) T.w / (N : LvlK K n) := by
      unfold combQK
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; field_simp
    rw [hc, h]
    field_simp
    ring

end Risch.S2b
