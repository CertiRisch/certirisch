import Risch.S2b.K1.Total
import Risch.S2b.K1.RunRoots
import Risch.S2b.K1.B1Correct
import Risch.S2b.K1.Target
import Risch.S2b.K1.B1Spec

/-!
# ADR 0051 (S2b), stage E1b-T3: the joint induction (E1b-K-S2 `b1AtK_k0log`)

Moved verbatim from `notes/decisions/0051-draft/e1b/Draft.lean` Part 4 (signed off by the lead,
2026-12-02): `b1AtK_k0log` (E1b-K-S2), now proved. The port of `Risch/QLog`'s `b1Target_some_spec`,
`b1Core_ne_undecided`, `integrateWith_qlog` and `b1At_qlog` to `K₀`:

* `b1TargetK_some_spec`: `b1TargetK`'s `some (m, N, u)` on root-sum-free checked certificates has
  `0 < N`, `u ≠ 0` and `Du/u = N·(α − m·η)` (from sufficiency, `b1_systemK_suff_eq`).
* `b1CoreK_ne_undecided`: then a root `nthRootCK` finds always passes `b1CoreK`'s final check.
* `integrateWithK_k0log`: with an oracle correct and deciding below `j`, a complete finder and a
  sound run, a `K₀`-log-form element integrates with a root-sum-free certificate (`int` or `no` by
  E1b-T2, `no` excluded by soundness, no root sum by E1b-K2).
* `b1AtK_k0log`: strong induction on the level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open Risch.Linear
open scoped Differential

section Suff
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **Sufficiency, as an equation** (`b1_systemK_suff`'s computation without `z`): (A) and (B) give
`α − m·η` as (C)'s left side, for a rational `m`. -/
theorem b1_systemK_suff_eq {n s : ℕ} (T : TowerK K n)
    (γ : Fin (s + 1) → K) (hγ0 : γ 0 = 1) (co : K → Fin (s + 1) → ℚ)
    (η α vη vα : LvlK K n) (Lη Lα : List (K × LvlK K n))
    (hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K) * γ l)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (m : ℚ) (r : Fin (s + 1) → Fin n → ℚ)
    (hA : T.D vα - (m : LvlK K n) * T.D vη = ∑ l, LvlK.cst n (γ l) * combQK (r l) T.w)
    (hB : ∀ l : Fin (s + 1), l ≠ 0 →
      compLogs T co l Lα - (m : LvlK K n) * compLogs T co l Lη + combQK (r l) T.w = 0) :
    α - (m : LvlK K n) * η =
      compLogs T co 0 Lα - (m : LvlK K n) * compLogs T co 0 Lη + combQK (r 0) T.w := by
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
  rw [key, Fin.sum_univ_succ, hγ0, map_one, one_mul,
    Finset.sum_eq_zero fun l _ => by rw [hB l.succ (Fin.succ_ne_zero l), mul_zero], add_zero]

end Suff

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section Joint
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.QLog

/-- `b1TargetK_some_spec`'s argument for a basis `B = 1 :: rest` given as a variable (as
`b1TargetK_core`, from sufficiency instead of necessity). -/
theorem b1TargetK_some_spec_core {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j)
    (vη vα : LvlK K₀ j) (Lη Lα : List (K₀ × LvlK K₀ j))
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogsK T Lη) (hα : α = T.D vα + sumLogsK T Lα)
    (cs B rest : List K₀) (hB : B = 1 :: rest) (hcs : (Lη ++ Lα).map (fun x => x.1) = cs)
    (hco0 : ∀ c ∈ 1 :: cs, ∑ l, (coordsK cs B c l : K₀) * B.get l = c)
    (sol : Fin (1 + B.length * j) → ℚ)
    (hrows : ∀ row ∈ b1RowsK T cs B vη vα Lη Lα,
      ∑ k : Fin (1 + B.length * j), sol k * row k.castSucc = row (Fin.last _))
    (m : ℤ) (N : ℕ) (u : LvlK K₀ j) (hm0 : sol ⟨0, by omega⟩ = (m : ℚ))
    (hN : Risch.B1.denList ((List.ofFn fun i : Fin j =>
        if h : 1 + (i : ℕ) < 1 + B.length * j then sol ⟨1 + i, h⟩ else 0) ++
      Lα.map (fun p => if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0) ++
      Lη.map (fun p => sol ⟨0, by omega⟩ *
        if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0)) = N)
    (hu : (((List.ofFn fun i : Fin j => ((((N : ℚ) *
          (if h : 1 + (i : ℕ) < 1 + B.length * j then sol ⟨1 + i, h⟩ else 0)).num), T.rad i)) ++
        Lα.map (fun p => ((((N : ℚ) *
          (if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0)).num), p.2)) ++
        Lη.map (fun p => ((((N : ℚ) * -(sol ⟨0, by omega⟩ *
          (if h : 0 < B.length then coordsK cs B p.1 ⟨0, h⟩ else 0))).num), p.2))).map
          fun p : ℤ × LvlK K₀ j => p.2 ^ p.1).prod = u) :
    0 < N ∧ u ≠ 0 ∧ T.D u / u = (N : LvlK K₀ j) * (α - (m : LvlK K₀ j) * η) := by
  subst hB
  let γ : Fin (rest.length + 1) → K₀ := (1 :: rest).get
  let co : K₀ → Fin (rest.length + 1) → ℚ := coordsK cs (1 :: rest)
  have hco : ∀ p ∈ Lη ++ Lα, p.1 = ∑ l, (co p.1 l : K₀) * γ l := fun p hp =>
    (hco0 p.1 (List.mem_cons_of_mem _ (hcs ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))).symm
  -- the solution of the rows solves (A) and (B)
  obtain ⟨hA, hBr⟩ := b1RowsK_AB T cs (1 :: rest) vη vα Lη Lα sol hrows
  have hBq : ∀ l : Fin (rest.length + 1), l ≠ 0 → compLogs T co l Lα -
      ((sol ⟨0, by omega⟩ : ℚ) : LvlK K₀ j) * compLogs T co l Lη +
        combQK (rOfSol sol l) T.w = 0 :=
    fun l hl => hBr l (fun h => hl (Fin.ext h))
  -- sufficiency: `α − m·η` is (C)'s left side
  have key := b1_systemK_suff_eq T γ rfl co η α vη vα Lη Lα hco hη hα _ (rOfSol sol) hA hBq
  rw [hm0] at key hN hu
  have hr0 : ∀ i : Fin j, (if h : 1 + (i : ℕ) < 1 + (1 :: rest).length * j then sol ⟨1 + i, h⟩
      else 0) = rOfSol sol 0 i := by
    intro i
    rw [dite_eq_left (by have := i.2; simp; nlinarith)]
    simp only [rOfSol]
    congr 2
    simp
  have hc0 : ∀ c : K₀, (if h : 0 < (1 :: rest).length then coordsK cs (1 :: rest) c ⟨0, h⟩
      else 0) = co c 0 := fun c => dite_eq_left (by simp)
  simp only [hr0, hc0] at hN hu
  let LL : List (ℚ × LvlK K₀ j) := List.ofFn (fun i => (rOfSol sol 0 i, T.rad i)) ++
    Lα.map (fun p => (co p.1 0, p.2)) ++ Lη.map (fun p => (-((m : ℚ) * co p.1 0), p.2))
  have hdiv : ∀ p ∈ LL, p.1.den ∣ N := by
    intro p hp
    rw [← hN]
    simp only [LL, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact Risch.B1.R2P.den_dvd_denList _ _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Risch.B1.R2P.den_dvd_denList _ _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      show (-((m : ℚ) * _)).den ∣ _
      rw [Rat.neg_den]
      exact Risch.B1.R2P.den_dvd_denList _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have hLL : ∀ p ∈ LL, p.2 ≠ 0 := by
    intro p hp
    simp only [LL, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact (TowerK.rad_spec T i).1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLα q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLη q hq
  have hulist : logProdK (LL.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)) = u := by
    rw [← hu]
    simp only [LL, logProdK, List.map_append, List.map_ofFn, List.map_map]
    rfl
  obtain ⟨hu0, hDu⟩ := logProdK_spec T (LL.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hLL q hq)
  rw [hulist, sum_eK T N LL hdiv] at hDu
  rw [hulist] at hu0
  have hkey : ratLogsK T LL = α - (m : LvlK K₀ j) * η := by
    have e3 : Lη.map (fun p => (-((m : ℚ) * co p.1 0), p.2)) =
        Lη.map (fun p => (-(m : ℚ) * co p.1 0, p.2)) := by simp [neg_mul]
    simp only [LL, ratLogsK_append, ratLogsK_rad, e3, ratLogsK_map_comp]
    rw [show ratLogsK T (Lα.map fun p => (co p.1 0, p.2)) = compLogs T co 0 Lα from
      (compLogs_eq T co 0 Lα).symm]
    push_cast at key ⊢
    linear_combination -key
  refine ⟨hN ▸ Risch.B1.R2P.denList_pos _, hu0, ?_⟩
  rw [hDu, hkey]

/-- **`b1TargetK`'s `some`** (from root-sum-free checked certificates; the port of `ℚ`'s
`b1Target_some_spec`): `0 < N`, `u ≠ 0` and `Du/u = N·(α − m·η)`. No regularity and no hypothesis on
`η`: sufficiency is algebra. -/
theorem b1TargetK_some_spec {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)
    (h : b1TargetK T cη cα = some (m, N, u)) :
    0 < N ∧ u ≠ 0 ∧ T.D u / u = (N : LvlK K₀ j) * (α - (m : LvlK K₀ j) * η) := by
  -- the certificates, root-sum-free
  obtain ⟨hlη, -, hη⟩ := (checkTowerIntegralK_iff T η cη).mp hcη
  obtain ⟨hlα, -, hα⟩ := (checkTowerIntegralK_iff T α cα).mp hcα
  rw [hrη, List.map_nil, List.sum_nil, add_zero] at hη
  rw [hrα, List.map_nil, List.sum_nil, add_zero] at hα
  -- the basis and the solution of the rows
  obtain ⟨rest, hB, -, -, -⟩ := selBasisK_spec ((cη.logs ++ cα.logs).map (·.1))
  unfold b1TargetK at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i x hx
  split at h
  · exact absurd h (by simp)
  rename_i hden
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hm, hN, hu⟩ := h
  rw [hN] at hu
  have hm0 : Arr.toVec (1 + (selBasisK ((cη.logs ++ cα.logs).map (·.1))).length * j) x
      ⟨0, by omega⟩ = ((m : ℤ) : ℚ) := by
    have h1 := Rat.num_div_den (Arr.toVec (1 + (selBasisK ((cη.logs ++ cα.logs).map (·.1))).length * j)
      x ⟨0, by omega⟩)
    rw [not_not.mp hden, Nat.cast_one, div_one, hm] at h1
    exact h1.symm
  exact b1TargetK_some_spec_core T η α cη.v cα.v cη.logs cα.logs (fun p hp => (hlη p hp).2)
    (fun p hp => (hlα p hp).2) hη hα _ _ rest hB rfl (coordsK_spec _) _ (rows_sol _ x hx)
    m N u hm0 hN hu

/-- **`b1CoreK` decides on root-sum-free certificates** (the port of `ℚ`'s `b1Core_ne_undecided`):
`no` when no root is found, and the final check of a found root always passes, since `z^N = c·u`
with `c ∈ K₀*` constant and `N·(α − m·η) = Du/u`. -/
theorem b1CoreK_ne_undecided {j : ℕ} (T : TowerK K₀ j) (η α : LvlK K₀ j)
    (cη : TowerIntegralCertK T η) (hcη : checkTowerIntegralK T η cη = true) (hrη : cη.roots = [])
    (iα : IntOutK T α)
    (hα : iα = .no ∨ ∃ cα, iα = .int cα ∧ checkTowerIntegralK T α cα = true ∧ cα.roots = []) :
    b1CoreK T η α (.int cη) iα ≠ .undecided := by
  unfold b1CoreK
  split_ifs with h0
  · exact fun h => by cases h
  simp only [hrη, ne_eq, not_true_eq_false, if_false]
  rcases hα with rfl | ⟨cα, rfl, hcα, hrα⟩
  · exact fun h => by cases h
  simp only [hrα, ne_eq, not_true_eq_false, if_false]
  cases ht : b1TargetK T cη cα with
  | none => exact fun h => by cases h
  | some t =>
    obtain ⟨m, N, u⟩ := t
    simp only
    cases hz : nthRootCK j N u with
    | none => exact fun h => by cases h
    | some z =>
      simp only
      obtain ⟨hN, hu0, hDu⟩ := b1TargetK_some_spec T η α cη cα hcη hcα hrη hrα m N u ht
      obtain ⟨c, hc, hzN⟩ := nthRootCK_sound j N u z hz
      have hc' : LvlK.cst j c ≠ 0 := (map_ne_zero _).mpr hc
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hN.ne', eq_comm] at hzN
        exact mul_ne_zero hc' hu0 hzN
      letI : Differential (LvlK K₀ j) := ⟨T.D⟩
      have hlog : (N : LvlK K₀ j) * (T.D z / z) = (N : LvlK K₀ j) * (α - (m : LvlK K₀ j) * η) := by
        have h1 := congrArg Differential.logDeriv hzN
        rw [Differential.logDeriv_pow, Differential.logDeriv_mul _ _ hc' hu0] at h1
        have hcd : Differential.logDeriv (LvlK.cst j c) = 0 := by
          unfold Differential.logDeriv
          rw [show (LvlK.cst j c)′ = 0 from Risch.StructureK.D_cst T c, zero_div]
        rw [hcd, zero_add] at h1
        change (N : LvlK K₀ j) * (T.D z / z) = T.D u / u at h1
        rw [h1, hDu]
      have hN0 : (N : LvlK K₀ j) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have := mul_left_cancel₀ hN0 hlog
      rw [if_pos ⟨hz0, by rw [this]; ring⟩]
      exact fun h => by cases h

/-- A `K₀`-log form has an elementary integral (`c + Σ cᵢ·log hᵢ`, constant `cᵢ`), as `ℚ`'s
`qlog_hasElemAny`. -/
theorem k0log_hasElemAny {F : Type} [Field F] [CharZero F] [Differential F] (ι : K₀ →+* F)
    (hι : ∀ c, (ι c)′ = 0) {x : F} (hx : IsK₀LogForm ι x) : HasElementaryIntegralAnyConstants F x := by
  obtain ⟨c, hs, h0, rfl⟩ := hx
  induction hs with
  | nil => simpa using Exp.hasElemAny_deriv c
  | cons p l ih =>
    have hl := ih (fun q hq => h0 q (List.mem_cons_of_mem _ hq))
    have := hasElemAny_add_logDeriv (ι p.1) p.2 (hι p.1) (h0 p List.mem_cons_self) hl
    convert this using 1
    simp only [List.map_cons, List.sum_cons, Differential.logDeriv]
    ring

/-- **Integration of a `K₀`-log-form element is decided and root-sum-free** (the port of `ℚ`'s
`integrateWith_qlog`), for a correct oracle deciding below `j` whose run is sound, and a complete
finder: `int` or `no` (E1b-T2), `no` excluded by soundness (a `K₀`-log form has an elementary
integral), no root sum (E1b-K2), and the certificate is checked. -/
theorem integrateWithK_k0log (F : RootFinder K₀) (hF : F.Complete) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ}
    (hdec : DecidesBelowK orc j) (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (α : LvlK K₀ j)
    (hα : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst j) α) :
    ∃ c, integrateWithK F orc T α = .int c ∧ c.roots = [] := by
  rcases runXE_dynOrc_int_check F orc hc j hdec le_rfl T hreg α with ⟨v, logs, roots, h, hck⟩ | h
  · refine ⟨⟨v, logs, roots⟩, ?_, runXE_dynOrc_roots_nil F hF orc T hreg α hα v logs roots h⟩
    unfold integrateWithK
    rw [h]
    simp only [hck, if_true]
  · exfalso
    let C := AlgebraicClosure K₀
    let κ : K₀ →+* C := algebraMap K₀ C
    letI : Differential (MO C j) := ⟨MDK C κ T⟩
    have : CharZero (MO C j) := charZero_of_injective_algebraMap (algebraMap C (MO C j)).injective
    apply runXE_no_of_soundE _ checkTowerS hS T hreg α h C κ
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    refine k0log_hasElemAny ((embK C κ j).comp (LvlK.cst j)) (fun c => ?_)
      (IsK₀LogForm.map (embK C κ j) (fun a => embK_D C κ T a) hα)
    rw [RingHom.comp_apply, embK_cst]
    exact MDK_algC C κ T (κ c)

end Joint

/-! ## Part 4 of the draft: E1b-K, K1 over `K₀` (signed off by the lead, 2026-12-02; M-1) -/

section K1K
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.QLog

/-- **E1b-K-S2** (K1-B3 over `K₀`): with a complete finder, B1 is never `undecided` on a
`K₀`-log-form question. Proved jointly with the totality of `integrateWithK` below level `j`.
`hS` (the lead's decision (a), 2026-12-02): the run with a correct oracle is sound, as for
`b1FamK_correct`; E2's B-S6 discharges it once for all three. -/
theorem b1AtK_k0log (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (b α : LvlK K₀ j)
    (hα : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst j) α) :
    b1FamK F T (T.D b) α ≠ .undecided := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hdec : DecidesBelowK (b1BelowK F j) j := by
    intro i hi T' hreg' b' α' hα'
    simp only [b1BelowK, if_pos hi]
    exact IH i hi T' hreg' b' α' hα'
  have hc : OracleCorrectAllK (b1BelowK F j) :=
    b1BelowK_correct_of F j fun i _ T hreg η α hη => b1FamK_correct F hS T hreg η α hη
  show b1AtK F j T (T.D b) α ≠ .undecided
  rw [b1AtK_eq]
  split_ifs with h0
  · exact fun h => by cases h
  obtain ⟨cη, hiη, hrη⟩ := integrateWithK_k0log F hF _ hc (hS _ hc) hdec T hreg (T.D b)
    (by letI : Differential (LvlK K₀ j) := ⟨T.D⟩; exact IsK₀LogForm.deriv b)
  obtain ⟨cα, hiα, hrα⟩ := integrateWithK_k0log F hF _ hc (hS _ hc) hdec T hreg α hα
  rw [hiη, hiα]
  exact b1CoreK_ne_undecided T _ α cη (integrateWithK_check hiη) hrη (.int cα)
    (Or.inr ⟨cα, rfl, integrateWithK_check hiα, hrα⟩)

end K1K

end Risch.S2b.E1b
