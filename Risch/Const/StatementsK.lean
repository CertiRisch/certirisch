import Risch.Const.OfQSoundK
import Risch.Run.RunTotal
import Risch.Run.Headline

/-!
# ADR 0039 M2: the component obligations and S10 over `K₀` (log towers)

Signed off by the lead (ADR 0039 Part 2 v3.2, 2026-11-18; Appendix C, section `Statements`),
copied verbatim: `RunParamsK.Sound`, `RunParamsK.Total`, S10a `rischK₀_sound`, `polyIntK_deriv`,
`ippLoop_ne_err_chk`, `Total.ippLoop_ne_err`, `Total.run_int_or_no_of`, `Total.run_int_or_no`,
`ofFP_dyn_total`, S10b `rischK₀_total_log`, `ofQ_sound`, `ofQ_total`, `RischResult.toK`,
`RischResult.toK_holds`, S10c `rischK₀_ofQ`, `runXK_exp`. S9a (`integralK_holds`) is M1's
(`Risch/Const/SoundK.lean`); S11 and `F5Model` are M4's.
-/

namespace Risch.S2

open Risch Risch.Run
open scoped Differential

universe u

section Statements
variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **The component obligations** M1 and M2 discharge for `P` (concrete propositions). **v2 (H-2):**
every field quantifies over **all** `C L : Type u` (as `runX_no` quantifies over `C`), so a level's
field is not vacuous below the top. **v2 (H-1):** no obligation on a stage's `ok` (the run checks
it). On a regular log tower over `K₀`, a stage's `.no` and `LI`'s `.no` are true in every
realization, and the tower check's answers are correct. -/
structure RunParamsK.Sound (P : RunParamsK K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_no : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK (T.snoc (.log u hu)) C L),
      ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  LI_no : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), T.IsLogTower → IsRegularTowerK T →
    P.LI T lc w = .no → ∀ (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
      [Differential L] [Algebra C L] (ρ : RealizationK T C L),
      ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w
  check_relation : ∀ {n} (T : TowerK K₀ n) (w : TowerRelationK T), check T = .relation w →
    ¬ IsRegularTowerK T
  check_regular : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T

/-- **S10a (goal, M2). Soundness over `K₀`, log towers:** every answer of `rischK₀` holds in every
realization over `K₀`, given the components' obligations (as `rischW_sound` from the stage specs). -/
theorem rischK₀_sound (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : RunParamsK.Sound.{u} P check) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower)
    (f : LvlK K₀ n) (ρ : RealizationK T C L) : (rischK₀ P check T f).Holds ρ := by
  -- the parameters' `no` obligations, applied to the model realization
  have hstage : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      P.stage T u f = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) := by
    intro n T u hu f hT hreg hs C _ _ _ κ
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
    exact hP.stage_no T u hu f hT hreg hs C (MO C (n + 1))
      { ρ := embK C κ (n + 1), κ := κ, cst := embK_cst C κ (n + 1),
        deriv := embK_D C κ (T.snoc (.log u hu)), const := MDK_algC C κ (T.snoc (.log u hu)),
        constants := fun y hy => MOK_constants C κ (T.snoc (.log u hu)) hreg y hy,
        gen := embK_gen C κ (n + 1) }
  have hLI : ∀ {n} (T : TowerK K₀ n) (lc w : LvlK K₀ n), T.IsLogTower → IsRegularTowerK T →
      P.LI T lc w = .no → ∀ (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C n) := ⟨MDK C κ T⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C κ n lc = b′ + c * embK C κ n w := by
    intro n T lc w hT hreg hl C _ _ _ κ
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    exact hP.LI_no T lc w hT hreg hl C (MO C n)
      { ρ := embK C κ n, κ := κ, cst := embK_cst C κ n, deriv := embK_D C κ T,
        const := MDK_algC C κ T, constants := fun y hy => MOK_constants C κ T hreg y hy,
        gen := embK_gen C κ n }
  unfold rischK₀
  beta_reduce
  cases hc : check T with
  | relation w => exact hP.check_relation T w hc
  | failed => trivial
  | regular =>
    have hreg := hP.check_regular T hc
    simp only
    cases hr : runXK P T f with
    | int v logs roots =>
      simp only
      split
      · next hk => exact integralK_holds ⟨v, logs, roots⟩ hk ρ
      · trivial
    | no => exact transfer_negativeK hreg ρ f (runXK_no_model P hstage hLI T hT hreg f hr C ρ.κ)
    | internalError => trivial
    | notYetImplemented => trivial

/-- **The totality obligations, per component (v2, M-1)**, M1 and M2 discharge for `P` on regular
log towers (P10's totality, decomposed):
- `stage_ok`: the stage never errs, and its `ok` passes the run's check (`checkOkK`), with nonzero
  log coefficients and arguments (M1);
- `stage0_ok`: the base stage never answers `no` or errs, and its `ok` passes the check (M1);
- `LI_ne_fail`: `LI` never fails on a log level's questions (M2);
- `LI_sol_ok` (**v3, re-review L-2**, replacing v2's `ipp_fuel`): each `sol b c` of `LI` on a
  polynomial's leading coefficient passes the IPP check `ippCheckX` (M2). That the fixed loop, with
  its fuel `deg p + 1`, then never errs is a proved consequence (`Total.ippLoop_ne_err`, from
  `ippLoop_ne_err_chk`: each checked step lowers the degree);
- `check_ne_failed`: the tower check never fails (M2b).
The base part's polynomial integration is fixed code, not a parameter: `polyIntK_deriv` (goal).
`run_int_or_no` is proved from `run_int_or_no_of` (goal, M2) and `Total.ippLoop_ne_err`, and S10b
from `run_int_or_no` (proved). -/
structure RunParamsK.Total (P : RunParamsK K₀)
    (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T) : Prop where
  stage_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1)),
    (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.stage T u f = .no ∨ ∃ v₀ logs roots p, P.stage T u f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  stage0_ok : ∀ f : Frac K₀, ∃ v₀ logs roots p, P.stage0 f = .ok v₀ logs roots ∧
    (letI : Differential K₀ := ⟨0⟩; checkOkK (RingHom.id K₀) 1 f v₀ logs roots) = some p ∧
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0
  LI_ne_fail : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (lc : LvlK K₀ n),
    (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T lc (T.D u / u) ≠ .fail
  LI_sol_ok : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (b c : LvlK K₀ n), (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
    P.LI T p.leadingCoeff (T.D u / u) = .sol b c →
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true
  check_ne_failed : ∀ {n} (T : TowerK K₀ n), check T ≠ .failed

/-- **(goal, M2; v2 M-1: the base part)** the base's polynomial part is integrated: `D(∫p) = p`
over `K₀(x)` (`Dx = 1`). -/
theorem polyIntK_deriv (p : Poly K₀) :
    (TowerK.base : TowerK K₀ 0).D (Frac.mk (RatFn.ofPoly (polyIntK p))) =
      Frac.mk (RatFn.ofPoly p) :=
  deriv_polyIntK p

/-- **(proved; v3, re-review L-2)** the IPP loop never errs for an `LI` that never fails and whose
`sol` answers pass `ippCheckX` (`ippLoop_ne_err_of` with the check as hypothesis): each checked
step lowers the degree (`ippNextX_natDegree_lt`), so the fuel `deg p + 1` suffices. -/
theorem ippLoop_ne_err_chk {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (η₀ : K) (LI : K → LIAnswer K) (hLI : ∀ a, LI a ≠ .fail)
    (hchk : ∀ (p : Poly K) (b c : K), LI p.leadingCoeff = .sol b c → ippCheckX η₀ p b c = true) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K), p.natDegree < fuel → ippLoop η₀ LI fuel p acc ≠ .err
  | 0, p, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, p, acc, h => by
    unfold ippLoop
    split_ifs with h0
    · exact fun e => by cases e
    · cases hl : LI p.leadingCoeff with
      | fail => exact absurd hl (hLI _)
      | no => simp [ippFromLI]
      | sol b c =>
        have hc := hchk p b c hl
        have hc' := hc
        simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq] at hc'
        simp only [ippFromLI, hc, ite_true]
        refine ippLoop_ne_err_chk η₀ LI hLI hchk fuel _ _ ?_
        have := ippNextX_natDegree_lt η₀ p b c (Nat.pos_of_ne_zero h0) hc'.2 hc'.1
        omega

/-- **(proved; v3, re-review L-2) The loop's never-err, a consequence of `Total`:** on a regular
log level, the IPP loop with fuel `deg p + 1` never errs (`LI_ne_fail`, `LI_sol_ok`). -/
theorem RunParamsK.Total.ippLoop_ne_err {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check) {n : ℕ}
    (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  exact ippLoop_ne_err_chk _ _ (fun a => hP.LI_ne_fail T u hu a hT hreg)
    (fun q b c h => hP.LI_sol_ok T u hu q b c hT hreg h) _ _ _ (Nat.lt_succ_self _)

/-- **(goal, M2; v3, re-review L-2) The run's totality from the components and the loop's
never-err** (the hypothesis `hipp`, discharged by `Total.ippLoop_ne_err` in `run_int_or_no`): on a
regular log tower, `runXK` answers a checked `int` or `no`. -/
theorem RunParamsK.Total.run_int_or_no_of {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check)
    (hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)),
      (T.snoc (.log u hu)).IsLogTower → IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => P.LI T lc (T.D u / u)) (p.natDegree + 1) p 0) ≠ .err)
    {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    (∃ v logs roots, runXK P T f = .int v logs roots ∧
      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no :=
  runXK_int_or_no_aux P (fun T u hu f hT hreg => hP.stage_ok T u hu f hT hreg) hP.stage0_ok
    (fun T u hu p hT hreg => hipp T u hu p hT hreg) T f hT hreg

/-- **(proved from `run_int_or_no_of` and `Total.ippLoop_ne_err`; v2 M-1, v3 L-2) The run's
totality from the components:** on a regular log tower, `runXK` answers a checked `int` or `no`. -/
theorem RunParamsK.Total.run_int_or_no {P : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hP : P.Total check) {n : ℕ}
    (T : TowerK K₀ n) (f : LvlK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    (∃ v logs roots, runXK P T f = .int v logs roots ∧
      checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨ runXK P T f = .no :=
  hP.run_int_or_no_of (fun T u hu p hT hreg => hP.ippLoop_ne_err T u hu p hT hreg) T f hT hreg

/-- **(proved from the goals `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `lvlToConst_lawful`; v3,
re-review L-1)** `dyn`'s stages discharge `Total`'s stage components **exactly**: replacing any
total parameter set's stages by `ofFP` with `dyn0`/`dyn` keeps it total. -/
theorem RunParamsK.ofFP_dyn_total {Q : RunParamsK K₀}
    {check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T} (hQ : Q.Total check) :
    (RunParamsK.ofFP (FactorProducer.dyn0 K₀) (fun n => FactorProducer.dyn K₀ (LvlK K₀ n))
      (fun T lc w => Q.LI T lc w)).Total check :=
  ⟨fun T u hu f hT hreg => logStageK_dyn_ok (fun n => lvlToConst_lawful n) T u hu f hT hreg,
    fun f => logStageK0_dyn_ok f, hQ.LI_ne_fail, hQ.LI_sol_ok, hQ.check_ne_failed⟩

/-- **S10b (proved from `run_int_or_no`; v2 M-1). Totality on log towers over `K₀`:** never
`unknown`. -/
theorem rischK₀_total_log (P : RunParamsK K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.Total check) (hreg : ∀ {n} (T : TowerK K₀ n), check T = .regular → IsRegularTowerK T)
    {n : ℕ} (T : TowerK K₀ n) (hT : T.IsLogTower) (f : LvlK K₀ n) :
    rischK₀ P check T f ≠ .unknown := by
  unfold rischK₀
  beta_reduce
  cases hc : check T with
  | relation w => simp
  | failed => exact absurd hc (hP.check_ne_failed T)
  | regular =>
    rcases hP.run_int_or_no T f hT (hreg T hc) with ⟨v, logs, roots, hr, hck⟩ | hr
    · simp only [hr, hck, dite_true]
      simp
    · simp only [hr]
      simp

/-- **(goal, M2; v2 M-1: non-vacuity of `Sound`)** today's parameters and tower check satisfy the
soundness obligations (from `logStage_no`, `limitedIntegrateX`'s soundness, `checkTower`'s). -/
theorem RunParamsK.ofQ_sound : RunParamsK.Sound.{u} RunParamsK.ofQ checkQ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n T u hu f hT hreg hs C L _ _ _ _ _ _ ρ
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hreg' : IsRegularTower (T.snoc (.log u hu)) := (isRegularTowerK_rat_iff _).mp hreg
    have hls : logStage (T.D u / u) f = .no := by
      have hs' : (logStage (T.D u / u) f).toC = .no := hs
      revert hs'
      cases logStage (T.D u / u) f <;> intro hs' <;> first | rfl | exact nomatch hs'
    have hκ : ρ.κ = algebraMap ℚ C := RingHom.ext_rat _ _
    apply transfer_negativeK hreg ρ f
    rw [hκ, MDK_ofQ, embK_ofQ]
    let _ : Differential (MO C n) := ⟨MD C T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    exact logStage_no (emb C n) (emb_D C T) (T.D u / u) (MO_log_noNewConstants hreg' C)
      (constantsAlgClosed_MO hreg'.of_snoc C) (constantsAlgClosed_MO hreg' C) f hls
  · intro n T lc w hT hreg hl C L _ _ _ _ _ _ ρ
    have hκ : ρ.κ = algebraMap ℚ C := RingHom.ext_rat _ _
    apply LI_no_transfer hreg ρ lc w
    rw [hκ, MDK_ofQ, embK_ofQ]
    exact limitedIntegrateX_no T hT ((isRegularTowerK_rat_iff _).mp hreg) lc w hl C
  · intro n T w _ hreg
    obtain ⟨c, hc⟩ := hreg w.a w.deriv_eq
    exact w.not_const c hc
  · intro n T hc
    unfold checkQ at hc
    cases h : checkTower T with
    | regular => exact (isRegularTowerK_rat_iff T).mpr ((checkTower_regular_iff T).mp h)
    | relation w => rw [h] at hc; exact nomatch hc
    | failed => rw [h] at hc; exact nomatch hc

/-- **(goal, M2; v2 M-1: non-vacuity of `Total`)** today's parameters and tower check satisfy the
totality obligations (P10's totality with `runXK_ofQ`, `checkTowerIntegralK_ofQ`,
`checkTower_ne_failed`). -/
theorem RunParamsK.ofQ_total : RunParamsK.ofQ.Total checkQ :=
  ⟨fun T u hu f hT hreg => ofQ_stage_ok T u hu f hT hreg, ofQ_stage0_ok,
    fun T _ _ lc hT hreg => limitedIntegrateX_ne_fail T (show T.IsLogTower from hT)
      ((isRegularTowerK_rat_iff _).mp hreg).of_snoc lc _,
    fun T u hu p b c hT hreg h => ofQ_LI_sol_ok T u hu p b c hT hreg h, checkQ_ne_failed⟩

/-- The `ℚ` answer as one over `K₀ = ℚ` (**v2, L-1:** `invalidTower` kept, `TowerRelation.toK`). -/
def _root_.Risch.RischResult.toK {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → RischResultK T f
  | .integral c h => .integral c.toK ((checkTowerIntegralK_ofQ T f c).trans h)
  | .notElementary => .notElementary
  | .unknown _ => .unknown
  | .invalidTower w => .invalidTower w.toK

/-- **(proved; conservativity of the meaning)** at `K₀ = ℚ`, an answer over `K₀` means in
`ρ.toK` exactly what today's answer means in `ρ`; **v2 (L-1):** `invalidTower` included, through
`isRegularTowerK_rat_iff`. -/
theorem RischResult.toK_holds {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L)
    (r : RischResult T f) : r.toK.Holds ρ.toK ↔ r.Holds ρ := by
  cases r with
  | integral c hc => exact Iff.rfl
  | notElementary => exact Iff.rfl
  | unknown _ => exact Iff.rfl
  | invalidTower _ => exact not_congr (isRegularTowerK_rat_iff T)

/-- **S10c (goal, M2). Conservativity at `ℚ`, log towers:** with today's parameters and today's
tower check (`checkQ`), `rischK₀` is `risch`, verdict **and certificate** (`RischResult.toK`), on
every log tower (**v2, L-1:** irregular towers included). With `runXK_ofQ` (proved) and
`checkTowerIntegralK_ofQ` (proved), the remaining work is `risch`'s log-tower dispatch (`runUW`'s
`isLogB` branch, `rischB`). -/
theorem rischK₀_ofQ {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) :
    (risch T f).toK = rischK₀ RunParamsK.ofQ checkQ T f := by
  show (B1.rischW T f).toK = _
  unfold B1.rischW rischK₀ checkQ
  beta_reduce
  cases hc : checkTower T with
  | relation w => rfl
  | failed => rfl
  | regular =>
    simp only [TowerCheck.toK]
    unfold B1.rischB
    rw [runUW_logTower _ T hT f, runXK_ofQ]
    cases hr : runX T f with
    | int v logs roots =>
      simp only [Exp.ofRunResG, RunResG.toC]
      have hk : checkTowerIntegralK T f ⟨v, logs, roots.map RootSumC.ofQ⟩ =
          checkTowerIntegral T f (certOf v logs roots) :=
        checkTowerIntegralK_ofQ T f (certOf v logs roots)
      by_cases h : checkTowerIntegral T f (certOf v logs roots) = true
      · simp only [h, hk, dite_true]
        rfl
      · have h' : ¬ checkTowerIntegralK T f ⟨v, logs, roots.map RootSumC.ofQ⟩ = true := by
          rw [hk]; exact h
        simp only [h, h']
        rfl
    | no => rfl
    | internalError => rfl
    | notYetImplemented => rfl

end Statements


/-! ## M-1: K1 (`IsQLogForm`) is outside S10 under scope (b)

`runX` (P10) asks no `PLDQ` question and consults no K1 lemma: K1 serves B1's decidedness on exp
levels (S2b). The stage parameter `RunParamsK.stage` and `LI` above have no `IsQLogForm` argument,
and none of S9–S11's hypotheses mention it; `x^c` (`Db = c·x′/x`, `c ∉ ℚ`) is an exp step,
`runXK`'s `.notYetImplemented` branch (S2b). -/

/-- **(proved)** an exp step is outside `runXK` (S2b), whatever the parameters. -/
theorem runXK_exp {K₀' : Type} [Field K₀'] [DecidableEq K₀'] [CharZero K₀']
    (P : RunParamsK K₀') {n : ℕ} (T : TowerK K₀' n) (b : LvlK K₀' n)
    (f : LvlK K₀' (n + 1)) : runXK P (T.snoc (.exp b)) f = .notYetImplemented := rfl

end Risch.S2
