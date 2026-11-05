import Risch.P11b.Spec.ExpLI
import Risch.P11b.Spec.PrimLevel
import Risch.P11b.Spec.BaseLevel
import Risch.P11b.Spec.LogDeriv3Spec
import Risch.P11b.Spec.LiFromParam

/-!
# P11b: the drivers on every regular tower (S1 `drvs_param_spec`, S6 `drvs_li_spec`)

One induction over the tower proves both: a log level's parametric driver uses the level below's
LimitedIntegrate (`paramPrimX_spec'`), and LimitedIntegrate above a non-log level is read off the
same level's parametric driver (`liFromParam_spec`, `paramExpLI_spec`).
-/

universe u

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open scoped Differential

variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

/-- P10's LimitedIntegrate on a log tower satisfies `LiSpec`, with no question. -/
theorem liX_spec {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T) :
    LiSpec T C (fun f w => some (limitedIntegrateX T f w, [])) := by
  intro f w
  letI : Differential (Lvl n) := ⟨T.D⟩
  letI : Differential (MO C n) := ⟨MD C T⟩
  dsimp only
  rcases hl : limitedIntegrateX T f w with ⟨b, c⟩ | _ | _
  · exact limitedIntegrateX_sol T hT hreg f w b c hl
  · exact fun _ => limitedIntegrateX_no T hT hreg f w hl C
  · exact trivial

/-- The exp level's LimitedIntegrate is `liFromParam` of `paramExpLI_spec`'s driver at `f = 0`. -/
theorem drvs_li_exp_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    (drvs orc (T'.snoc (.exp b0))).li f w =
      liFromParam ((show BelowP (T'.snoc (.exp b0)) from fun f _ g =>
        if f = 0 then (paramExpLI (T'.D b0) (drvs orc T').param (fun i => ofL (g i))).map
          fun r => (r.1, r.2.map (PLDQ.lift (.exp b0))) else none) 0 2 ![f, -w]) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hg : (fun i => ofL (![f, -w] i)) = (![ofL f, -ofL w] : Fin 2 → Frac (Lvl n)) := by
    funext i; fin_cases i <;> rfl
  simp only [↓reduceIte, hg]
  rfl

/-- **S1 and S6 together, by induction on the tower.** -/
theorem drvs_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) :
    ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
      BelowSpec T C (drvs orc T).param ∧ LiSpec T C (drvs orc T).li
  | 0, .base, _ => ⟨belowBase_spec C, liX_spec C Tower.base trivial IsRegularTower.base⟩
  | _, .snoc T' (.log u hu), hreg => by
    have hreg' := IsRegularTower.of_snoc hreg
    obtain ⟨hb, hli⟩ := drvs_spec orc hc T' hreg'
    have hld : LdSpec T' (logDeriv3 orc T') := logDeriv3_spec orc hc T' hreg'
    have hP := paramPrimX_spec' T' u hu C hreg (drvs orc T').li hli (logDeriv3 orc T') hld
      (drvs orc T').param hb
    refine ⟨hP, ?_⟩
    by_cases hL : T'.isLogB = true
    · have hT : (T'.snoc (.log u hu)).IsLogTower := (Tower.isLogB_iff T').mp hL
      intro f w
      have e : (drvs orc (T'.snoc (.log u hu))).li f w =
          some (limitedIntegrateX (T'.snoc (.log u hu)) f w, []) := by
        show (if T'.isLogB then _ else _) = _
        rw [if_pos hL]
      rw [e]
      exact liX_spec C _ hT hreg f w
    · intro f w
      have e : (drvs orc (T'.snoc (.log u hu))).li f w =
          liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) := by
        show (if T'.isLogB then _ else _) = _
        rw [if_neg hL]
        rfl
      rw [e]
      exact liFromParam_spec _ C _ hP f w
  | _, .snoc T' (.exp b0), hreg => by
    have hreg' := IsRegularTower.of_snoc hreg
    obtain ⟨hb, -⟩ := drvs_spec orc hc T' hreg'
    refine ⟨paramExpX_spec T' b0 C orc hc hreg (drvs orc T').param hb, fun f w => ?_⟩
    rw [drvs_li_exp_eq]
    exact liFromParam_spec _ C _ (paramExpLI_spec T' b0 C hreg (drvs orc T').param hb) f w

/-- **S1: soundness and conditional spanning, in the model** (statements v4 `drvs_param_spec`). -/
theorem drvs_param_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n)
    {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
      ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i))) :=
  (drvs_spec C orc hc T hreg).1 f M g a qs h

/-- **S6: LimitedIntegrate** (statements v4 `drvs_li_spec`). -/
theorem drvs_li_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match (drvs orc T).li f w with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True :=
  (drvs_spec C orc hc T hreg).2 f w

/-- **A log level** (statements v4 `paramPrimX_spec`): `paramPrimX_spec'` with P9b's `LdSpec` from
`logDeriv3_spec`. -/
theorem paramPrimX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu)))
    (D' : Drv T') (hb : BelowSpec T' C D'.param)
    (hli : ∀ f w, letI : Differential (Lvl n) := ⟨T'.D⟩; letI : Differential (MO C n) := ⟨MD C T'⟩
      match D'.li f w with
      | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
      | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
          ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
      | _ => True) :
    BelowSpec (T'.snoc (.log u hu)) C (fun f _ g =>
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) D'.li (logDeriv3 orc T') D'.param (ofL f) (fun i => ofL (g i))).map
        fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) :=
  paramPrimX_spec' T' u hu C hreg D'.li hli (logDeriv3 orc T')
    (logDeriv3_spec orc hc T' (IsRegularTower.of_snoc hreg)) D'.param hb

end Risch.P11b
