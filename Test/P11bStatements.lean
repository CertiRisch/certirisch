import Risch

/-!
# P11b statements v4, machine-checked against the proofs

The signed-off statements (ADR 0005 Appendix L.4, `~/scratch/p11b/stmts/Statements.lean`), copied
verbatim, each placeholder proof replaced by the proved lemma of `Risch/P11b/`. If a proved lemma ever stops
matching the signed-off text, this file stops compiling. The draft's own `OracleCorrectAll` and
`BelowSpec` are kept: they are definitionally the repository's, which the proofs use.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Risch.P11b
open scoped Differential

universe u

namespace Risch.Test.P11bStatements

/-! ## The oracle on every regular tower (decision 6, unchanged from v2) -/

def OracleCorrectAll (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

theorem OracleCorrectAll.toOracleCorrect {orc : ElemOracleFam} (h : OracleCorrectAll orc) :
    OracleCorrect orc := fun T _ hreg η α hη => h T hreg η α hη

theorem expFam_correct_all : OracleCorrectAll expFam := (_root_.Risch.P11b.expFam_correct_all)
theorem trueOracle_correct_all : OracleCorrectAll trueOracle := (_root_.Risch.P11b.trueOracle_correct_all)

/-! ## The parametric driver (draft `paramRdeXWith_spec`, `_ne_fail`, `_cited`, `_logTower`) -/

/-- **S1: soundness and conditional spanning, in the model** (as draft v2's `ParamSpecM`). An
answer always passes the check. If every cited question fails, it spans. -/
theorem drvs_param_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl n)
    {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
      ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i))) := (_root_.Risch.P11b.drvs_param_spec C orc hc T hreg f g a qs h)

/-- **S2: totality** (L-5): the driver never fails on a regular tower. -/
theorem drvs_param_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    (drvs orc T).param f M g ≠ none := (_root_.Risch.P11b.drvs_param_ne_none orc hc T hreg f g)

/-- **S3: every cited question was left undecided by the oracle** (rule 9c with the body
equations). -/
theorem drvs_param_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ}
    (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : ∀ q ∈ qs, CitedBy orc q := (_root_.Risch.P11b.drvs_param_cited orc T f g a qs h)

/-- **S4: on log towers the driver asks nothing.** -/
theorem drvs_param_logTower (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : qs = [] := (_root_.Risch.P11b.drvs_param_logTower orc T hT f g a qs h)

/-- **S5a: the exp front end's questions are the run's own** (draft `paramExp_questions`, L-2;
review M-2). Every question of `paramExpX0 … f g` is the p.221 question with `α = F.alphaSD` and
bound `F.n0`, or the p.229 question with `α = (expBD F nS).alphaDB` and bound `(expBD F nS).nD0`,
where `F = expND f g` and `nS` is `sdStage`'s bound, each left undecided by the oracle; or a lift
of a question one level down. Every `α` and bound is computed from `f`, `g` (rule 9c). -/
theorem paramExpX0_questions (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1))
    (a : ParamRdeAns (Frac (Lvl n)) M) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    ∃ F : ExpND n M, expND T' b0 f g = some F ∧ ∀ q ∈ qs,
      (∃ α, F.alphaSD = some α ∧ orc T' (T'.D b0) α = .undecided ∧
          q = askAt T' b0 α .pSpecialDenom F.n0) ∨
      (∃ nS qs₁ α, sdStage orc T' b0 F = some (nS, qs₁) ∧
          (expBD T' b0 F nS).alphaDB = some α ∧ orc T' (T'.D b0) α = .undecided ∧
          q = askAt T' b0 α .pDegreeBound (expBD T' b0 F nS).nD0) ∨
      (∃ q₀ : PLDQ T', q = q₀.lift (.exp b0)) := (_root_.Risch.P11b.paramExpX0_questions orc T' b0 below f g a qs h)

/-- **S5b: weak normalization passes the questions through** (review M-2): they are the inner
driver's questions on `(f, g)` (`q = 1`) or on the normalized `(f − Dq/q, q·g)`, with the
computed `q`. -/
theorem viaWeak_questions {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ a₀, (q = 1 ∧ solve f g = some (a₀, qs)) ∨
      (q ≠ 1 ∧ solve (f - (Run.ofP q)′ / Run.ofP q) (fun i => Run.ofP q * g i) = some (a₀, qs)) :=
  (_root_.Risch.P11b.viaWeak_questions tp q solve f g a qs h)

/-- **S5c: `paramExpX` is `paramExpX0` after `viaWeak`, with `q = weakNormWit`'s** (by definition). -/
theorem paramExpX_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1)) :
    paramExpX orc T' b0 below f g =
      (letI : Differential (Lvl n) := ⟨T'.D⟩
      viaWeak (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (weakNormWit (T'.D b0) (ofL f)).1
        (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i)))
        (ofL f) (fun i => ofL (g i))) := rfl

/-! ## Stage statements (checklist item 4: every stage reached on the new class has a lemma) -/

/-- **The contract of a level's parametric driver** (S1's conclusion as a hypothesis for the level
above). -/
def BelowSpec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (P : BelowP T) : Prop :=
  letI : Differential (MO C n) := ⟨MD C T⟩
  ∀ (f : Lvl n) (M : ℕ) (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T)),
    P f M g = some (a, qs) →
      (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
        ((∀ q ∈ qs, ¬ q.Holds) →
          (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i)))

/-- **The base level** (`baseParamW`, p.219, p.228, Thm 6.1.1): the base case of S1. -/
theorem belowBase_spec (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    BelowSpec Tower.base C belowBase := (_root_.Risch.P11b.belowBase_spec C)

/-- **An exp level** (`paramExpX`: weak normalization, p.219, p.221, p.229, the core with
NoCancel1 or the rounds (7.23)), given the level below's contract and a correct oracle. -/
theorem paramExpX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (below : BelowP T') (hb : BelowSpec T' C below) :
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g => paramExpX orc T' b0 below f g) := (_root_.Risch.P11b.paramExpX_spec T' b0 C orc hc hreg below hb)

/-- **LimitedIntegrateReduce at an exp level** (`paramExpLI`, p.248, Cor. 7.2.1): the `f = 0`
driver without questions at that level. -/
theorem paramExpLI_spec {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (below : BelowP T') (hb : BelowSpec T' C below) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g =>
      if f = 0 then (paramExpLI (T'.D b0) below (fun i => ofL (g i))).map fun r =>
        (r.1, r.2.map (PLDQ.lift (.exp b0))) else none) := (_root_.Risch.P11b.paramExpLI_spec T' b0 C hreg below hb)

/-- **A log level** (`paramPrimX`: weak normalization, p.219, p.227 with LimitedIntegrate and P9b
one level down, the core with NoCancel1 or the rounds (7.22)). -/
theorem paramPrimX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (D' : Drv T') (hb : BelowSpec T' C D'.param)
    (hli : ∀ f w, letI : Differential (Lvl n) := ⟨T'.D⟩; letI : Differential (MO C n) := ⟨MD C T'⟩
      match D'.li f w with
      | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
      | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
          ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
      | _ => True) :
    BelowSpec (T'.snoc (.log u hu)) C (fun f _ g =>
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) D'.li (logDeriv3 orc T') D'.param (ofL f) (fun i => ofL (g i))).map
        fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) := (_root_.Risch.P11b.paramPrimX_spec C orc hc T' u hu hreg D' hb hli)

/-- **LimitedIntegrate from a parametric answer** (Cor. 7.2.1, `liFromParam`). -/
theorem liFromParam_spec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match liFromParam (P 0 2 ![f, -w]) with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := (_root_.Risch.P11b.liFromParam_spec T C P hP f w)

/-- **The RDE from the parametric driver** (`rdeFromParam`, H-3): P11a's `RdeSpec` on every
regular tower. -/
theorem rdeFromParam_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f g : Lvl n) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    match rdeFromParam P f g with
    | .sol y => T.D y + f * y = g
    | .no => ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g)
    | .err => True := (_root_.Risch.P11b.rdeFromParam_spec T hreg C P hP f g)

/-- **A log step over a non-log level** (`stepLogW`; Thm 5.8.1 with the 3-valued IPP). -/
theorem stepLogW_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.log u hu))⟩
    match stepLogW T' u hu (drvs orc T').li (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := (_root_.Risch.P11b.stepLogW_spec C orc hc T' u hu hreg f)

/-- **An exp step over a non-P11a level** (`stepExpR` with `rdeFromParam`; Thm 5.9.1). -/
theorem stepExpR_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    match stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := (_root_.Risch.P11b.stepExpR_spec C orc hc T' b0 hreg f)

/-! ## LimitedIntegrate and P9b (draft `limInt3With_exp_noQuestion`, `logDeriv3With_spec`) -/

/-- **S6: LimitedIntegrate.** A solution is checked. A "no" whose questions all fail is a true
"no" in the model. -/
theorem drvs_li_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match (drvs orc T).li f w with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := (_root_.Risch.P11b.drvs_li_spec C orc hc T hreg f w)

/-- **S7: LimitedIntegrate at an exp level asks no question there** (M-2). -/
theorem drvs_li_exp_noQuestion (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) (r : LIAnswer (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : (drvs orc (T'.snoc (.exp b0))).li f w = some (r, qs)) : ∀ q ∈ qs, q.j < n := (_root_.Risch.P11b.drvs_li_exp_noQuestion orc T' b0 f w r qs h)

/-- **S8: P9b, 3-valued** (decision 5, H-3). A `yes` is a solution. A `no` whose questions all fail
is a true `no` in `Lvl`. -/
theorem logDeriv3_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (α : Lvl n) :
    match logDeriv3 orc T α with
    | some (.yes z, _) => z ≠ 0 ∧ α = T.D z / z
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z
    | none => True := (_root_.Risch.P11b.logDeriv3_spec orc hc T hreg α)

/-- **S6b: LimitedIntegrate never fails on a regular tower** (review M-1): it returns an answer,
and never `.fail`. At an exp level this is `paramExpLI`'s totality. -/
theorem drvs_li_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f w : Lvl n) :
    ∃ r qs, (drvs orc T).li f w = some (r, qs) ∧ r ≠ .fail := (_root_.Risch.P11b.drvs_li_total orc hc T hreg f w)

/-- **S8b: P9b never fails on a regular tower** (review M-1). -/
theorem logDeriv3_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n) : logDeriv3 orc T α ≠ none := (_root_.Risch.P11b.logDeriv3_ne_none orc hc T hreg α)

/-- **S8c: P9b's question at an exp level is the run's own** (review M-2): `α₀ = ldAlpha0 α`,
computed from `α`, left undecided by the oracle, at site `.logDeriv` with bound `0`. -/
theorem logDeriv3_exp_questions (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (α : Lvl (n + 1)) (r : LogDerivAns (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : logDeriv3 orc (T'.snoc (.exp b0)) α = some (r, qs)) :
    ∀ q ∈ qs, ∃ α₀, ldAlpha0 T' b0 α = some α₀ ∧ orc T' (T'.D b0) α₀ = .undecided ∧
      q = askAt T' b0 α₀ .logDeriv 0 := (_root_.Risch.P11b.logDeriv3_exp_questions orc T' b0 α r qs h)

/-! ## Proof obligations named by the review (L-1, L-2) -/

/-- **The selecting solve stays in the constants** (review L-1): a solution of a system whose
matrix and right side are constants is constant. Used for the `.sol` arms of S6,
`liFromParam_spec`, `rdeFromParam_spec` and `runUW_int_check`. -/
theorem solveSel_const {K : Type} [Field K] [DecidableEq K] [Differential K] (ι : ℚ →+* K)
    (toQ : K → Option ℚ) (m k : ℕ) (A : Array (Array K)) (u : Array K)
    (hA : ∀ row ∈ A, ∀ c ∈ row, c′ = 0) (hu : ∀ c ∈ u, c′ = 0) (x : Array K)
    (h : Risch.Linear.solveSel ι toQ m k A u = .inl x) : ∀ c ∈ x, c′ = 0 := (_root_.Risch.P11b.solveSel_const ι toQ m k A u hA hu x h)

/-- **The element-form question descends from the model** (review L-2): on a regular tower,
`α = m·η + Dz/z` has a solution in `MO C n` iff it has one in `Lvl n` (as `rde_baseChange`). With
`η = 0` it is the log-derivative question of `logDeriv3_spec`. -/
theorem isExpLogDerivElt_emb_iff {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (η α : Lvl n) :
    (letI : Differential (MO C n) := ⟨MD C T⟩; IsExpLogDerivElt (emb C n η) (emb C n α)) ↔
      (letI : Differential (Lvl n) := ⟨T.D⟩; IsExpLogDerivElt η α) := (_root_.Risch.P11b.isExpLogDerivElt_emb_iff T hreg C η α)

/-! ## The run (draft `runUWith'_*`) -/

theorem runUW_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (f : Lvl n) : runUW orc T f = runUWith orc T f := (_root_.Risch.P11b.runUW_of_logBelowExp orc T hT f)

/-- **S9: totality.** -/
theorem runUW_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) :
    runUW orc T f ≠ .internalError ∧ runUW orc T f ≠ .notYetImplemented := (_root_.Risch.P11b.runUW_total orc hc T hreg f)

theorem runUW_no (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (h : runUW orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := (_root_.Risch.P11b.runUW_no C orc hc T hreg f h)

theorem runUW_undecided (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := (_root_.Risch.P11b.runUW_undecided C orc hc T hreg f qs h)

theorem runUW_int_check (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
    (h : runUW orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := (_root_.Risch.P11b.runUW_int_check orc T f v logs roots h)

theorem runUW_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUW orc T f ≠ .undecided qs := (_root_.Risch.P11b.runUW_decided orc hd T f qs)

theorem runUW_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs) : ∀ q ∈ qs, CitedBy orc q := (_root_.Risch.P11b.runUW_cited orc T f qs h)

/-! ## Headlines (decision 4: `hT` dropped; the totality headline is new) -/

theorem risch'_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch' T f).Holds ρ := (_root_.Risch.P11b.risch'_sound T hreg f ρ)

/-- **The totality headline** (decision 4). -/
theorem risch'_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch' T f ≠ .unknown .notYetImplemented ∧ risch' T f ≠ .unknown .internalError := (_root_.Risch.P11b.risch'_ne_internal T hreg f)

theorem risch'_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := (_root_.Risch.P11b.risch'_unknown_sound T hreg f qs hne h hno ρ)

theorem risch'_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := (_root_.Risch.P11b.risch'_unknown_iff T hreg f qs hne h ρ)

theorem risch'_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := (_root_.Risch.P11b.risch'_cited_undecided T f qs hne h)

theorem trueOracle_agree' {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    ((∃ v logs roots, runUW expFam T f = .int v logs roots) →
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots) ∧
    (runUW expFam T f = .no → runUW trueOracle T f = .no) := (_root_.Risch.P11b.trueOracle_agree' T hreg f)

end Risch.Test.P11bStatements

