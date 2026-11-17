import Risch.Spec.Tower.Interface
import Risch.Rational.LogDeriv

/-! # Amendment C tests and controls (`rdeE`, `dv`) -/
namespace Risch.S1.TC
open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev B := Tower.base
abbrev Texp : Tower 1 := B.snoc (.exp x0)

theorem x0_ne : x0 ≠ 0 := by decide
theorem ux_ne : Lvl.up x0 ≠ (0 : Lvl 1) := (map_ne_zero _).mpr x0_ne
/-- `ℚ(x)(eˣ)(log x)`: a log step over an exp step, outside P11a's class. -/
abbrev Tnp : Tower 2 := Texp.snoc (.log (Lvl.up x0) ux_ne)

def kind {K : Type} : Option (SolNo K) → String
  | some (.sol _) => "sol" | some .no => "no" | none => "none"

/-! ## Level 0: honest answers accepted, forgeries rejected -/

-- `y′ + y = x + 1`: `y = x` (honest control for the `no` exit, checklist item 3)
#guard rdeELib B 1 (x0 + 1) == some (.sol x0)
#guard LChk B (.rdeE 1 (x0 + 1)) (some (.sol x0))
#guard !LChk B (.rdeE 1 (x0 + 1)) (some .no)                    -- a false `no`
#guard !LChk B (.rdeE 1 (x0 + 1)) (some (.sol 0))               -- degenerate witness `y = 0`
#guard !LChk B (.rdeE 1 (x0 + 1)) (some (.sol (x0 + 1)))        -- a near miss (`y′ + y = x + 2`)
#guard !LChk B (.rdeE 1 (x0 + 1)) none                          -- rule 1
-- `y′ = 1/x` has no solution in `ℚ(x)` (`log x`): the library's `no`, accepted
#guard rdeELib B 0 (1 / x0) == some .no
#guard LChk B (.rdeE 0 (1 / x0)) (some .no)
#guard dvLib B (1 / x0) == some .no
#guard LChk B (.dv (1 / x0)) (some .no)
-- `dv`: `1 = x′`; a correct, NON-CANONICAL solution `x + 5` is accepted (rule 9c (a′)) ...
#guard dvLib B 1 == some (.sol x0)
#guard LChk B (.dv 1) (some (.sol x0))
#guard LChk B (.dv 1) (some (.sol (x0 + 5)))
#guard dvLib B 1 != some (.sol (x0 + 5))
-- ... a wrong one, a false `no` and `none` are not
#guard !LChk B (.dv 1) (some (.sol (2 * x0)))
#guard !LChk B (.dv 1) (some .no)
#guard !LChk B (.dv 1) none
-- `γ = 0` (degenerate input): `y = 0` solves, `no` is rejected
#guard rdeELib B (1 / x0) 0 == some (.sol 0)
#guard LChk B (.rdeE (1 / x0) 0) (some (.sol 0))
#guard !LChk B (.rdeE (1 / x0) 0) (some .no)
#guard dvLib B 0 == some (.sol 0)
#guard !LChk B (.dv 0) (some .no)
-- `β = 0`: `rdeE 0 γ` and `dv γ` ask the same thing and agree in kind
#guard kind (rdeELib B 0 1) == kind (dvLib B 1)
#guard kind (rdeELib B 0 (1 / x0)) == kind (dvLib B (1 / x0))
-- a homogeneous solution exists (`y′ − y/x = 0`, `y = c·x`): every correct `y` is accepted
#guard LChk B (.rdeE (-(1 / x0)) 0) (some (.sol x0))
#guard LChk B (.rdeE (-(1 / x0)) 0) (some (.sol (3 * x0)))
#guard !LChk B (.rdeE (-(1 / x0)) 0) (some .no)

/-! ## Level 1 (`ℚ(x)(eˣ)`, P11a): the exp-level driver -/

-- `y′ + y = x·eˣ`: `y = (x/2 − 1/4)·eˣ`
#guard kind (rdeELib Texp 1 (u x0 * t1)) == "sol"
#guard LChk Texp (.rdeE 1 (u x0 * t1)) (rdeELib Texp 1 (u x0 * t1))
#guard LChk Texp (.rdeE 1 (u x0 * t1)) (some (.sol ((u x0 / 2 - 1 / 4) * t1)))
#guard !LChk Texp (.rdeE 1 (u x0 * t1)) (some (.sol (u x0 * t1)))
#guard !LChk Texp (.rdeE 1 (u x0 * t1)) (some .no)
-- `eˣ/x` is not a derivative in `ℚ(x)(eˣ)` (`Ei`): the library's `no`; `eˣ` is (`(eˣ)′`)
#guard dvLib Texp (u (1 / x0) * t1) == some .no
#guard LChk Texp (.dv (u (1 / x0) * t1)) (some .no)
#guard dvLib Texp t1 == some (.sol t1)
#guard !LChk Texp (.dv t1) (some .no)

/-! ## Outside P11a's class: `no` is never accepted (the library is not specified there) -/

#guard rdeELib Tnp 0 1 == none
#guard dvLib Tnp 1 == none
-- off P11a's class the driver is unspecified: it FAILS on `y′ = 0` (`err`), and answers `y′ + y = 0`
-- and `v′ = 0` (`sol`), which C1/C2 do not pass on
#guard (match rdeXWith combFam Tnp 0 0 with | .err => true | _ => false)
#guard (match rdeXWith combFam Tnp 1 0 with | .sol _ => true | _ => false)
#guard rdeELib Tnp 1 0 == none
#guard (match derivXWith combFam Tnp 0 with | .some _ => true | _ => false)
#guard dvLib Tnp 0 == none
#guard !LChk Tnp (.rdeE 0 1) (some .no)
#guard !LChk Tnp (.dv 1) (some .no)

/-! ## Why `sol` is checked directly, not by recomputation (as `ld`'s `yes`; amendment B H1)

At `ℚ(x)(eˣ)`, `derivExp` with a CHECKED lower answer that is correct but not the library's (`dv 1`
answered `x + 1` instead of `x`) returns a correct solution that differs from `dvLib`'s. A
recomputation check of `sol` would reject what the tree computes under a checked strategy, so
`step_decides` would fail; `rdeExp`'s `b = 0` branch (`cancelExpZeroX`) does the same for `rdeE`. -/

def dvPert : Lvl 0 → Ans3 (Lvl 0) (PLDQ B) := fun γ =>
  Ans3.map (fun v => v + 1) (derivXWith combFam B γ)
-- the perturbed lower answer is checked (semantically)
#guard LChk B (.dv 1) (some (.sol (x0 + 1)))
def dvTop : Ans3 (Lvl 1) (PLDQ Texp) := derivExp B x0 (rdeDWith combFam B).1 dvPert (u 1)
#guard (match dvTop with | .some v => Texp.D v == u 1 | _ => false)          -- correct
#guard (match dvTop, dvLib Texp (u 1) with
  | .some v, some (.sol w) => v != w | _, _ => false)                          -- not the library's
#guard (match dvTop with | .some v => LChk Texp (.dv (u 1)) (some (.sol v)) | _ => false)
def rdeTop : RdeOutX Texp := rdeExp B x0 (combFam B) (rdeDWith combFam B).1 dvPert 0 (u 1)
#guard (match rdeTop, rdeELib Texp 0 (u 1) with
  | .sol v, some (.sol w) => Texp.D v == u 1 && v != w | _, _ => false)

/-! ## The `QLogQ` hypothesis is needed (re-review H1's spy, for `rdeE`)

With a non-ℚ-log coefficient `β = 1/(x² + 1)` at `ℚ(x)(eˣ)`, `rdeExp` asks the `pld` question
`α = 1/(x² + 1)` (cancellation, `b ∈ K`), not of ℚ-log form: with an oracle that decides nothing,
the run cites it. With `β = 1` (ℚ-log) it asks `α = 1`. -/

def orcU : ElemOracleFam := fun _ _ _ => .undecided
def alpha0 (q : PLDQ Texp) : Option (Lvl 0) :=
  if h : q.j = 0 then some (cast (congrArg Lvl h) q.α) else none
def spy (β γ : Lvl 1) : List (Option (Lvl 0)) := match rdeXWith orcU Texp β γ with
  | .undecided qs => qs.map alpha0
  | _ => []
#guard (spy (u (1 / (x0 ^ 2 + 1))) (u 1)).contains (some (1 / (x0 ^ 2 + 1)))
#guard !(spy (u 1) (u (1 / x0))).contains (some (1 / (x0 ^ 2 + 1)))

-- `libKind`'s new cases: the library answers these questions uncited (P11a, ℚ-log `β`)
#guard libKind B (.rdeE 1 x0) == some true
#guard libKind B (.dv (1 / x0)) == some true
#guard libKind Texp (.rdeE 1 (u x0 * t1)) == some true
#guard libKind Texp (.dv (u (1 / x0) * t1)) == some true
#guard libKind Tnp (.rdeE 0 1) == none

/-! ## Statements -/

/-- `rdeE`'s and `dv`'s accepted `no` is the library's (canonical, rule 9c (a)). -/
theorem rdeE_dv_no_canonical {n : ℕ} (T : Tower n) (β γ : Lvl n) :
    (LChk T (.rdeE β γ) (some .no) = true → rdeELib T β γ = some .no) ∧
      (LChk T (.dv γ) (some .no) = true → dvLib T γ = some .no) := by
  constructor <;> intro h <;> simpa [LChk] using h

theorem B_logBelowExp : B.IsLogBelowExp := (isLogBelowExpB_iff B).mp rfl

/-- **The meanings are not vacuous** (item 12): a false solution, a false `no` and `none` are not
true answers at level 0. -/
theorem rdeE_ok_nonvacuous : ¬ LOk.{0} B (.rdeE 1 x0) (some (.sol 0)) ∧
    ¬ LOk.{0} B (.rdeE 1 x0) (some .no) ∧ ¬ LOk.{0} B (.rdeE 1 x0) none := by
  have hD : B.D x0 = 1 := Tower.D_base_x
  have hx : B.D (x0 - 1) + 1 * (x0 - 1) = x0 := by
    rw [map_sub, hD, B.D.map_one_eq_zero]; ring
  refine ⟨fun h => ?_, fun h => h IsRegularTower.base ⟨x0 - 1, hx⟩,
    fun h => h IsRegularTower.base B_logBelowExp⟩
  have h' : B.D 0 + 1 * 0 = x0 := h
  rw [map_zero] at h'
  exact x0_ne (by simpa using h'.symm)

theorem dv_ok_nonvacuous : ¬ LOk.{0} B (.dv 1) (some (.sol 0)) ∧
    ¬ LOk.{0} B (.dv 1) (some .no) ∧ ¬ LOk.{0} B (.dv 1) none := by
  have hx : B.D x0 = 1 := Tower.D_base_x
  refine ⟨fun h => ?_, fun h => h IsRegularTower.base ⟨x0, hx⟩,
    fun h => h IsRegularTower.base B_logBelowExp⟩
  have h' : B.D 0 = (1 : Lvl 0) := h
  rw [map_zero] at h'
  exact zero_ne_one h'

/-- `Pess` is `False` for both classes (CP7/CP8: `Pess := True` would let a passed-through question
claim a negative). -/
theorem rdeE_dv_pess_false : ¬ LPess.{0} B (.rdeE 1 x0) ∧ ¬ LPess.{0} B (.dv 1) :=
  ⟨fun h => h, fun h => h⟩

/-- `Pess := False` is faithful: every `rdeE`/`dv` question has a true answer (C8). -/
example {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (β γ : Lvl n) :
    (∃ a, LOk.{0} T (.rdeE β γ) a) ∧ ∃ a, LOk.{0} T (.dv γ) a :=
  ⟨levelClass_okComplete.{0} T hreg (.rdeE β γ), levelClass_okComplete.{0} T hreg (.dv γ)⟩

/-! ## v2 (review H1): `step_decides` assumes `QLogQ`; the reviewer's contradiction as a control

`no_question_free_open` (the reviewer's `Off.lean`, now with the `QLogQ` hypothesis that
`step_decides` takes): at a regular step, a `QLogQ` question whose library kind is `none` cannot
have a question-free tree. Off P11a's class `rdeE`/`dv` questions fail `QLogQ`
(`rdeE_dv_off_not_qlogq`), so `step_decides` no longer applies to them and a question-free `.open_`
tree, which `refines` asks for (`libKind_off`), is allowed. `Tnp` is such a step and is regular. -/

/-- A `QLogQ` question with library kind `none` has no question-free tree in any `P11bLevel`. -/
theorem no_question_free_open (L : P11bLevel.{0}) {n : ℕ} (T : Tower n) (s : Step n)
    (hreg : IsRegularTower (T.snoc s)) (q : LQ (n + 1)) (hqq : QLogQ (T.snoc s) q)
    (hq : ∀ η α, q ≠ LQ.pld η α) (hlib : libKind (T.snoc s) q = none)
    (r : IOut ((levelClass.{0} (T.snoc s)).A q)) (hr : L.step T s q = .ret r) : False := by
  have href := L.refines (T.snoc s) hreg q
  have hc : implComp L.toLevelImpl (T.snoc s) q = .ret r := by
    show flatten (implComp L.toLevelImpl T) (L.step T s q) = .ret r
    rw [hr]; rfl
  rw [hc, hlib] at href
  have hd := L.step_decides T s hreg q hqq hq (fun _ => none) (fun _ _ h => by cases h)
    (by intro q' hq'; rw [hr] at hq'; cases hq')
  rw [hr] at hd
  rcases hd with ⟨a, ha, -⟩ | ha <;> simp [Prog.eval] at ha <;> subst ha <;> cases href

/-- Off P11a's class every `rdeE`/`dv` question has library kind `none` ... -/
theorem libKind_off {n : ℕ} (T : Tower n) (h : T.isLogBelowExpB = false) (β γ : Lvl n) :
    libKind T (.rdeE β γ) = none ∧ libKind T (.dv γ) = none := by
  simp [libKind, rdeELib, dvLib, h]

/-- ... and fails `QLogQ` (v2: `IsLogBelowExp` folded in), so `step_decides` does not apply. -/
theorem rdeE_dv_off_not_qlogq {n : ℕ} (T : Tower n) (h : T.isLogBelowExpB = false) (β γ : Lvl n) :
    ¬ QLogQ T (.rdeE β γ) ∧ ¬ QLogQ T (.dv γ) := by
  have hn : ¬ T.IsLogBelowExp := fun h' => by rw [(isLogBelowExpB_iff T).mpr h'] at h; cases h
  exact ⟨fun hq => hn hq.1, fun hq => hn hq⟩

/-- **Re-check L1 (the reviewer's `SDQ.lean`): CP16's control by meaning.** The off-class `.open_`
tree that `refines` asks for satisfies `StepDecidesQ` (it would fail without the `QLogQ`
antecedent) ... -/
theorem open_ok_off : StepDecidesQ.{0} Texp (.log (Lvl.up x0) ux_ne) (.rdeE 1 1) (.ret .open_) :=
  fun h => absurd h (rdeE_dv_off_not_qlogq Tnp rfl 1 1).1

/-- ... and the mutant's form (no `QLogQ` antecedent) is false for that tree. -/
theorem open_bad_mut : ¬ ((∀ η α, (LQ.rdeE 1 1 : LQ 2) ≠ LQ.pld η α) → ∀ σ, Checked σ →
    DecisiveOn σ (Prog.ret (P := levelClass.{0} Texp)
      (IOut.open_ (A := (levelClass.{0} Tnp).A (.rdeE 1 1)))) →
    (∃ a, (Prog.ret (P := levelClass.{0} Texp)
      (IOut.open_ (A := (levelClass.{0} Tnp).A (.rdeE 1 1)))).eval σ = .ans a ∧
      (levelClass.{0} Tnp).chk (.rdeE 1 1) a = true) ∨
    (Prog.ret (P := levelClass.{0} Texp)
      (IOut.open_ (A := (levelClass.{0} Tnp).A (.rdeE 1 1)))).eval σ = .no) := by
  intro h
  rcases h (by intro _ _ h; cases h) (fun _ => none) (fun _ _ h => by cases h) (by intro _ h; cases h)
    with ⟨a, ha, -⟩ | ha <;> simp [Prog.eval] at ha

-- The off-class case is real: `Tnp` is outside P11a's class and passes the tower check.
#guard Tnp.isLogBelowExpB == false
#guard (match risch Tnp 0 with | .invalidTower _ => false | _ => true)
example : ¬ QLogQ Tnp (.rdeE 1 1) := (rdeE_dv_off_not_qlogq Tnp rfl 1 1).1

/-- On P11a towers the questions P11a asks keep `QLogQ` (ℚ-log `β = 1` at `ℚ(x)(eˣ)`; `dv`
anywhere in the class): the hypothesis loses nothing there. -/
example : QLogQ Texp (.rdeE 1 (u x0 * t1)) ∧ QLogQ Texp (.dv (u (1 / x0) * t1)) := by
  have hT : Texp.IsLogBelowExp := (isLogBelowExpB_iff Texp).mp rfl
  refine ⟨⟨hT, ?_⟩, hT⟩
  have h1 : Texp.D (Lvl.up x0) = 1 := by
    rw [Tower.D_up, Tower.D_base_x, map_one]
  have := rdeCoeff_qlog Texp (Lvl.up x0) []
  simpa [rdeCoeff, h1] using this

end Risch.S1.TC
