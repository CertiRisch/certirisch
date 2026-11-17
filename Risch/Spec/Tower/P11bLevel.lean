import Risch.Spec.Tower.RdeExpObl
import Risch.Spec.Tower.Invariance
import Risch.Spec.Tower.Obligations

/-!
# The integrator's transcendental core (S1), M3: the implementations of `p11bLevel`

The per-class implementations of a level's questions (E4's `LevelImpl.base`/`step`), built from the
trees of M2 and M3 (`Core`, `Steps`, `Drivers`, `RdeExp`): at each step, the tree of the body the
library runs for that class on that tower (`runUW`, `drvs`, `logDeriv3`, `rdeXWith`/`derivXWith`),
with an `IOut` wrapper per class. Where the library asks nothing at a level (level 0, `runX` and
`limitedIntegrateX` on log towers, P11a's log levels for `rdeE`/`dv`, `rdeE`/`dv` off P11a's class)
the implementation is the library's own answer, `libOut`.

**The wrappers** (ADR 0034 D5: an implementation returns a checked-or-not answer, an explicit `no`
justified by `ImplSound`, or `open`): an answer that cites no question is `.ans`; `int`'s, `li`'s
and `rde`'s uncited `no` is `.no` (their `Pess` is the every-model negative); `prde`/`ld`/`rdeE`/`dv`
have `Pess := False`, so their `no` is an ANSWER (`ld`'s, `rdeE`'s, `dv`'s `some .no`, checked by
recomputation) and they never return `.no`; anything cited, failed or not implemented is `.open_`
(passed through, cited by the composed run).

ADR 0036 (signed off by the lead 2026-11-16), M3; amendments B (§13) and C (§14).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde
open CompPoly (CPolynomial)
open scoped Differential

universe u

/-! ## The wrappers -/

section Wrap

variable {n : ℕ} {T : Tower n} {Q : Type}

/-- `int`: a run's result. -/
def intOut {a : Lvl n} : RunResU T → IOut (Option (TowerIntegralCert T a))
  | .int v logs roots => .ans (some ⟨v, logs, roots⟩)
  | .no => .no
  | _ => .open_

/-- `li`: LimitedIntegrate's answer (a `no` only when it cites nothing). -/
def liOut : Option (LIAnswer (Lvl n) × List Q) → IOut (Option (Lvl n × Lvl n))
  | some (.sol b c, _) => .ans (some (b, c))
  | some (.no, []) => .no
  | _ => .open_

/-- `rde`: the RDE's answer (`rdeFromParam` says `no` only when it cites nothing). -/
def rdeOut : RdeOutX T → IOut (Option (Lvl n))
  | .sol y => .ans (some y)
  | .no => .no
  | _ => .open_

/-- `prde`: an uncited basis. -/
def prdeOut {M : ℕ} : Option (ParamRdeAns (Lvl n) M × List Q) → IOut (Option (ParamRdeAns (Lvl n) M))
  | some (a, []) => .ans (some a)
  | _ => .open_

/-- `ld`: an uncited answer (its `no` is an answer, `Pess := False`). -/
def ldOut : Option (LogDerivAns (Lvl n) × List Q) → IOut (Option (LogDerivAns (Lvl n)))
  | some (a, []) => .ans (some a)
  | _ => .open_

/-- `rdeE`: P11a's RDE answer (`no` is an answer). -/
def rdeEOut : RdeOutX T → IOut (Option (SolNo (Lvl n)))
  | .sol y => .ans (some (.sol y))
  | .no => .ans (some .no)
  | _ => .open_

/-- `dv`: P11a's derivative answer (`no` is an answer). -/
def dvOut : Ans3 (Lvl n) Q → IOut (Option (SolNo (Lvl n)))
  | .some v => .ans (some (.sol v))
  | .none => .ans (some .no)
  | .undecided _ => .open_

end Wrap

/-! ## The library's answer, as an implementation that asks nothing -/

/-- **The library's outcome on a level question, wrapped** (level 0, and the levels where the
library asks nothing below). -/
def libOut {n : ℕ} (T : Tower n) : (q : LQ n) → IOut (LA T q)
  | .int a => intOut (runUW combFam T a)
  | .li α η => liOut ((drvs combFam T).li α η)
  | .rde c hs g' => rdeOut (rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g')
  | .pld _ _ => .open_
  | .prde g M rhs => match prdeLib T g M rhs with
    | some a => .ans (some a)
    | none => .open_
  | .ld α => match ldLib T α with
    | some a => .ans (some a)
    | none => .open_
  | .rdeE β γ => rdeELeaf T β γ
  | .dv γ => dvLeaf T γ

/-! ## The trees at a step -/

section Step

variable {n : ℕ} (T : Tower n)

/-- The step's parametric RDE tree (`drvs`'s `param` at `T.snoc s`), asking one level down. -/
def paramT : (s : Step n) → Lvl (n + 1) → (M : ℕ) → (Fin M → Lvl (n + 1)) →
    Prog (levelClass.{u} T) (Option (ParamRdeAns (Lvl (n + 1)) M × List (PLDQ (T.snoc s))))
  | .log u hu, f, _, g =>
    letI : Differential (Lvl n) := ⟨T.D⟩
    paramPrimXProg (Q := PLDQ (T.snoc (.log u hu))) (fun {_} => askPrde T) (fun {_} => askLiT T)
      (fun {_} => askLdT T) (T.D u / u) (ofL f) (fun i => ofL (g i))
  | .exp b0, f, _, g => paramExpXProg T b0 (fun {_} => askPldT T) (fun {_} => askPrde T) f g

/-- **The implementation of a step's questions** (`LevelImpl.step`). -/
def stepImpl : (s : Step n) → Impl (levelClass.{u} T) (levelClass.{u} (T.snoc s))
  | .log u hu, q => match q with
    | .int a =>
      if T.isLogB then .ret (libOut (T.snoc (.log u hu)) (.int a)) else
      (stepLogWProg T u hu (fun {_} => askLiT T) (fun {_} => askIntT T) a).bind
        fun r => .ret (intOut r)
    | .li α η =>
      if T.isLogB then .ret (libOut (T.snoc (.log u hu)) (.li α η)) else
      (liFromParamProg (paramT T (.log u hu) 0 2 ![α, -η])).bind fun r => .ret (liOut r)
    | .rde c hs g' =>
      (rdeFromParamProg (paramT T (.log u hu)) (rdeCoeff (T.snoc (.log u hu)) c hs) g').bind
        fun r => .ret (rdeOut r)
    | .pld _ _ => .ret .open_
    | .prde g M rhs => (paramT T (.log u hu) g M rhs).bind fun r => .ret (prdeOut r)
    | .ld α => (ldLogProg T u hu (fun {_} => askLdT T) α).bind fun r => .ret (ldOut r)
    | .rdeE β γ => .ret (rdeELeaf (T.snoc (.log u hu)) β γ)
    | .dv γ => .ret (dvLeaf (T.snoc (.log u hu)) γ)
  | .exp b0, q => match q with
    | .int a =>
      if (T.snoc (.exp b0)).isLogBelowExpB then
        (stepExpRProg T b0 (fun {_} => askRdeET.{u} T b0) (fun {_} => askIntT T) a).bind
          fun r => .ret (intOut r)
      else
        (stepExpRProg T b0 (fun {_} => askRdeT T b0) (fun {_} => askIntT T) a).bind
          fun r => .ret (intOut r)
    | .li α η =>
      letI : Differential (Lvl n) := ⟨T.D⟩
      (liFromParamProg (coreGProg (Q := PLDQ (T.snoc (.exp b0))) (fun {_} => askPrde T) .exp (T.D b0) 0
          ![ofL α, -ofL η] (liReduceExp (T.D b0) ![ofL α, -ofL η]))).bind
        fun r => .ret (liOut r)
    | .rde c hs g' =>
      (rdeFromParamProg (paramT T (.exp b0)) (rdeCoeff (T.snoc (.exp b0)) c hs) g').bind
        fun r => .ret (rdeOut r)
    | .pld _ _ => .ret .open_
    | .prde g M rhs => (paramT T (.exp b0) g M rhs).bind fun r => .ret (prdeOut r)
    | .ld α => (ldExpProg T b0 (fun {_} => askPldT T) α).bind fun r => .ret (ldOut r)
    | .rdeE β γ =>
      if (T.snoc (.exp b0)).isLogBelowExpB then
        (rdeExpProg T b0 (pldT.{u} T) (rdeET.{u} T) (dvT.{u} T) β γ).bind
          fun r => .ret (rdeEOut r)
      else .ret .open_
    | .dv γ =>
      if (T.snoc (.exp b0)).isLogBelowExpB then
        (derivExpProg T b0 (rdeET.{u} T) (dvT.{u} T) γ).bind fun r => .ret (dvOut r)
      else .ret .open_

end Step

/-- **Level 0's implementation** (`LevelImpl.base`): the library's answer, computed. -/
def baseImpl : Impl emptyClass (levelClass.{u} Tower.base) := fun q => .ret (libOut Tower.base q)

/-! ## The `pld` leaves are passed through (sanity check) -/

theorem stepImpl_pld_open {n : ℕ} (T : Tower n) (s : Step n) (η α : Lvl (n + 1))
    (σ : Strategy (levelClass.{u} T)) : (stepImpl.{u} T s (LQ.pld η α)).eval σ = .open_ := by
  cases s <;> rfl

theorem baseImpl_pld_open (η α : Lvl 0) (σ : Strategy emptyClass) :
    (baseImpl.{u} (LQ.pld η α)).eval σ = .open_ := rfl

end Risch.S1
