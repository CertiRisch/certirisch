import Risch.Spec.Tower.Steps
import Risch.Rational.LogDeriv

/-! # ADR 0036 M2 tests: the steps' and wrappers' trees (`stepExpR`, `stepLogW`, `ippLoop3`,
`liFromParam`, `rdeFromParam`)

Each tree on an honest end-to-end input, under the library's answers as a strategy (`σlib`):
it evaluates to the library run and asks the body's questions in the body's order. Each has a
near-honest negative control (CLAUDE.md items 9b, 12): a forged answer next to the honest one,
rejected by the checker, that changes the tree's result (so the tree consumes the answer), or a
mutant tree asking a shifted question, which differs from the library. -/

namespace Risch.S1.TS

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev t2 : Lvl 2 := LvlK.t 1
abbrev u2 (a : Lvl 1) : Lvl 2 := LvlK.up a
abbrev B := Tower.base

theorem x0_ne : x0 ≠ 0 := by decide
theorem ux_ne : Lvl.up x0 ≠ (0 : Lvl 1) := (map_ne_zero _).mpr x0_ne

abbrev Texp : Tower 1 := B.snoc (.exp x0)
abbrev Tlog : Tower 1 := B.snoc (.log x0 x0_ne)

/-- The library's answers at a level as a strategy: checked answers, negatives passed through. -/
def σlib {n : ℕ} (T : Tower n) : Strategy (levelClass.{0} T) := fun q => match q with
  | .li α η => match (drvs combFam T).li α η with
    | some (.sol b c, _) => some (some (b, c))
    | _ => none
  | .rde c hs g' => match rdeFromParam (drvs combFam T).param (rdeCoeff T c hs) g' with
    | .sol y => some (some y)
    | _ => none
  | .int a => match runUW combFam T a with
    | .int v logs roots => some (some ⟨v, logs, roots⟩)
    | _ => none
  | .ld α => (ldLib T α).map some
  | .prde g M rhs => (prdeLib T g M rhs).map some
  | _ => none

/-- `σ` with one question answered differently. -/
def σwith {n : ℕ} {T : Tower n} (σ : Strategy (levelClass.{0} T)) (q : LQ n)
    (a : (levelClass.{0} T).A q) : Strategy (levelClass.{0} T) := fun (q' : LQ n) =>
  if h : q' = q then h ▸ some a else σ q'

def rv {n : ℕ} {T : Tower n} : RunResU T → String × Option (Lvl n)
  | .int v _ _ => ("int", some v) | .no => ("no", none) | .undecided _ => ("und", none)
  | .internalError => ("err", none) | .notYetImplemented => ("nyi", none)

def dv {n : ℕ} {T : Tower n} : RdeOutX T → String × Option (Lvl n)
  | .sol y => ("sol", some y) | .no => ("no", none) | .undecided _ => ("und", none)
  | .err => ("err", none)

def lv {n : ℕ} {Q : Type} : Option (LIAnswer (Lvl n) × List Q) → String × Option (Lvl n × Lvl n)
  | some (.sol b c, _) => ("sol", some (b, c)) | some (.no, _) => ("no", none)
  | some (.fail, _) => ("fail", none) | none => ("none", none)

def nm {n : ℕ} (q : LQ n) : String := match q with
  | .li .. => "li" | .ld .. => "ld" | .prde _ M _ => s!"prde{M}" | .rde .. => "rde"
  | .int .. => "int" | .pld .. => "pld" | .rdeE .. => "rdeE" | .dv .. => "dv"

/-! ## `stepExpR` at `ℚ(x)(eˣ)`: `∫ x·eˣ = (x − 1)·eˣ` asks `rde (1·x) [] x`, then `int` -/

def eT (f : Lvl 1) := stepExpRProg B x0 (fun {_} => askRdeT B x0) (fun {_} => askIntT B) f
def eL (f : Lvl 1) := stepExpR B x0 (rdeFromParam (drvs combFam B).param) (runUW combFam B) f
abbrev fe : Lvl 1 := u x0 * t1

#guard (rv (eL fe)).1 == "int"
#guard rv ((eT fe).eval (σlib B)) == rv (eL fe)
#guard ((eT fe).path (σlib B)).map nm == ["rde", "int"]
-- two exponents, in sorted order
#guard ((eT (t1 + u x0 * t1 ^ 2)).path (σlib B)).map nm == ["rde", "rde", "int"]
#guard rv ((eT (t1 + u x0 * t1 ^ 2)).eval (σlib B)) == rv (eL (t1 + u x0 * t1 ^ 2))

-- near-honest forgery: the RDE `y′ + y = x` answered `y = x` (the honest one is `x − 1`): rejected
-- by the checker, and it changes the tree's integral (the tree consumes the answer)
abbrev qe : LQ 0 := .rde ((1 : ℤ) * x0) [] x0
#guard LChk B qe (some (x0 - 1)) == true
#guard LChk B qe (some x0) == false
#guard rv ((eT fe).eval (σwith (σlib B) qe (some x0))) != rv (eL fe)
-- mutant tree: the RDE asked at exponent `i + 1` differs from the library
def eTshift (f : Lvl 1) := stepExpRProg B x0 (fun {_} i g' k => askRdeT B x0 (i + 1) g' k)
  (fun {_} => askIntT B) f
#guard rv ((eTshift fe).eval (σlib B)) != rv (eL fe)

/-! ## `stepLogW` (and `ippLoop3`) at `ℚ(x)(eˣ)(log x)`: IPP asks `li` at level 1, then `int` -/

def lT (f : Lvl 2) := stepLogWProg Texp (Lvl.up x0) ux_ne (fun {_} => askLiT Texp)
  (fun {_} => askIntT Texp) f
def lL (f : Lvl 2) := stepLogW Texp (Lvl.up x0) ux_ne (drvs combFam Texp).li (runUW combFam Texp) f

-- `∫ log x = x·log x − x`
#guard (rv (lL t2)).1 == "int"
#guard rv ((lT t2).eval (σlib Texp)) == rv (lL t2)
#guard ((lT t2).path (σlib Texp)).map nm == ["li", "int"]
-- `∫ eˣ·log x` is not elementary: the same questions, answer `no`
#guard (rv (lL (u2 t1 * t2))).1 == "no"
#guard rv ((lT (u2 t1 * t2)).eval (σlib Texp)) == rv (lL (u2 t1 * t2))

-- near-honest forgery: IPP's `li` (`1 = Db + c·(1/x)`, honest `b = x`, `c = 0`) answered `b = 2x`:
-- rejected by the checker, and IPP's own check (`ippCheckX`) turns it into an internal error
abbrev ηl : Lvl 1 := Texp.D (Lvl.up x0) / Lvl.up x0
abbrev ql : LQ 1 := .li 1 ηl
#guard LChk Texp ql (some (u x0, 0)) == true
#guard LChk Texp ql (some (2 * u x0, 0)) == false
#guard (rv ((lT t2).eval (σwith (σlib Texp) ql (some (2 * u x0, 0))))).1 == "err"

/-! ## `liFromParam` at `ℚ(x)(eˣ)`: `x·eˣ = Dv + c·(1/x)` through the exp core asking `prde` -/

abbrev g2 (f w : Lvl 1) : Fin 2 → Frac (Lvl 0) := ![ofL f, -ofL w]
def liT (f w : Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨B.D⟩
  liFromParamProg (n := 1) ((coreGProg (Q := PLDQ B) (fun {_} => askPrde B) .exp (B.D x0) 0 (g2 f w)
    (liReduceExp (B.D x0) (g2 f w))).bind fun r =>
      .ret (r.map fun r => (r.1, r.2.map (PLDQ.lift (.exp x0)))))
def liTshift (f w : Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨B.D⟩
  liFromParamProg (n := 1) ((coreGProg (Q := PLDQ B) (fun {_} g M rhs k => askPrde B (g + 1) M rhs k) .exp
    (B.D x0) 0 (g2 f w) (liReduceExp (B.D x0) (g2 f w))).bind fun r =>
      .ret (r.map fun r => (r.1, r.2.map (PLDQ.lift (.exp x0)))))

#guard (lv ((drvs combFam Texp).li fe (u (1 / x0)))).1 == "sol"
#guard lv ((liT fe (u (1 / x0))).eval (σlib B)) == lv ((drvs combFam Texp).li fe (u (1 / x0)))
#guard (((liT fe (u (1 / x0))).path (σlib B)).map nm).all (· != "li")
#guard ((liT fe (u (1 / x0))).path (σlib B)).length > 0
-- mutant: the core's `prde` asked with a shifted coefficient differs
#guard lv ((liTshift fe (u (1 / x0))).eval (σlib B)) != lv ((drvs combFam Texp).li fe (u (1 / x0)))

/-! ## `rdeFromParam` at `ℚ(x)(log x)`: `y′ − y/x = 1` (`y = x·log x`) through `paramPrimX0` -/

abbrev η₀ : Lvl 0 := B.D x0 / x0
def pT (g : Lvl 1) (M : ℕ) (rhs : Fin M → Lvl 1) :=
  letI : Differential (Lvl 0) := ⟨B.D⟩
  (paramPrimX0Prog (Q := PLDQ B) (fun {_} => askPrde B) (fun {_} => askLiT B) (fun {_} => askLdT B)
    η₀ (ofL g) (fun i => ofL (rhs i))).bind fun r =>
      .ret (r.map fun r => (r.1, r.2.map (PLDQ.lift (.log x0 x0_ne))))
def pL : BelowP Tlog := fun g _ rhs =>
  letI : Differential (Lvl 0) := ⟨B.D⟩
  (paramPrimX0 η₀ (drvs combFam B).li (logDeriv3 combFam B) (drvs combFam B).param (ofL g)
    (fun i => ofL (rhs i))).map fun r => (r.1, r.2.map (PLDQ.lift (.log x0 x0_ne)))
abbrev fr : Lvl 1 := u (-(1 / x0))

#guard (dv (rdeFromParam pL fr 1)).1 == "sol"
#guard dv ((rdeFromParamProg pT fr 1).eval (σlib B)) == dv (rdeFromParam pL fr 1)
#guard (((rdeFromParamProg pT fr 1).path (σlib B)).map nm).take 2 == ["ld", "li"]

-- near-honest forgery: `ld (1/x)` (honest `yes x`) answered `yes x²`: rejected by the checker,
-- and `paramPrimX0`'s guard (`r₁ = z′/z`) fails, so the RDE's driver fails (`err`)
abbrev qd : LQ 0 := .ld (1 / x0)
#guard ldLib B (1 / x0) == some (.yes x0)
#guard LChk B qd (some (.yes (x0 ^ 2))) == false
#guard (dv ((rdeFromParamProg pT fr 1).eval (σwith (σlib B) qd (some (.yes (x0 ^ 2)))))).1 == "err"

end Risch.S1.TS
