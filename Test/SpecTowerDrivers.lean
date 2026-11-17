import Risch.Spec.Tower.Drivers
import Risch.Rational.LogDeriv

/-! # ADR 0036 M3 tests: the drivers' trees (`paramPrimX` with `viaWeak`, `paramExpX0`/`paramExpX`
with `sdStage`/`bdStage`, `logDeriv3`'s steps)

Each tree on an honest end-to-end input, under the library's answers as a strategy (`σlib`, with
`combFam` at the `pld` leaves): it evaluates to the library body and asks the body's questions in
the body's order. Each has a near-honest negative control (CLAUDE.md items 9b, 12): a forged answer
next to the honest one, rejected by the checker, that changes the tree's result, or a mutant tree
asking a shifted question, which differs from the library. -/

namespace Risch.S1.TD

open Risch Risch.S0 Risch.S1 Risch.Run Risch.Exp Risch.Rde Risch.P11b Risch.B1
open scoped Differential

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0
abbrev B := Tower.base

theorem x0_ne : x0 ≠ 0 := by decide

abbrev Texp : Tower 1 := B.snoc (.exp x0)
abbrev Tlog : Tower 1 := B.snoc (.log x0 x0_ne)

/-- The library's answers at a level as a strategy (`combFam` at the leaves). -/
def σlib {n : ℕ} (T : Tower n) : Strategy (levelClass.{0} T) := fun q => match q with
  | .li α η => match (drvs combFam T).li α η with
    | some (.sol b c, _) => some (some (b, c))
    | _ => none
  | .ld α => (ldLib T α).map some
  | .prde g M rhs => (prdeLib T g M rhs).map some
  | .pld η α => some (combFam T η α)
  | _ => none

/-- `σ` with one question answered differently. -/
def σwith {n : ℕ} {T : Tower n} (σ : Strategy (levelClass.{0} T)) (q : LQ n)
    (a : (levelClass.{0} T).A q) : Strategy (levelClass.{0} T) := fun (q' : LQ n) =>
  if h : q' = q then h ▸ some a else σ q'

def nm {n : ℕ} (q : LQ n) : String := match q with
  | .li .. => "li" | .ld .. => "ld" | .prde _ M _ => s!"prde{M}" | .rde .. => "rde"
  | .int .. => "int" | .pld .. => "pld" | .rdeE .. => "rdeE" | .dv .. => "dv"

def kd {K Q : Type} [Field K] {m : ℕ} : Option (ParamRdeAns K m × List Q) → Option ℕ
  | some (a, _) => some a.r
  | none => none

instance : Differential (Lvl 0) := ⟨B.D⟩

/-! ## `paramPrimX` at `ℚ(x)(log x)` (`η₀ = 1/x`): weak normalization, then `paramPrimX0` -/

abbrev η₀ : Lvl 0 := B.D x0 / x0

def pT {m : ℕ} (f : Frac (Lvl 0)) (g : Fin m → Frac (Lvl 0)) :=
  paramPrimXProg (Q := PLDQ B) (fun {_} => askPrde B) (fun {_} => askLiT B) (fun {_} => askLdT B)
    η₀ f g
def pL {m : ℕ} (f : Frac (Lvl 0)) (g : Fin m → Frac (Lvl 0)) :=
  paramPrimX η₀ (drvs combFam B).li (logDeriv3 combFam B) (drvs combFam B).param f g

-- `f = 1/(x·t)` (`= Dt/t`, residue 1) is not weakly normalized (`q = t`), so `viaWeak` solves the shifted
-- problem; `g = 1`
abbrev fw : Frac (Lvl 0) := ofL (u (1 / x0) / t1)
abbrev gw : Fin 1 → Frac (Lvl 0) := ![ofL 1]
#guard (weakNormWitG (CompPoly.CPolynomial.C η₀) (splitWit (CompPoly.CPolynomial.C η₀)) fw).1 != 1
#guard (kd (pL fw gw)).isSome
#guard kd ((pT fw gw).eval (σlib B)) == kd (pL fw gw)
#guard ((pT fw gw).eval (σlib B)).map (·.2.length) == (pL fw gw).map (·.2.length)
-- (`f − q′/q = 0`: no bound questions, only the rounds)
#guard ((pT fw gw).path (σlib B)).map nm == ["prde1", "prde3", "prde5"]
-- a weakly normalized `f = 1/x`: `viaWeak` is the identity, the questions are `paramPrimX0`'s
abbrev f1 : Frac (Lvl 0) := ofL (u (1 / x0))
#guard kd ((pT f1 gw).eval (σlib B)) == kd (pL f1 gw)
#guard ((pT f1 gw).path (σlib B)).map nm == ["ld", "li", "prde1", "prde3"]

-- mutant: the rounds' `prde` asked with a shifted coefficient differs from the library
def pTshift {m : ℕ} (f : Frac (Lvl 0)) (g : Fin m → Frac (Lvl 0)) :=
  paramPrimXProg (Q := PLDQ B) (fun {_} g M rhs k => askPrde B (g + 1) M rhs k)
    (fun {_} => askLiT B) (fun {_} => askLdT B) η₀ f g
#guard kd ((pTshift f1 gw).eval (σlib B)) != kd (pL f1 gw)
-- near-honest forgery: `ld (−1/x)` (honest `yes (1/x)`) answered `yes x`: rejected by the
-- checker, and `paramPrimX0`'s guard turns it into a failure
#guard LChk B (.ld (-(1 / x0))) (some (.yes x0)) == false
#guard (kd ((pT f1 gw).eval (σwith (σlib B) (.ld (-(1 / x0))) (some (.yes x0))))).isNone

-- obligation 3's hypothesis is needed (amendment B's spy, re-review H1): with the non-ℚ-log
-- coefficient `f = 1/(x²+1)` the tree asks `ld (−1/(x²+1))` one level down, which is not ℚ-log; so
-- `paramPrimXProg_qlog_coeff` must assume a ℚ-log `f`
#guard ((pT (ofL (u (1 / (x0 ^ 2 + 1)))) gw).path (σlib B)).contains (.ld (-(1 / (x0 ^ 2 + 1))))

/-! ## `paramExpX` at `ℚ(x)(eˣ)` (`η₀ = 1`): `sdStage` and `bdStage` ask `pld (1) α` -/

def eT {m : ℕ} (f : Lvl 1) (g : Fin m → Lvl 1) :=
  paramExpXProg B x0 (fun {_} => askPldT B) (fun {_} => askPrde B) f g
def eL {m : ℕ} (f : Lvl 1) (g : Fin m → Lvl 1) := paramExpX combFam B x0 (drvs combFam B).param f g

-- `y′ + y/2 = Σ cᵢ·gᵢ`, `g = (t, x)`: `ord_t b = 0`, and the p.221 leaf `pld 1 (−1/2)` is a `no`,
-- so `deg B = deg A` and `bdStage` asks the same leaf again
abbrev fh : Lvl 1 := 1 / 2
abbrev ge : Fin 2 → Lvl 1 := ![t1, u x0]
#guard (kd (eL fh ge)).isSome
#guard kd ((eT fh ge).eval (σlib B)) == kd (eL fh ge)
#guard ((eT fh ge).eval (σlib B)).map (·.2.length) == (eL fh ge).map (·.2.length)
#guard ((eT fh ge).path (σlib B)).map nm == ["pld", "pld", "prde2", "prde3"]
-- the drivers' own `param` at the exp level is this body
#guard kd (eL fh ge) == kd ((drvs combFam Texp).param fh 2 ge)

-- near-honest forgery: the leaf `pld 1 (−1/2)` (honest `no`) answered `yes 0 1`, a false claim
-- `−1/2 = 0`: rejected by the checker, and the stage's own check (`yesOkX`) fails, so the tree fails
abbrev qp : LQ 0 := .pld 1 (-(1 / 2))
#guard (match combFam B 1 (-(1 / 2)) with | .no => true | _ => false)
#guard LChk B qp .no == true
#guard LChk B qp (.yes 0 1) == false
#guard (kd ((eT fh ge).eval (σwith (σlib B) qp (.yes 0 1)))).isNone
-- mutant: the stages asking `pld` at `α − 1/2` (a `yes`, `−1 = −1·1`) differ from the library
def eTshift {m : ℕ} (f : Lvl 1) (g : Fin m → Lvl 1) :=
  paramExpXProg B x0 (fun {_} η α k => askPldT B η (α - 1 / 2) k) (fun {_} => askPrde B) f g
#guard kd ((eTshift fh ge).eval (σlib B)) != kd (eL fh ge)

/-! ## `logDeriv3`'s steps -/

-- log step at `ℚ(x)(log x)`: `α = 1/x + (1/x)/t` is `(x·t)′/(x·t)`: it asks `ld (1/x)` below
abbrev αl : Lvl 1 := u (1 / x0) + u (1 / x0) / t1
def lT (α : Lvl 1) := ldLogProg B x0 x0_ne (fun {_} => askLdT B) α
#guard (logDeriv3 combFam Tlog αl).isSome
#guard ((lT αl).eval (σlib B)).map (·.1) == (logDeriv3 combFam Tlog αl).map (·.1)
#guard ((lT αl).path (σlib B)).map nm == ["ld"]
-- forged: `ld (1/x)` answered `yes x²`: rejected, and the step's own check fails (`none`)
#guard LChk B (.ld (1 / x0)) (some (.yes (x0 ^ 2))) == false
#guard ((lT αl).eval (σwith (σlib B) (.ld (1 / x0)) (some (.yes (x0 ^ 2))))).isNone
-- a correct, non-canonical `yes (2x)` is accepted, and gives a correct `yes` (the tree uses `z₀`
-- only up to a constant factor)
#guard LChk B (.ld (1 / x0)) (some (.yes (2 * x0))) == true
#guard (((lT αl).eval (σwith (σlib B) (.ld (1 / x0)) (some (.yes (2 * x0))))).map (·.1)).isSome

-- exp step at `ℚ(x)(eˣ)`: `α = 1 + 1/x` is `(x·t)′/(x·t)`: it asks the leaf `pld 1 (1 + 1/x)`
abbrev αe : Lvl 1 := 1 + u (1 / x0)
def xT (α : Lvl 1) := ldExpProg B x0 (fun {_} => askPldT B) α
#guard (logDeriv3 combFam Texp αe).isSome
#guard ((xT αe).eval (σlib B)).map (·.1) == (logDeriv3 combFam Texp αe).map (·.1)
#guard ((xT αe).path (σlib B)).map nm == ["pld"]
-- forged: the leaf answered `yes 2 x` (claims `1 + 1/x = 2 + 1/x`): rejected, and the step's
-- check fails
abbrev qx : LQ 0 := .pld 1 (1 + 1 / x0)
#guard LChk B qx (.yes 2 x0) == false
#guard ((xT αe).eval (σwith (σlib B) qx (.yes 2 x0))).isNone
-- mutant: the leaf asked at `α₀ + 1` differs
def xTshift (α : Lvl 1) := ldExpProg B x0 (fun {_} η α k => askPldT B η (α + 1) k) α
#guard ((xTshift αe).eval (σlib B)).map (·.1) != (logDeriv3 combFam Texp αe).map (·.1)

/-- The refinement holds for these trees under EVERY strategy. -/
example (σ : Strategy (levelClass.{0} B)) :
    (pT fw gw).eval σ = paramPrimX η₀ (liOf B σ) (ldOf B σ) (belowOf B σ) fw gw :=
  paramPrimXProg_eval (fun {_} => askPrde B) (fun {_} => askLiT B) (fun {_} => askLdT B)
    (li := liOf B σ) (ld := ldOf B σ) (askPrde_asksBelow B σ) (fun _ _ _ => rfl) (fun _ _ => rfl)
    η₀ fw gw

example (σ : Strategy (levelClass.{0} B)) :
    (eT fh ge).eval σ = paramExpXE B x0 (pldOf B σ) (belowOf B σ) fh ge :=
  paramExpXProg_eval B x0 (fun {_} => askPldT B) (fun {_} => askPrde B) (askPldT_asksPld B σ)
    (askPrde_asksBelow B σ) fh ge

end Risch.S1.TD
