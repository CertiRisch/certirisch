import Risch.S2b.CompleteOn
import Risch.FF.Canon

/-!
# ADR 0051 S2b-S item (4): a runtime test of the headline's run `runE`

The lead (2026-12-07, a required S2b-S item; 2026-12-08: "a runtime test of runE with repT on a few
in-scope inputs"). C-S2 (`integrateE_completeOn`) is about `runE (towerBuilderFQ k) rep` itself;
earlier tests ran `integrateE` with their own parameters. Here `runE` is evaluated, as defined
(C-D3′: `dyn` with ADR 0059's root finder, `relDyn`, `zrDyn`, `ptDyn`, `kummer := true`), on inputs in
C-S2's scope `S2bInR` (checked through its Boolean parts), with the compiled representative `repT`
(`Quot.unquot`, outside `Risch/`; not proved lawful: C-S2 covers it only conditionally, see the
ADR's representative records). Each answer is decided and is the mathematically right one.

Known debt 27's C′ (`Test/S2bP.lean`): since the restart alternative (ADR 0051, 2026-12-09) `runE`
answers it (`gen integral`; before, refused `notFree`), and since steps 3–4 it is in `S2bInR` (v4).
-/

namespace Risch.S2b.TestsRunE

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

abbrev E := ExprK (FQ 0)
def q (a : ℤ) (b : ℕ := 1) : E := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def X : E := .x
def e0 : E := .exp (q 1)
def ex : E → E := .exp
def lg : E → E := .log

/-- C-S2's scope `S2bInR` (v4), through its Boolean parts (`S2bIn`'s `sfIn` and no log in an exp's
argument). -/
def inScope (e : E) : Bool :=
  sfIn e && !expArgHasLog e

/-- An inner answer's kind, over any field (the absorbed route's answer is over `F`, not `FQ 0`). -/
def kind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

/-- The answer of `runE` itself: the route and the inner answer's kind. -/
def runEKind (e : E) : String :=
  match runE (towerBuilderFQ 0) repT true e with
  | .viaP _ _ _ r => "viaP " ++ kind r
  | .ranAbs _ _ _ _ _ _ r => "abs " ++ kind r
  | .ranGen _ _ _ _ r => "gen " ++ kind r
  | .ranAbsW .. => "absW" | .ranGenW .. => "genW" | .ranRel .. => "rel"
  | .refused (.builder _) => "refused builder" | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"

/-! ## In scope: decided, and right -/

-- `∫ e·eˣ = e·eˣ` (`e = exp 1`, an x-free exp beside an x-dependent one; C-S2's scope excludes an
-- x-free exp inside an x-dependent exp's argument, e.g. `exp(x + e)`)
def i1 : E := .mul e0 (ex X)
#guard inScope i1
#guard runEKind i1 == "gen integral"

-- `∫ e^(x²)` is not elementary
def i2 : E := ex (.mul X X)
#guard inScope i2
#guard runEKind i2 == "viaP notElementary"

-- `∫ log(x·e²) = x·log(x·e²) − x`
def i3 : E := lg (.mul (.mul X e0) e0)
#guard inScope i3
#guard runEKind i3 == "gen integral"

-- `∫ eˣ/(eˣ + e) = log(eˣ + e)`
def i4 : E := .mul (ex X) (.inv (.add (ex X) e0))
#guard inScope i4
#guard runEKind i4 == "gen integral"

-- `∫ e·eˣ / x` is not elementary (`e · Ei(x)`)
def i5 : E := .mul (.mul e0 (ex X)) (.inv X)
#guard inScope i5
#guard runEKind i5 == "gen notElementary"

/-! ## Known debt 27's C′: in scope since steps 3–4 (`S2bInR` v4), answered -/

def ee : E := .mul e0 e0
def eC : E := .mul (.mul (.mul (.mul (ex (.mul (q 2) e0)) (ex (.add X e0)))
  (ex (.add (.add X e0) ee))) (ex (.mul ee (q 1 2)))) (ex e0)
#guard inScope eC
-- rule 14 (recorded in ADR 0051): was `refused notFree`; the restart alternative's re-basing gives a
-- free ledger, so the generic answer (C′ is `exp(2x + c)` for an x-free `c`, with `∫ C′ = C′/2`)
#guard runEKind eC == "gen integral"

-- `exp(x + e)` (an x-free exp inside an x-dependent exp's argument) is in `S2bInR` v4
#guard inScope (ex (.add X e0))

/-! ## ADR 0064 §12–§13: the radical class, `top`'s denominator mentioning a radical

Both inputs are `sfIn`, with no witness generator and no descent. Before C-D13's body they were refused `notFree`:
under §12's N1-D3 no split exists, since the cofactors' denominators must be free of the dependent
symbols, and `top`'s denominator mentions `√2` (in the tower, resp. in a coefficient). Under
amendment F4 (the lead, 2026-12-12) the split takes a multiplier `d`, which `reduceTop` computes by
norms, and both are to be answered (`rel`, with the part not elementary). This flip is from
refused to `rel`, not between `integral` and `notElementary`, and it will be recorded in the ADR
when it happens. -/

/-- `√2 = exp(log 2 / 2)` -/
def s2 : E := ex (.mul (q 1 2) (lg (q 2)))
-- `e^{x²}/(x − √2)`: the tower denominator mentions `√2`
def dRad1 : E := .mul (ex (.mul X X)) (.inv (.add X (.neg s2)))
-- `e^{x²}/(1 + √2)`: a coefficient's denominator mentions `√2`
def dRad2 : E := .mul (ex (.mul X X)) (.inv (.add (q 1) s2))
#guard sfIn dRad1 && sfIn dRad2
-- ADR 0064 §14 (recorded there): were `refused notFree`; with C-D13's body (`radDyn`, F4's
-- multiplier) both are answered `rel` (each part not elementary)
#guard runEKind dRad1 == "rel"
#guard runEKind dRad2 == "rel"

/-! ADR 0064 §16.7 (K): `KummerRun`'s rows. A perfect-power radicand with a zero-divisor denominator
(`F[θ]/(θ² − 4)` is not a field; `θ + 2` is a zero divisor) is outside N1-S4's scope and refused; the
control just inside (`√2 + 1`) is answered; a perfect power without such a denominator is still
answered (its `HypRad` degree clause is false there, decision N1-b). -/
def s4 : E := ex (.mul (q 1 2) (lg (q 4)))
def dPow : E := .mul (ex (.mul X X)) (.inv (.add (q 2) s4))
def dPowC : E := .mul (ex (.mul X X)) (.inv (.add s2 (q 1)))
def pPow : E := .mul s4 (ex (.mul X X))
#guard sfIn dPow && sfIn dPowC && sfIn pPow
#guard runEKind dPow == "refused notFree"
#guard runEKind dPowC == "rel"
#guard runEKind pPow == "rel"

/-! ADR 0064 §16.21–§16.22: an exp generator whose dropped constant `q` mentions a dependent symbol.
The tower is free and `RadCert.check` holds, but the signed mirror descended the whole argument `v`
and required `q` free, so it proposed nothing and the run refused `notFree`. Option (a) (the lead,
2026-12-13): the mirror descends `v − q`, the checker's own free part. All three are `sfIn` and are
now answered `rel` (refused `notFree` → `rel`, recorded in §16.22; not an `integral` ↔
`notElementary` flip). -/
def es2 : E := ex s2
-- `e^{√2}·e^{x²+√2}`
def gE1 : E := .mul es2 (ex (.add (.mul X X) s2))
-- `e^{√2}·√2·e^{x²+√2}`
def gE2 : E := .mul (.mul es2 s2) (ex (.add (.mul X X) s2))
-- `e^{√2}·e^{x²}·e^{x+√2}`
def gE3 : E := .mul es2 (.mul (ex (.mul X X)) (ex (.add X s2)))
#guard sfIn gE1 && sfIn gE2 && sfIn gE3
#guard runEKind gE1 == "rel"
#guard runEKind gE2 == "rel"
#guard runEKind gE3 == "rel"
-- control (rule 9 item 11, a producer answer kept): `√2·e^{x²}·eˣ`, answered `rel` through the
-- mirror before the change, unchanged
def gEc : E := .mul (.mul s2 (ex (.mul X X))) (ex X)
#guard sfIn gEc
#guard runEKind gEc == "rel"
-- `e^{x²+√2}` alone stays outside (its generator's argument mentions `√2`): refused, as before
def gEo : E := ex (.add (.mul X X) s2)
#guard runEKind gEo == "refused notFree"

end Risch.S2b.TestsRunE
