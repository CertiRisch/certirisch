/-! # ADR 0055 (draft v5): tests (Appendix B) -/

namespace Risch.TB.Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

/-- **(v3, H4)** The compiled representative, outside `Risch/` (the tests' own; the statements hold
for every representative). -/
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
/-- The checker-level tests use eight symbols (`cfFQ 0 8`); the builder-level guards use the
interface `buildFQ` (one symbol per exp/log subterm, decision 1). -/
abbrev K1 := FQ (0 + 8)
def cf : BCfg K0 K1 := cfFQ repT 0 8
def ι : K0 → K1 := cf.ι
def σ : List K1 := cf.σ
abbrev E := ExprK K0
def X : E := .x
/-- The parameter `n` (`c₀`). -/
def pn : E := .cst (FQ.fvar 0 0)
def q (r : ℚ) : E := .cst (r : K0)
/-- `a^b` as the front end encodes it, `exp(b·log a)`. -/
def pw (a b : E) : E := .exp (.mul b (.log a))

def refuseS : RefuseC → String
  | .undefined => "undefined" | .rootOverLog => "rootOverLog"
  | .outOfScope m => s!"outOfScope {m}" | .internal m => s!"internal {m}"

/-- The interface's outcome (`buildFQ`), re-checked: `abs` (a descent), `gen` (none), with the
tower height and the ledger's length. -/
def report (e : E) : String :=
  match buildFQ repT 0 e with
  | .error w => refuseS w
  | .ok c =>
    match repOfC (cfFQ repT 0 (nEL e)).ι (nEL e) (cfFQ repT 0 (nEL e)).σ (e.mapC (cfFQ repT 0 (nEL e)).ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o => s!"{if o.descent.isSome then "abs" else "gen"} n={o.n} L={o.ledger.length}"

/-- The ledger-freedom check on the interface's certificate. -/
def freeOf (e : E) : Option Bool :=
  match buildFQ repT 0 e with
  | .ok c => some (ledgerFreeB (cfFQ repT 0 (nEL e)) c.ledger)
  | .error _ => none

/-- Whether the interface's certificate has a witness generator. -/
def hasWOf (e : E) : Option Bool :=
  match buildFQ repT 0 e with
  | .ok c => some c.hasW
  | .error _ => none

/-- The checker on a given certificate (eight symbols): `ok`, or the reason. -/
def chk (e : E) (c : RepCertC K0 K1) : String :=
  match repOfC ι 8 σ (e.mapC ι) c with
  | .error m => m
  | .ok o => s!"ok {o.descent.isSome}"

def certOf (e : E) : Option (RepCertC K0 K1) := (buildC cf e).toOption

/-! ## C: the controls of the measurements (R-T, `controls2.json`), through the builder -/

-- C1 `xⁿ·log(2·xⁿ)`: the constant `log 2` absorbed (a descent), one ledger entry
def C1 : E := .mul (pw X pn) (.log (.mul (q 2) (pw X pn)))
#guard report C1 == "abs n=2 L=1"
-- C2 `C1 + log x`: `log x` appears itself, so `log 2` stays a symbol (generic)
def C2 : E := .add C1 (.log X)
#guard report C2 == "gen n=2 L=1"
-- C3 `e^{2x}·eˣ`: rescaled (`e^{2x}` first, `eˣ` its root)
def C3 : E := .mul (.exp (.mul (q 2) X)) (.exp X)
#guard report C3 == "abs n=1 L=0"
-- C4 `log x·exp(½ log x)`: `√x`, refused (D4)
def C4 : E := .mul (.log X) (.exp (.mul (q (1/2)) (.log X)))
#guard report C4 == "rootOverLog"
-- C5 `eˣ·e^{x+1}`: the new constant `e` (an exp entry), generic
def C5 : E := .mul (.exp X) (.exp (.add X (q 1)))
#guard report C5 == "gen n=1 L=1"
-- C6 `log x² + log x`: a log pair (`N = 2` from `log x²` first), exact
def C6 : E := .add (.log (.zpow X 2)) (.log X)
#guard report C6 == "abs n=1 L=0"
-- C7 `log x + log(−x)`: `κ = −1`. v1: a symbol `log(−1)`, generic (`gen n=1 L=1`). v2: absorbed by
-- doubling `N` (`abs n=1 L=0`). v3 (decision 5, review L1): defined in no structure (`p, −p ∈ P`
-- is impossible), so refused `undefined` (its meaning `¬ValidC` provable)
def C7 : E := .add (.log X) (.log (.neg X))
#guard report C7 == "undefined"
-- C8 `x·log x`: a log tower
def C8 : E := .mul X (.log X)
#guard report C8 == "abs n=1 L=0"
-- C10 `x^{−5n−1}·(2 + xⁿ)`: rebased (`xⁿ` from `x^{−5n−1}`)
def C10 : E := .mul (pw X (.add (q (-1)) (.mul (q (-5)) pn))) (.add (q 2) (pw X pn))
#guard report C10 == "abs n=2 L=0"
-- C11 `x^{n+½}·xⁿ`: `√x`, refused
def C11 : E := .mul (pw X (.add pn (q (1/2)))) (pw X pn)
#guard report C11 == "rootOverLog"
-- C12 `x^{2n+1}·xⁿ`: rebased
def C12 : E := .mul (pw X (.add (.mul (q 2) pn) (q 1))) (pw X pn)
#guard report C12 == "abs n=2 L=0"
-- C14 `C1 + exp(log x)`: `exp(log x) = x` whatever the shift of `log x` (the shift enters `rwE`'s
-- constant and cancels), so the constant stays absorbed
def C14 : E := .add C1 (.exp (.log X))
#guard report C14 == "abs n=2 L=1"
-- C15 `C1 + log x²`: `log x² = 2(t − h)` carries the shift (`rwL`'s constant), so the symbol stays
def C15 : E := .add C1 (.log (.zpow X 2))
#guard report C15 == "gen n=2 L=1"

-- C16 (`xʳ·log(2·xⁿ)`, two parameters) is checked compiled, not here: over `FQ 1 → FQ 4` it costs
-- about 25 minutes interpreted. R-T entry `S-E-3.1.4-709` (`x⁵(d + e·xʳ)(a + b·log(c·xⁿ))`) is the
-- same case through `speccorpus tbdraft` (item 9): absorbed, a symbol in the `xʳ` step's argument.

/-! ## D: degenerate inputs (checklist item 2) -/

-- D1 the zero integrand; D2 `x`; D3 `1/0`; D4 `log 0`; D5 `0⁻²`
#guard report (q 0) == "abs n=0 L=0"
#guard report X == "abs n=0 L=0"
#guard report (.inv (q 0)) == "undefined"
#guard report (.log (q 0)) == "undefined"
#guard report (.zpow (q 0) (-2)) == "undefined"
-- D6 `log 1 = 0` (a log rewrite with `κ = 1`, no step); D7 `e⁰ = 1`
#guard report (.log (q 1)) == "abs n=0 L=0"
#guard report (.exp (q 0)) == "abs n=0 L=0"
-- D8 `log n` (a log of a parameter): a symbol, generic
#guard report (.log pn) == "gen n=0 L=1"
-- D9 four new log constants (v1: `tooMany` with three symbols; v2, decision 1: four symbols)
#guard report (.add (.add (.log pn) (.log (.add pn (q 1))))
    (.add (.log (.add pn (q 2))) (.log (.add pn (q 3))))) == "gen n=0 L=4"
-- D9b three new log constants
#guard report (.add (.add (.log pn) (.log (.add pn (q 1)))) (.log (.add pn (q 2)))) == "gen n=0 L=3"
-- D10 `log(x − x)`: a log of the zero value
#guard report (.log (.add X (.neg X))) == "undefined"

/-! ## F: forged certificates (rule 9b), each rejected by the checker

The forgeries built from the builder's certificates share one `#guard` (each certificate is built
once; building is the tests' cost); its list is in the order of the comments. -/

def forgeB (c : RepCertC K0 K1) : RepCertC K0 K1 :=
  { c with ledger := c.ledger.map fun
      | .logK i c' _ => .logK i c' (3 : K1)
      | e => e }
def forgeTop (c : RepCertC K0 K1) : RepCertC K0 K1 :=
  { c with descent := c.descent.map fun d => { d with top₀ := d.top₀ + 1 } }
def setAnn (c : RepCertC K0 K1) (p : ℕ) (a : AnnC K1) : RepCertC K0 K1 :=
  { c with visit := c.visit.map fun pa => if pa.1 = p then (p, a) else pa }
def doubleShift (c : RepCertC K0 K1) : RepCertC K0 K1 :=
  { c with visit := c.visit.map fun
      | (p, .genL h) => (p, .genL (2 * h))
      | pa => pa }

-- F0 the honest certificates pass (C1 with a descent, C2 without);
-- F1 a ledger `b` changed (`2 ↦ 3`): the later log identity fails;
-- F2 the descent's top value moved by `1`;
-- F3 a descent claimed where the symbols do not cancel (C2 with C1's descent);
-- F4 another tower's descent a level too low (C3's); F4b at the same level (C12's rebased tower);
-- F5 malformed ledgers: a wrong index, `c = 0`, `b = 0`, nine entries (eight symbols);
-- F6 a scale `0`; a dropped constant outside the ledger (C3);
-- F7 a log rewrite with `N = 0` (C6); an exp rewrite whose constant is not in the ledger (C5);
-- F8 the wrong number of symbols;
-- F10 a shift that does not absorb (C1's shift doubled): not accepted as is
#guard (do
    let c1 ← certOf C1; let c2 ← certOf C2; let c3 ← certOf C3; let c12 ← certOf C12
    let c5 ← certOf C5; let c6 ← certOf C6
    pure [chk C1 c1, chk C2 c2, chk C1 (forgeB c1), chk C1 (forgeTop c1),
      chk C2 { c2 with descent := c1.descent }, chk C1 { c1 with descent := c3.descent },
      chk C1 { c1 with descent := c12.descent },
      chk C2 { c2 with ledger := [.logK 1 1 2] }, chk C2 { c2 with ledger := [.logK 0 0 2] },
      chk C2 { c2 with ledger := [.logK 0 1 0] },
      chk C2 { c2 with ledger := (List.range 9).map fun i => .expK i 1 },
      chk C3 (setAnn c3 3 (.genE 0 [] 0 [])), chk C3 (setAnn c3 3 (.genE 1 [] 1 [])),
      chk C6 (setAnn c6 3 (.rwL 0 [1] [])), chk C5 { (setAnn c5 4 (.rwE [1] [])) with ledger := [] },
      (match repOfC ι 2 σ (C1.mapC ι) c1 with | .error m => m | .ok _ => "ok"),
      toString ((chk C1 (doubleShift c1)).startsWith "ok")]) ==
  some ["ok true", "ok false", "position 7: log identity fails",
    "descent: the top value does not match", "descent: the top value does not match",
    "descent: level", "descent: the tower does not match",
    "the ledger is not well formed", "the ledger is not well formed", "the ledger is not well formed",
    "the ledger is not well formed", "position 3: scale 0",
    "position 3: dropped constant not in the ledger", "position 3: N = 0",
    "position 4: exp constant not in the ledger", "symbols", "false"]

-- F9 an irregular tower: `log x` and `log 2x` both as generators
def C13 : E := .add (.log X) (.log (.mul (q 2) X))
#guard chk C13 ⟨[(0, .plain), (1, .genL 0), (2, .plain), (3, .plain), (4, .genL 0), (5, .plain)], [], none⟩
    == "the tower is not regular"
-- F9b the same irregular tower, now with a descent (the regularity check over `K₀`)
def anns13₀ : List (ℕ × AnnC K0) :=
  [(0, .plain), (1, .genL 0), (2, .plain), (3, .plain), (4, .genL 0), (5, .plain)]
def desc13 : Option (DescentC K0) :=
  match walkC [0, 0, 0] [] C13.subterms anns13₀ with
  | .ok s0 => (s0.get 5).map fun v => ⟨s0.n, s0.T, v⟩
  | .error _ => none
#guard chk C13 ⟨[(0, .plain), (1, .genL 0), (2, .plain), (3, .plain), (4, .genL 0), (5, .plain)], [],
    desc13⟩ == "the tower is not regular"
-- F11–F14 the checker's own undefined cases: `1/0`, `log 0` (as a generator and as a rewrite), `0⁻²`
#guard chk (.inv (q 0)) ⟨[(0, .plain), (1, .plain)], [], none⟩ == "position 1: inverse of 0"
#guard chk (.log (q 0)) ⟨[(0, .plain), (1, .genL 0)], [], none⟩ == "position 1: log 0"
#guard chk (.log (q 0)) ⟨[(0, .plain), (1, .rwL 1 [] [])], [], none⟩ == "position 1: log 0"
#guard chk (.zpow (q 0) (-2)) ⟨[(0, .plain), (1, .plain)], [], none⟩ ==
    "position 1: negative power of 0"
-- F15 a certificate that leaves a subterm unvisited
#guard chk C8 ⟨[(0, .plain), (1, .genL 0)], [], none⟩ == "not every subterm is visited"

/-! ## H: honest inputs and conservativity (checklist items 3, 11) -/

def kindC {e₀ : E} {R : RunC K0 K1} : ResultC e₀ R → String
  | .viaP r => match r with
    | .ran _ _ _ _ r => match r with
      | .integral .. => "viaP integral" | .notElementary => "viaP notElementary"
      | .unknown => "viaP unknown" | .invalidTower _ => "viaP invalidTower"
    | .refused m => s!"viaP refused {m}"
  | .ranAbs _ _ _ _ _ _ r => match r with
    | .integral .. => "abs integral" | .notElementary => "abs notElementary" | _ => "abs other"
  | .ranGen _ _ _ _ r => match r with
    | .integral .. => "gen integral" | .notElementary => "gen notElementary" | _ => "gen other"
  | .withW .. => "withW"
  | .notFree .. => "notFree"
  | .toS2b .. => "S2b"
  | .refused w => refuseS w
  | .unchecked m => s!"unchecked {m}"

def R : RunC K0 K1 := ⟨cf⟩
-- H1 conservativity: ADR 0044's run answers `log x` (through `buildS`), so the run is `viaP`
#guard kindC (integrateC R (.log X)) == "viaP integral"
-- H2 conservativity on a `notElementary` answer: `1/log x`
#guard kindC (integrateC R (.inv (.log X))) == "viaP notElementary"
-- H3 a generic answer on a log tower over `FQ 3`: `log n` (a constant), integral
#guard kindC (integrateC R (.log pn)) == "gen integral"
-- H4 an exp tower goes to S2b; a refusal is passed through
#guard kindC (integrateC R C1) == "S2b"
#guard kindC (integrateC R C4) == "rootOverLog"

/-! ## G: guards added for the mutation run's survivors (M17, M18) -/

-- G17 `exp(x + log 2)`: the exp generator drops the symbol (`genE 1 [] σ₀ [1]`: generator `eˣ`,
-- value `2·t`), so its argument is symbol-free (M17 keeps `σ₀` in the argument)
def G17 : E := .exp (.add X (.log (q 2)))
#guard report G17 == "abs n=1 L=1"
#guard ((certOf G17).map fun c => c.visit.any fun pa => match pa.2 with
  | .genE _ _ q _ => q != 0 | _ => false) == some true
-- G18 `e + eⁿ + e^{n²}`: three exp constants independent over ℤ use all three symbols
-- (M18 refuses `tooMany`)
def G18 : E := .add (.add (.exp (q 1)) (.exp pn)) (.exp (.mul pn pn))
#guard report G18 == "gen n=0 L=3"
-- G36 the sign of a log constant is decided by the builder itself, not by `logRel`: with an ops
-- record whose `logRel` always declines, C7 (`κ = −1`) is still refused `undefined` (v3; v2: absorbed)
-- (M36 drops the `κ₀² = 1` branch; with `opsFQ`'s `logRel` the trivial relation hides it)
def cfNoRel (J : ℕ) : BCfg (FQ 0) (FQ (0 + J)) :=
  { cfFQ repT 0 J with ops := { (cfFQ repT 0 J).ops with logRel := fun _ _ => none } }
def reportNoRel (e : E) : String :=
  match buildC (cfNoRel (nEL e)) e with
  | .error w => refuseS w
  | .ok c =>
    match repOfC (cfNoRel (nEL e)).ι (nEL e) (cfNoRel (nEL e)).σ (e.mapC (cfNoRel (nEL e)).ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o => s!"{if o.descent.isSome then "abs" else "gen"} n={o.n} L={o.ledger.length}"
#guard reportNoRel C7 == "undefined"
-- its control: with `logRel` declining, an ordinary log constant still gets its own entry
#guard reportNoRel (.log (q 2)) == "gen n=0 L=1"

/-! ## V: v2 (the lead's decisions on the completeness spike) -/

-- V1 (CE1) `e + e⁷ + e⁹ + e¹¹`: v1 refused `tooMany`; the exact `ℤ`-span (`solveZ`) uses one symbol
def CE1 : E := .add (.add (.add (.exp (q 1)) (.exp (q 7))) (.exp (q 9))) (.exp (q 11))
#guard report CE1 == "gen n=0 L=1"
-- V2 (CE1b, the control) `log 2 + log 3 + log 6 + log 5`: `log 6 = σ₀ + σ₁` (a checked relation),
-- three symbols, and the ledger is certified free
def CE1b : E := .add (.add (.add (.log (q 2)) (.log (q 3))) (.log (q 6))) (.log (q 5))
#guard report CE1b == "gen n=0 L=3"
#guard freeOf CE1b == some true
-- V2' negative controls of the freedom check: `[log 2, log 3, log 6]`; `[e¹, e²]`
#guard ledgerFreeB cf [.logK 0 1 2, .logK 1 1 3, .logK 2 1 6] == false
#guard ledgerFreeB cf [.expK 0 1, .expK 1 2] == false
#guard ledgerFreeB cf [.logK 0 1 2, .logK 1 1 3, .logK 2 1 5] == true
-- V3 (CE2) `exp(½·log x²)`: v1 refused `rootOverLog`; the split makes `log x` a witness generator
def CE2 : E := .exp (.mul (q (1/2)) (.log (.zpow X 2)))
#guard report CE2 == "abs n=1 L=0"
#guard hasWOf CE2 == some true
-- V4 (CE3) `eˣ + exp(x/2 + ½·log(x²eˣ))`: v1 refused `rootOverLog`; `log x` a witness generator
def CE3 : E := .add (.exp X) (.exp (.add (.mul (q (1/2)) X) (.mul (q (1/2)) (.log (.mul (.zpow X 2) (.exp X))))))
#guard report CE3 == "abs n=2 L=0"
-- V5 `x² + x` is squarefree: alone, `log(x² + x)` is one generator; after `log x` it splits against the
-- covered `x` into one new part `x + 1`, so the argument itself is a valid generator (`⟨x, x² + x⟩ =
-- ⟨x, x + 1⟩` is pure): `genL`, no witness. Splits are on demand (a later fractional coefficient):
-- `log x² + log(x³ − x)` has none, so both arguments are generators
#guard report (.log (.add (.zpow X 2) X)) == "abs n=1 L=0"
#guard report (.add (.log X) (.log (.add (.zpow X 2) X))) == "abs n=2 L=0"
#guard hasWOf (.add (.log X) (.log (.add (.zpow X 2) X))) == some false
#guard report (.add (.log (.zpow X 2)) (.log (.add (.zpow X 3) (.neg X)))) == "abs n=2 L=0"
#guard hasWOf (.add (.log (.zpow X 2)) (.log (.add (.zpow X 3) (.neg X)))) == some false
-- V6 an algebraic constant `e^{½ log 2}` (`√2`, in the class): built with a new exp entry
-- `E(σ₀/2)`, and the freedom check reports the known relation (`σ₀ = 2·(σ₀/2)`): no refusal
-- (TB-S8); v3 (decision 6): the run gives `notFree` (claims nothing), not `ranGen`
#guard report (.exp (.mul (q (1/2)) (.log (q 2)))) == "gen n=0 L=2"
#guard freeOf (.exp (.mul (q (1/2)) (.log (q 2)))) == some false
-- V7 forgeries of the witness annotation: a witness `0`; a witness whose log is already in the
-- tower (irregular)
#guard chk (.log X) ⟨[(0, .plain), (1, .genW (.cst 0) 0), (1, .genL 0)], [], none⟩ ==
    "position 1: witness 0"
#guard chk (.log X) ⟨[(0, .plain), (1, .genW .x 0), (1, .genL 0)], [], none⟩ ==
    "the tower is not regular"
-- V8 an honest witness certificate passes: `log x²` as `genW x` then `rwL 1 [2] []`
#guard chk (.log (.zpow X 2)) ⟨[(0, .plain), (1, .plain), (2, .genW .x 0), (2, .rwL 1 [2] [])], [],
    none⟩ == "ok false"

#guard kindC (integrateC R (.add X (.exp (.mul (q (1/2)) (.log (q 2)))))) == "notFree"
-- V3' (v3, H3) a witness certificate claims nothing: CE2's run is `withW`
#guard kindC (integrateC R (.add X CE2)) == "withW"

/-! ## N: v3 (the lead's decision on the review of v2) -/

-- N1 (R1) `sfIn` on the input: the controls are SF; a product of two logs in an exp's argument,
-- and a log of a log plus `x`, are not (a symbol could reach a derivation)
#guard [C1, C2, C3, C5, C10, CE1, CE2, CE3, G17].all (fun e => sfIn e) == true
#guard sfIn (.exp (.mul (.log X) (.log (.mul (q 2) X)))) == false
#guard sfIn (.log (.add (.log X) X)) == false
#guard sfIn (.exp (.mul X (.exp (.add X (q 1))))) == false
#guard sfIn (.exp (.mul (q 3) (.log (.mul (q 2) X)))) == true
-- N1' (v4, re-review H-B) a shift times a symbol source is not SF: `x^{log 3} = exp(log 3 · log x)`
-- and `exp((x + log 2)·log 3)` (their towers have a symbol in a `wⱼ`); a shift times a non-constant
-- (`exp(log x · x)`); control: `xⁿ` (`n` a parameter, symbol-free) is SF
#guard sfIn (pw X (.log (q 3))) == false
#guard sfIn (.exp (.mul (.add X (.log (q 2))) (.log (q 3)))) == false
#guard sfIn (.exp (.mul (.log X) X)) == false
#guard sfIn (pw X pn) == true
-- N1'' (v4, re-review M-1) `sfIn` is a strict subclass of SF: these build symbol-free towers but are
-- outside it (widening is a recorded follow-up)
#guard [sfIn (.exp (.exp X)), sfIn (.log (.log X)), sfIn (.exp (.add X (.exp X)))] == [false, false, false]
#guard [report (.exp (.exp X)), report (.log (.log X)), report (.exp (.add X (.exp X)))] ==
  ["abs n=2 L=0", "abs n=2 L=0", "abs n=2 L=0"]
-- `e^{1/p₁} + e^{1/p₂} + …` (N4, N6)
def EP (ps : List ℚ) : E := (ps.map fun p => (.exp (q (1 / p)) : E)).foldl .add (q 0)
-- N2 (H2) the fuel is computed from the input; at exhaustion the refusal is `outOfScope` (not
-- `outOfClass`) and carries the last state (the trace is total); with `fuelOf` CE2 builds
def loopOut (fuel : ℕ) (e : E) : String :=
  let c := cfFQ repT 0 (nEL e)
  match loopA c (e.mapC c.ι).subterms e.subterms fuel {} false BSt.init with
  | (.fail w b, _, _) => s!"{refuseS w} trace={b.s.val.length}"
  | (.go _, _, _) => "go"
  | _ => "restart"
#guard fuelOf CE2 == 5
#guard loopOut 1 CE2 == "outOfScope fuel trace=5"
#guard loopOut (fuelOf CE2) CE2 == "go"
-- N6 (v4, re-review L-1) TB-S12's measure: CE2 uses 2 passes and one charged pair; the five-prime
-- sum 5 passes, 4 charged pairs (one re-basing per new prime), within `fuelOf` (11)
#guard passesC (cfFQ repT 0 (nEL CE2)) CE2 == (2, 1)
#guard passesC (cfFQ repT 0 (nEL (EP [2, 3, 5, 7, 11]))) (EP [2, 3, 5, 7, 11]) == (5, 4)
-- N3 (H2) a refusal's trace is the state reached: `x + 1/0` refused at the inverse, with two values
#guard (traceC (cfFQ repT 0 0) (.add X (.inv (q 0)))).s.val.length == 2
-- N4 (v4, re-review H-A: no exponent cap) many primes and large exponents build: `e^{1/2} + … +
-- e^{1/11}` (`t^{2310}`; v3 refused it at the cap); the review's `e + e^{1/2} + … + e^{1/37}`
-- (`t^{2·3·…·37}`, the deep recursion of v2's `combB`); `e^{1/2} + e^{1/1001}`; `e + e^{100000}`;
-- three primes (`e = t³⁰`)
#guard report (EP [2, 3, 5, 7, 11]) == "gen n=0 L=1"
#guard report (.add (.exp (q 1)) (EP [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37])) == "gen n=0 L=1"
#guard report (EP [2, 1001]) == "gen n=0 L=1"
#guard report (.add (.exp (q 1)) (.exp (q 100000))) == "gen n=0 L=1"
#guard report (EP [2, 3, 5]) == "gen n=0 L=1"
-- N4' (v4) the powers by repeated squaring agree with `^` (TB-S0c is proved; these are spot checks)
#guard (npowB (2 : ℚ) 10, npowB (3 : ℚ) 0, zpowB (2 : ℚ) (-3), zpowB (5 : ℚ) 0) == (1024, 1, 1 / 8, 1)
-- N5 re-basing multiplies the divisors: `e^{1/2} + e^{1/4}` gives one entry `E(1/4)`
#guard ((certOf (EP [2, 4])).map fun c => c.ledger) == some [.expK 0 ((1 : K1) / 4)]


/-! ## P: v5 (the lead's decision on v4's confirmation) -/

-- P1 (H-2) `charged` stays duplicate-free; a tower rescale is charged once (C3). The review's `Ed`
-- (`e^{2x} + e^{x²} + exp(½·log x + x + ½·x²)`, where v4 charged one exp position twice) is guarded
-- in `TestsEd.lean`: interpreted, its run takes about 15–20 minutes, too long for every mutant
def chargedOf (e : E) : List (ℕ × ℕ) :=
  let c := cfFQ repT 0 (nEL e)
  (loopA c (e.mapC c.ι).subterms e.subterms (fuelOf e) {} false BSt.init).2.1.charged
#guard [CE2, C1, C3, EP [2, 3, 5, 7, 11]].all fun e => decide (chargedOf e).Nodup
#guard chargedOf C3 == [(0, 4)]
-- P2 (L-2) `rootOverLog` only on `sfIn` inputs: C4 (`√x`, `sfIn`) stays `rootOverLog`; with a
-- non-`sfIn` term beside it (`exp(x·log 2)`, a symbol in a derivation) the run refuses `outOfScope`
#guard report C4 == "rootOverLog"
#guard sfIn (.add C4 (.exp (.mul X (.log (q 2))))) == false
#guard report (.add C4 (.exp (.mul X (.log (q 2))))) == "outOfScope not sfIn"
-- P3 (v5 L-1; signed off, review of v5 N-1) the refuse-everything control, reason-free: every
-- `TowerBuilderFQ` builds `x` (`builder_builds_x`, proved in the draft with `exists_realK` and
-- `x_in_class`); so no builder refuses every input, whatever reason it gives on each
example : ∀ k (T : TowerBuilderFQ k) rep, ∃ c, T.build rep .x = .ok c := builder_builds_x
example (k : ℕ) : ¬ ∃ T : TowerBuilderFQ k, ∀ rep e₀, ∃ why, T.build rep e₀ = .error why := by
  rintro ⟨T, hT⟩
  obtain ⟨c, hc⟩ := builder_builds_x k T (fun _ => FQpair.zero)
  obtain ⟨why, hw⟩ := hT (fun _ => FQpair.zero) .x
  rw [hw] at hc
  cases hc

end Risch.TB.Tests
