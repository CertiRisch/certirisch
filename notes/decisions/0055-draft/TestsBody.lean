
/-! # ADR 0055 (draft v1): tests (Appendix B) -/

namespace Risch.TB.Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

abbrev K0 := FQ 0
abbrev K1 := FQ (0 + 3)
def cf : BCfg K0 K1 := cfFQ 0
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
  | .undefined => "undefined" | .rootOverLog => "rootOverLog" | .tooMany => "tooMany"
  | .internal m => s!"internal {m}"

/-- The builder's outcome, re-checked: `abs` (a descent), `gen` (none), with the tower height and
the ledger's length. -/
def report (e : E) : String :=
  match buildC cf e with
  | .error w => refuseS w
  | .ok c =>
    match repOfC ι 3 σ (e.mapC ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o => s!"{if o.descent.isSome then "abs" else "gen"} n={o.n} L={o.ledger.length}"

/-- The checker on a given certificate: `ok`, or the reason. -/
def chk (e : E) (c : RepCertC K0 K1) : String :=
  match repOfC ι 3 σ (e.mapC ι) c with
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
-- C7 `log x + log(−x)`: `κ = −1`, generic
def C7 : E := .add (.log X) (.log (.neg X))
#guard report C7 == "gen n=1 L=1"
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
-- D9 four new log constants: more than three symbols
#guard report (.add (.add (.log pn) (.log (.add pn (q 1))))
    (.add (.log (.add pn (q 2))) (.log (.add pn (q 3))))) == "tooMany"
-- D9b three new log constants: exactly the three symbols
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
-- F5 malformed ledgers: a wrong index, `c = 0`, `b = 0`, four entries;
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
      chk C2 { c2 with ledger := [.expK 0 1, .expK 1 1, .expK 2 1, .expK 3 1] },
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

end Risch.TB.Tests
