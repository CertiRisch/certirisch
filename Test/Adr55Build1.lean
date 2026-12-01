import Risch.TB.Interface

/-!
# ADR 0055, stage 1: the amendments' permanent controls and guards

The lead's decisions (2026-11-25/26, ADR 0055 "Stage 1 build"):

* **Negative controls** (checker): the symbol-carrying ledger probes (`exp x`, `exp 0` with
  `[logK 0 1 σ₀]`), the negative unused exact entry (`exp 0` with `[logK 0 1 (−1)]`), and the
  shift outside `K₀`'s multiples of one symbol (`log x + (−log x)`, `genL (1/σ₀)`). Each is
  rejected, with its reason. The honest variants (the same certificates repaired) are accepted.
* **Guards** (builder, through the interface `buildFQ`): the nested-constant inputs still build
  `gen`; the `(c·x)^m` shape gets an **absolute** log entry, as the sample's three S-A
  certificates do (those three take 129–516 s compiled and are measured by the corpus runner,
  not here).
-/

namespace Risch.TB.Build1Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)

/-- The checker's verdict: `ok`, or its reason. -/
def chk (e : E) (c : RepCertC K0 (FQ (0 + nEL e))) : String :=
  let cf := cfFQ repT 0 (nEL e)
  match repOfC cf.ι cf.J cf.σ (e.mapC cf.ι) c with
  | .error m => m
  | .ok o => s!"ok descent={o.descent.isSome}"

/-! ## Negative controls (checker) -/

/-- `exp x`, ledger `[logK 0 1 σ₀]` (a symbol, unused). -/
def e₀ : E := .exp .x
def σ₀ : FQ (0 + nEL e₀) := (cfFQ repT 0 (nEL e₀)).σ.getD 0 0
def cert₀ (b : FQ (0 + nEL e₀)) (ab : Bool) (b₀ : K0) : RepCertC K0 (FQ (0 + nEL e₀)) :=
  { visit := [(0, .plain), (1, .genE 1 [] 0 [])]
    ledger := [.logK 0 1 b ab]
    descent := some ⟨1, TowerK.base.snoc (.exp (LvlK.x 0)), LvlK.t 0, [.logK 0 1 b₀ ab], [], []⟩ }

-- as exact, the entry has no use, so the exact-flag check rejects it first; as absolute it reaches
-- the descent check
#guard chk e₀ (cert₀ σ₀ false 0) == "an exact log entry has no odd lone use"
#guard chk e₀ (cert₀ σ₀ true 0) == "descent: the ledger is not over K₀"

/-- `exp 0` (`rwE`, no generator), the same symbol entry. -/
def e₁ : E := .exp (.cst 0)
def cert₁ (b : FQ (0 + nEL e₁)) (ab : Bool) (b₀ : K0) : RepCertC K0 (FQ (0 + nEL e₁)) :=
  { visit := [(0, .plain), (1, .rwE [] [])]
    ledger := [.logK 0 1 b ab]
    descent := some ⟨0, TowerK.base, 1, [.logK 0 1 b₀ ab], [], []⟩ }
def σ₁ : FQ (0 + nEL e₁) := (cfFQ repT 0 (nEL e₁)).σ.getD 0 0

#guard chk e₁ (cert₁ σ₁ false 0) == "an exact log entry has no odd lone use"
#guard chk e₁ (cert₁ σ₁ true 0) == "descent: the ledger is not over K₀"

-- The negative unused entry: as exact (`log (−1)`, which would need `−1 ∈ P`), rejected (no odd lone use); as absolute (`½ log 1`) it is harmless and accepted.
#guard chk e₁ (cert₁ (-1) false (-1)) == "an exact log entry has no odd lone use"
#guard chk e₁ (cert₁ (-1) true (-1)) == "ok descent=true"

/-- Honest controls: an exact entry with an odd lone use (`log 2` visited as `rwL 1 [] [1]`) is
accepted; an absolute one used with an odd coefficient is rejected (the visit's evenness check),
and with an even one (`rwL 2 [] [2]`: `v² = 2²`) accepted. -/
def e₃ : E := .log (q 2)
def cert₃ (ab : Bool) (m : ℤ) (N : ℕ := 1) : RepCertC K0 (FQ (0 + nEL e₃)) :=
  { visit := [(0, .plain), (1, .rwL N [] [m])]
    ledger := [.logK 0 1 (2 : FQ (0 + nEL e₃)) ab]
    descent := none }

#guard chk e₃ (cert₃ false 1) == "ok descent=false"
#guard chk e₃ (cert₃ true 1) == "position 1: witness length"
#guard chk e₃ (cert₃ true 2 2) == "ok descent=false"
#guard chk e₃ (cert₃ false 2) == "an exact log entry has no odd lone use"

/-- The shift probe: `log x + (−log x)`, the log generator shifted by `1/σ₀` (not `K₀` or a
`K₀`-multiple of one symbol); the two values cancel, so only the shift check rejects it. With
the shift `σ₀` (witness `(1, some 0)`) it is accepted. -/
def e₄ : E := .add (.log .x) (.neg (.log .x))
def σ₄ : FQ (0 + nEL e₄) := (cfFQ repT 0 (nEL e₄)).σ.getD 0 0
def cert₄ (h : FQ (0 + nEL e₄)) (w : K0 × Option ℕ) : RepCertC K0 (FQ (0 + nEL e₄)) :=
  { visit := [(0, .plain), (1, .genL h), (2, .plain), (3, .plain)]
    ledger := []
    descent := some ⟨1, TowerK.base.snoc (.log (LvlK.x 0) (LvlK.x_ne_zero 0)), 0, [], [w], []⟩ }

#guard chk e₄ (cert₄ σ₄⁻¹ (1, some 0)) == "descent: a shift is not over K₀"
#guard chk e₄ (cert₄ σ₄⁻¹ (0, none)) == "descent: a shift is not over K₀"
#guard chk e₄ (cert₄ σ₄ (1, some 0)) == "ok descent=true"

/-! ## Guards (builder) -/

/-- The interface's outcome, re-checked, with the ledger's flags (`a` absolute, `e` exact). -/
def report (e : E) : String :=
  let cf := cfFQ repT 0 (nEL e)
  match buildFQ repT 0 e with
  | .error _ => "refused"
  | .ok c =>
    match repOfC cf.ι cf.J cf.σ (e.mapC cf.ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o =>
      let fl := String.ofList (o.ledger.filterMap fun ent => match ent with
        | .logK _ _ _ ab => some (if ab then 'a' else 'e') | _ => none)
      s!"{if o.descent.isSome then "abs" else "gen"} logs={fl}"

/-- The nested-constant inputs (ADR 0055, stage 1, decision (1)'s probe): built `gen`. -/
def nested : List E :=
  [ .exp (.exp (q (1/2))),
    .mul (.exp (.exp (q (1/2)))) X,
    .exp (.mul (.log (q 2)) (.log (q 3))),
    .mul (.log (.log (q 2))) X,
    .mul (.exp X) (.exp (.exp (q (1/2)))),
    .mul (.mul (.exp (.exp (q (1/2)))) (.exp (.neg (.exp (q (1/2)))))) X,
    .mul (.mul X (.exp X)) (.mul (.exp (.exp (q (1/2)))) (.inv (.exp (.exp (q (1/2)))))),
    .add (.add (.mul (.log (.log (q 2))) X) (.neg (.mul (.log (.log (q 2))) X))) X,
    .exp (.mul X (.exp (q (1/2)))) ]

#guard nested.all fun e => (report e).startsWith "gen "

/-! ## The positivity witness (stage 2, the lead 2026-11-27)

`exp(x + log c)` (`c` a parameter) builds with a descent and one exact log entry `log c`; its witness
is the input's node `log c` (`p = 2`), `n = 1`, `q = 1`. Perturbed witnesses are rejected by the
checker's `posOK`; the honest certificate is accepted. Then the measurement's controls
(`0055-draft/build1/runs/poswit/PosCtl.lean`) through the checker's own `posWitOK`, with the
builder's search `findPosW`. -/

def pc : E := .cst (FQ.fvar 0 0)
def e₅ : E := .exp (.add X (.log pc))
def cert₅ : RepCertC K0 (FQ (0 + nEL e₅)) :=
  match buildFQ repT 0 e₅ with
  | .ok c => c
  | .error _ => ⟨[], [], none⟩
def withPosW (w : List (ℕ × ℤ × ℚ)) : RepCertC K0 (FQ (0 + nEL e₅)) :=
  { cert₅ with descent := cert₅.descent.map fun d => { d with posW := w } }

#guard report e₅ == "abs logs=e"
#guard (cert₅.descent.map (·.posW)) == some [(2, 1, 1)]
#guard chk e₅ cert₅ == "ok descent=true"
-- no witness (the default item points at `x`), an even `n`, a negative or wrong `q`, a node that
-- is not a `log`, `n = −1` (the constant is `c`, not `c⁻¹`)
#guard [[], [(2, 2, 1)], [(2, 1, -1)], [(2, 1, 2)], [(0, 1, 1)], [(1, 1, 1)], [(2, -1, 1)]].all
  fun w => chk e₅ (withPosW w) == "descent: an exact log entry has no positivity witness"

/-- The search over an input, then the checker's verdict on what it found. -/
def pw (e : E) (b : K0) : Option (ℕ × ℤ × ℚ) :=
  (findPosW e.subterms b).filter fun w => posWitOK e.subterms b w

-- honest: log 2 with b = 2; log(2·eˣ) with b = 2; log(c·eˣ) with b = c; log(c³·x) with log x a
-- subterm (n = 3); log(1/c) (n = −1)
#guard (pw (.log (q 2)) 2).isSome
#guard (pw (.log (.mul (q 2) (.exp X))) 2).isSome
#guard (pw (.log (.mul pc (.exp X))) (FQ.fvar 0 0)).isSome
#guard ((pw (.add (.log X) (.log (.mul (.zpow pc 3) X))) (FQ.fvar 0 0)).map (·.2.1)) == some 3
#guard ((pw (.log (.inv pc)) (FQ.fvar 0 0)).map (·.2.1)) == some (-1)
-- refused: b = −2 for log 2; log(−2·eˣ); log(2·x) without log x (x's sign unknown); log(c²)
-- (even only); no log node; b = 0; log(−(c·eˣ)); and the cancelling forgery log(2·x·x⁻¹) (every
-- atom is read, whatever its net exponent)
#guard (pw (.log (q 2)) (-2)).isNone
#guard (pw (.log (.mul (q (-2)) (.exp X))) 2).isNone
#guard (pw (.log (.mul (q 2) X)) 2).isNone
#guard (pw (.log (.zpow pc 2)) (FQ.fvar 0 0)).isNone
#guard (pw (.exp (.mul pc X)) (FQ.fvar 0 0)).isNone
#guard (pw (.log (q 2)) 0).isNone
#guard (pw (.log (.neg (.mul pc (.exp X)))) (FQ.fvar 0 0)).isNone
#guard (pw (.log (.mul (.mul (q 2) X) (.inv X))) 2).isNone
-- the checker alone, on chosen witnesses: q = 0 and an odd `n` with the wrong sign of `q`
#guard !(posWitOK (ExprK.log (q 2)).subterms (2 : K0) (1, 1, 0))
#guard !(posWitOK (ExprK.log (q (-2))).subterms (2 : K0) (1, 1, -1))

-- (stage 2, the lead 2026-11-27) the fallback (`buildCT`'s candidates) is not used on these inputs:
-- `fallbackC` counts the candidates skipped; the measurement runs report every input that uses it
#guard (nested ++ [e₃, e₄, e₅]).all fun e => fallbackC (cfFQ repT 0 (nEL e)) e == 0

-- (stage 2b, the lead 2026-11-28, alternative (4)) Probe5: `inv(exp(½·log(x²)) − x)` builds. The
-- rewrite of `log(x²)` uses the witness generator for `x`, so it gets a fresh entry `σ₀` for some
-- logarithm of `κ = 1` (at `r = −1`: `σ₀ ↦ −2πi`); `exp(½·log(x²))` gets the exp entry
-- `σ₁ = E(σ₀/2)` (at `r = −1`: `σ₁ ↦ −1`, so the value `σ₁·x ↦ −x = |x|`). Before, the formal value
-- was `x` and `inv` refused `undefined` (`0055-draft/s2b/Probe5.lean`).
def probe5 : E := .inv (.add (.exp (.mul (q (1/2)) (.log (.zpow X 2)))) (.neg X))
#guard sfIn probe5
#guard (buildFQ repT 0 probe5).isOk
#guard match buildFQ repT 0 probe5 with
  | .ok c => match c.ledger with
    | [.logK 0 c0 b0 _, .expK 1 a] => c0 == 1 && b0 == 1 &&
        a == (cfFQ repT 0 (nEL probe5)).σ.getD 0 0 / 2
    | _ => false
  | .error _ => false

-- (stage 2b, the lead 2026-11-28, the extended rule) Probe6: once a witness generator exists every
-- log rewrite gets a fresh entry, so `A₁ = log(exp(½·log(x²))·(−1)·x⁻¹)` no longer reuses `σₑ`
-- through `splitSym` (its formal value was `λ/2`, its actual value `0`); the input builds
-- (`0055-draft/s2b/Probe6.lean`).
def probe6W : E := .mul (.exp (.mul (q (1/2)) (.log (.zpow X 2)))) (.inv X)
def probe6A : E := .log (.mul (.exp (.mul (q (1/2)) (.log (.zpow X 2)))) (.mul (q (-1)) (.inv X)))
def probe6 : E := .inv (.add probe6W (.neg (.exp probe6A)))
#guard sfIn probe6
#guard (buildFQ repT 0 probe6).isOk
#guard match buildFQ repT 0 probe6 with
  | .ok c => (c.ledger.filter fun en => match en with | .logK .. => true | _ => false).length == 2
  | .error _ => false

-- Probe7 (stage 2b, 2026-11-28): before any witness generator, a ledger entry's constant can
-- involve an earlier symbol: `x·log(1 + exp 2)` has the ledger `[expK 0 2, logK 1 1 (1 + σ₀)]`
-- (the support invariant's symbols in creation order)
def probe7 : E := .mul X (.log (.add (q 1) (.exp (q 2))))
#guard sfIn probe7
#guard match buildFQ repT 0 probe7 with
  | .ok c =>
    let s0 := (cfFQ repT 0 (nEL probe7)).σ.getD 0 0
    !(c.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false) &&
    match c.ledger with
    | [.expK 0 a, .logK 1 cc b false] => decide (a = 2) && decide (cc = 1) && decide (b = 1 + s0)
    | _ => false
  | .error _ => false


-- Amendment F (the lead, 2026-11-30; ADR 0051 v3.2 re-review R-1): `expVecs`' coprime-base fuel is
-- `log₂ (Π ns) + 1`, from the size. The count-bound fuel `8·n² + 8` (136 steps for two rationals)
-- ran out on `[2, 6¹⁴⁰]`, whose refinement peels one factor 2 per step, so `log 2·log 6¹⁴⁰·e^{x²}`
-- got an uncertified ledger at every point, and the free ledger was refused `notFree` by S2b.
def lg (r : ℚ) : E := .log (q r)
def ex2 : E := .exp (.mul X X)
def f140 : E := .mul (.mul (lg 2) (lg (6 ^ 140))) ex2
def d140 : E := .mul (.mul (lg 2) (lg (2 ^ 140))) ex2
def logCount (e : E) : ℕ := match buildFQ repT 0 e with
  | .ok c => (c.ledger.filter fun en => match en with | .logK .. => true | _ => false).length
  | .error _ => 0
def freeOf (e : E) : Bool := match buildFQ repT 0 e with
  | .ok c => ledgerFreeB (cfFQ repT 0 (nEL e)) c.ledger
  | .error _ => false
#guard (FQOps.expVecs [2, 6 ^ 140]).isSome && (FQOps.expVecs [2, 2 ^ 140]).isSome
-- the count-bound fuel does not reach a coprime base of `[2, 6¹⁴⁰]` (the defect amendment F removes)
#guard !(FQOps.cbase (8 * 4 * 4 + 8) [2, 1, 6 ^ 140, 1]).Pairwise Nat.Coprime
#guard (FQOps.cbase (Nat.log 2 (6 ^ 140 * 2) + 1) [2, 1, 6 ^ 140, 1]).Pairwise Nat.Coprime
-- `log 2·log 6¹⁴⁰·e^{x²}`: two log entries, certified free
#guard logCount f140 == 2 && freeOf f140
-- `log 2·log 2¹⁴⁰·e^{x²}`: the relation `2¹⁴⁰ = 2^140` found, the ledger re-based to one entry
#guard logCount d140 == 1 && freeOf d140

end Risch.TB.Build1Tests
