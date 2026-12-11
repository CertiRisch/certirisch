import Risch.TB.S8
import Risch.TB.SF
/-!
# ADR 0063 step 2: statement texts (draft for sign-off; proofs are `sorry`)

Not imported by `Risch.lean`. Primed names (`'`) stand for the signed declarations they would
replace; at implementation the primes go and the signed text is amended in place.

The class of S2-S1–S2-S3 is `sfIn e₀ = true ∨ NoLedgerRun cf e₀` (S2-D2c; v2, the lead 2026-12-10,
option (A); v1's `NoSymRun` is kept as S2-S5a's conclusion). Widening (b), as first
drafted (S2-D1, `sfIn'`), is **not** used: it is unsafe (probe B2, `log(2x) + log(x + log x)`, is in
`sfIn'` and builds a tower with `log 2` in a derivation; guard below). It is kept here as the
recorded rejected candidate. Its safe ledger-free cases are inside `NoLedgerRun` (probes B1, B4).
-/
namespace Risch.TB.Step2Draft
open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.Analytic Risch.TB
open scoped Differential

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K]

/-! ## S2-D1. Widening (b), folded in: the degree and leading coefficient at infinity -/

/-- **S2-D1a.** For an expression with no exp or log: its degree in `x` at infinity and its leading
coefficient (numerator's over denominator's). `none` on `0`, on a cancellation of leading terms, and
on any exp or log. Input-only. -/
def ldE : ExprK K₀ → Option (ℤ × K₀)
  | .x => some (1, 1)
  | .cst c => if c = 0 then none else some (0, c)
  | .add a b => do
    let (da, ca) ← ldE a; let (db, cb) ← ldE b
    if da > db then some (da, ca) else if db > da then some (db, cb)
    else if ca + cb = 0 then none else some (da, ca + cb)
  | .mul a b => do
    let (da, ca) ← ldE a; let (db, cb) ← ldE b
    some (da + db, ca * cb)
  | .neg a => (ldE a).map fun (d, c) => (d, -c)
  | .inv a => (ldE a).map fun (d, c) => (-d, c⁻¹)
  | .zpow a z => (ldE a).map fun (d, c) => (z * d, c ^ z)
  | .exp _ | .log _ => none

/-- **S2-D1b (TB-D8 v6, widening (b)).** `sfShape` with one change, in the `log` case: the log of
an `x`-dependent argument with no exp or log, of class `P`, whose leading coefficient at infinity
is `1`, is `P` (no `log c` shift), not `S`. Every other case is TB-D8 v5's text. -/
def sfShape' : ExprK K₀ → SFc × Bool
  | .x => (.P, true)
  | .cst _ => (.P, true)
  | e@(.add a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape' a; let (cb, ob) := sfShape' b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .S ∨ ca = .C) ∧ (cb = .P ∨ cb = .S ∨ cb = .C) then .S
     else .T, oa && ob)
  | e@(.mul a b) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape' a; let (cb, ob) := sfShape' b
    (if ca = .P ∧ cb = .P then .P
     else if (ca = .P ∨ ca = .F ∨ ca = .C) ∧ (cb = .P ∨ cb = .F ∨ cb = .C) then .F
     else if (ca = .S ∧ cb = .P ∧ xFreeE b) ∨ (cb = .S ∧ ca = .P ∧ xFreeE a) then .S
     else .T, oa && ob)
  | e@(.neg a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else sfShape' a
  | e@(.inv a) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape' a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.zpow a _) =>
    if xFreeE e then (if hasELE e then .C else .P, true) else
    let (ca, oa) := sfShape' a
    (if ca = .P then .P else if ca = .F then .F else if ca = .C then .C else .T, oa)
  | e@(.exp a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape' a
    (.F, oa && (ca = .P || ca = .S || ca = .C))
  | e@(.log a) =>
    if xFreeE e then (.C, true) else
    let (ca, oa) := sfShape' a
    -- (v6, widening (b)) a monic level-0 argument: no `log c` shift
    (if ca = .P ∧ hasELE a = false ∧ (ldE a).map Prod.snd = some 1 then .P else .S,
     oa && (ca = .P || ca = .F || ca = .C))

/-- **S2-D1c (TB-D8 v6).** The class, decided on the input alone. -/
def sfIn' (e₀ : ExprK K₀) : Bool := (sfShape' e₀).2

/-! ## S2-D2. The run-dependent hypothesis: the run introduces no constant symbol
(into a generator's derivation). Step 4 removes it. -/

/-- **S2-D2a.** A state's tower is symbol-free: every `wⱼ` (the derivation data of generator `j`)
is the image of a `K₀` element. Reading (D) of "introduces no constant symbol"; TB-S8a's
conclusion, on a state. -/
def SymFreeSt (cf : BCfg K₀ K) (b : BSt K₀ K) : Prop :=
  ∀ j : Fin b.s.n, ∃ w₀ : LvlK K₀ b.s.n, LvlK.mapF cf.ι b.s.n w₀ = b.s.T.w j

/-- **S2-D2b. `NoSymRun`: the builder introduces no constant symbol.** Every pass of pass 1, from
every restart choice `Reached` from `{}`, ends in a symbol-free state (`Sup.BR.st`: refusals and
restarts carry their state too, the trace is total). Run-dependent (it reads `bpass`), not
input-only. Pass 2 is not constrained: its certificate is used only when its mirror gives a
descent, and a descended tower is symbol-free (TB-S8a's first case); otherwise the build falls back
to pass 1's (probe B3: pass 2 brings `log 2` into a derivation, the certificate is pass 1's). Because
a refusing pass also ends in a state, `complete` below is not vacuous on runs that fail. -/
def NoSymRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn → SymFreeSt cf (Sup.BR.st (bpass cf rn sub sub0 [] [] (some [])))

/-- **S2-D2c (v3: the hypothesis, the lead 2026-12-10, options (A) and (A′)).** Every pass of pass
1, from every restart choice `Reached` from `{}`, ends with an empty ledger and no witness generator
among its annotations: no constant symbol occurs in any value of the run's pass 1 (so every built
value is the lift of a `K₀` value), and every generator is a subterm's (so its realization is that
subterm's actual value). It excludes `sfIn` inputs such as `log(2x) + exp(log x)` (probe B7: `log 2`
enters the ledger), so `sfIn` stays a disjunct (its proof is the class walk). `NoSymRun` (S2-D2b)
was insufficient (symbols in values) and witness generators were moved to step 4 (ADR 0063 §9.6,
§9.7). -/
def NoLedgerRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    (Sup.BR.st (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧
    (Sup.BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all
      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true

/-! ## S2-D3. `rootOverLog`'s meaning without `sfIn`; `buildCT`'s guard keyed on `noLedgerB` -/

/-- **S2-D3 (TB-D8 v6).** As v5, with the conjunct `sfIn e₀ = true` dropped from `rootOverLog`.
`buildCT` (TB-D5) keeps its first branch with the guard `w = .rootOverLog ∧ sfIn e₀ = false ∧
noLedgerB cf e₀ = false → outOfScope "symbol in pass 1"` (the lead 2026-12-10: the switch, then option
(A)); nothing else in its body changes. Step 4 lifts the guard under the independence condition. -/
def RefuseC.Meaning' (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => ∀ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

/-! ## Statements -/

/-- **S2-S1 (TB-S8 widened).** The builder builds every input in class: real parameters, defined at
`cS r`, a transcendental chain there, and `sfIn` or a run that introduces no constant symbol. -/
theorem buildFQ_complete' (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) :
    ∃ c, buildFQ rep k e₀ = .ok c := by
  sorry

/-- **S2-S2 (TB-S8a widened).** On the same class the built tower is symbol-free. -/
theorem towerSF' (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j := by
  sorry

/-- **S2-S3 (TB-S12 widened).** The fuel suffices on the same class. -/
theorem fuelOf_sufficient' (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel") := by
  sorry

/-- **S2-S4 (TB-S6's `rootOverLog` clause, without `sfIn`).** Stated on the amended `buildCT`;
here on today's `buildFQ` it is the same text. -/
theorem buildFQ_rootOverLog' (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .rootOverLog) : RefuseC.Meaning' e₀ .rootOverLog := by
  sorry

/-- **S2-S5a (v2). A run with an empty ledger brings no constant symbol into a derivation**: every
pass-1 state's tower is symbol-free (S2-S2's case off `sfIn`, with pass 2's descended certificate). -/
theorem noLedgerRun_noSymRun (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) : NoSymRun (cfFQ rep k (nEL e₀)) e₀ := by
  sorry

/-- **S2-S5b (v2). The check is sound**, for every representative: `noLedgerB` (S2-D4 v2,
`Risch.TB.noLedgerB` v3, the run's pass-1 chain within `fuelOf e₀ + 1` passes, each pass with an
empty ledger and no witness generator) implies `NoLedgerRun`.
Non-vacuity off `sfIn`: `noLedgerB` is true on probe B1 `log(x + log x)` and on the 96 W1 corpus
entries (compiled, §9.6). -/
theorem noLedgerB_spec (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : noLedgerB (cfFQ rep k (nEL e₀)) e₀ = true) : NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ := by
  sorry

/-- **S2-S6 (the interface field, widened).** `TowerBuilderFQ.complete` with `hsf` replaced by
S2-S1's disjunction; the other four fields unchanged. -/
def CompleteField' (k : ℕ)
    (build : FQRep → (e₀ : ExprK (FQ k)) → Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀)))) :
    Prop :=
  ∀ rep e₀ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ →
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ →
    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀) → ∃ c, build rep e₀ = .ok c

example (k : ℕ) : CompleteField' k (buildFQ · k) :=
  fun rep e₀ κ r hκ hdef hch hsf => buildFQ_complete' rep k e₀ κ r hκ hdef hch hsf

/-! ## Sanity guards on the definitions (compiled; no proof needed) -/

-- the rejected candidate S2-D1 (widening (b)): it admits `log x` inside a log argument; v5 does not
-- probe B2, the counterexample: in `sfIn'`, yet its built tower is not symbol-free (`probe32.out`)
#guard sfIn' (ExprK.add (.log (.mul (.cst 2) .x)) (.log (.add .x (.log .x))) : ExprK ℚ) = true
#guard sfIn (ExprK.log (.add .x (.log .x)) : ExprK ℚ) = false
#guard sfIn' (ExprK.log (.add .x (.log .x)) : ExprK ℚ) = true
-- not monic: `log(2x)` stays `S`, so `log(x + log(2x))` stays outside
#guard sfIn' (ExprK.log (.add .x (.log (.mul (.cst 2) .x))) : ExprK ℚ) = false
-- monic through an inverse and a sum: `(x² + 1)/(x − 3)` has leading coefficient 1
#guard (ldE (ExprK.mul (.add (.zpow .x 2) (.cst 1)) (.inv (.add .x (.cst (-3)))) : ExprK ℚ)) =
  some (1, 1)
-- cancellation of leading terms is `none` (no claim), not a wrong coefficient
#guard (ldE (ExprK.add .x (.neg .x) : ExprK ℚ)) = none
-- the v5 exclusions that stay excluded: exp of an `F` argument, log of a `T` argument
#guard sfIn' (ExprK.exp (.exp .x) : ExprK ℚ) = false
#guard sfIn' (ExprK.log (.add .x (.exp .x)) : ExprK ℚ) = false
-- v5's members stay members
#guard sfIn' (ExprK.exp (.add .x (.cst 1)) : ExprK ℚ) = true
#guard sfIn' (ExprK.log .x : ExprK ℚ) = true

end Risch.TB.Step2Draft
