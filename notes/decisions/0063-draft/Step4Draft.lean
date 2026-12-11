import Risch.S2b.CanonRun
import Risch.S2b.HypReal
import Risch.TB.NL.Complete

/-!
# ADR 0063 step 4: statement texts (draft, for sign-off; no proofs)

Step 4 = §9.8's items 1 and 2 (the lead, 2026-12-11, option A): runs whose pass 1 pushes no witness
generator (`NoWitRun`) but may keep a ledger, under the independence of the ledger's constants.

- **Internally** the condition is `IndepRun` (S4-D1): `κ` extends to a ring hom `κ'` on all of
  `FQ (k + J)` that reads every reached pass-1 ledger consistently (C-D4's `ranGen` form).
- **In the headlines** it is `LedgerIndep` (S4-D1h; the lead's decision 2): the actual values of the
  ledger's symbols are `AlgebraicIndependent` over the subfield `κ(FQ k)` of `ℂ`. The pinned
  equivalence is S4-S0.

Item 3 (witness generators) is the `notFree` ADR's (its stage N4).
-/

namespace Risch.TB.Step4Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

section Defs

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **S4-D2 (new). No witness generator in pass 1**: every pass of pass 1, from every restart
choice `Reached` from `{}`, ends with no witness generator among its annotations. `NoLedgerRun`
without its empty-ledger half. -/
def NoWitRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all
      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true

/-- **S4-D2c (new; `Builder.lean` in the build, beside `noLedgerGo`). The loop of `noWitB`**:
`noLedgerGo` without the empty-ledger test. -/
def noWitGo (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) :
    ℕ → BRun K → Bool → Bool
  | 0, _, _ => false
  | f + 1, rn, tw =>
    (let b := match bpass cf rn sub sub0 [] [] (some []) with
      | .go b | .fail _ b | .rescale _ _ b | .rescaleE _ _ b | .rescaleS _ b => b
     !(b.anns.any fun pa => match pa.2 with | .genW .. => true | _ => false)) &&
    (match loopStep cf sub sub0 rn tw with
      | .inl _ => true
      | .inr (rn', tw', _) => noWitGo cf sub sub0 f rn' tw')

/-- **S4-D2c (new). A computable sufficient check for `NoWitRun`** within `fuelOf e₀ + 1` passes.
Untrusted helper; its spec (S4-S7) is what counts. -/
def noWitB (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Bool :=
  noWitGo cf (e₀.mapC cf.ι).subterms e₀.subterms (fuelOf e₀ + 1) {} false

/-- The symbols pass 1's ledgers use: the indices of the entries of every reached pass. -/
def usedSyms (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Set ℕ :=
  {i | ∃ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn ∧
    ∃ ent ∈ (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L,
      ent.idx = i}

/-- **S4-D1 (new; internal). The run's ledger read at the actual constants by one ring hom**: `κ`
extends to `κ' : K →+* ℂ` (injective, since `K` is a field) under which every reached pass-1
ledger is consistent in `cS r` (TB-D7's `LedgerConsistent`: each entry's `E(a) = b`). -/
def IndepRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) : Prop :=
  ∃ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) ∧
    ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →
      LedgerConsistent cf.σ
        (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ' (cS r)

/-- **S4-D1h (new; the headlines' form, the lead's decision 2). The ledger's constants are
algebraically independent over `κ(FQ k)`**: there are values `s` of the used symbols,
`AlgebraicIndependent` over the subfield `κ.fieldRange` of `ℂ`, such that every reading `κ'` of
`K` that extends `κ` and sends each used symbol to its value reads every reached pass-1 ledger
consistently in `cS r`. (So `s` are the actual constants: `log 2`, `e`, `e^{κ c₀}`, ….) -/
def LedgerIndep (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) : Prop :=
  ∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (fun i : usedSyms cf e₀ => s i) ∧
    ∀ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ usedSyms cf e₀, κ' (cf.σ.getD i 0) = s i) →
      ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →
        LedgerConsistent cf.σ
          (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ' (cS r)

/-- **S4-D6 (amends TB-D8 v5 `RefuseC.Meaning`; takes the run's configuration).** (Built in place, 4.4:
`RefuseC.Meaning (cf : BCfg K₀ K) (e₀ : ExprK K₀)` in `Interface.lean`, after `LedgerIndep`; E1 signed
off 2026-12-11: C-D7 `RefuseE.Meaning rep S e₀` reads a builder refusal as
`w.Meaning (cfFQ rep k (nEL e₀)) e₀`, and C-D8's `refused_meaning` reads `why.Meaning rep S e₀`.) `rootOverLog`:
wherever `e₀` is defined at real parameter values **and the run is in step 4's class there**
(`sfIn`, or an empty-ledger witness-free pass 1, or a witness-free pass 1 whose ledger constants are
independent), its chain is not transcendental. The rest as v5. -/
def RefuseC.Meaning₄ (cf : BCfg K₀ K) (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => ∀ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

/-- **S4-D7 (amends `buildCT`'s guard; the lead's decision 3).** The `rootOverLog` guard keyed on
`noWitB` instead of `noLedgerB`: the ledger half is lifted; a witness generator in pass 1 (the
`notFree` ADR's N4) still answers `outOfScope`. The second clause is unchanged. In the build this
replaces the `if` in `buildCT`'s `.fail` branch. -/
def guard₄ (cf : BCfg K₀ K) (e₀ : ExprK K₀) (w : RefuseC) (b : BSt K₀ K) : RefuseC :=
  if w = .rootOverLog ∧ sfIn e₀ = false ∧ noWitB cf e₀ = false then
    .outOfScope "witness generator in pass 1"
  else if w = .undefined ∧
      b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
    .outOfScope "undefined after a witness generator"
  else w

/-- **Sanity (degenerate row: a ledger value in the base, as I6 at `κ c₀ = log 2`).** A used
symbol whose value lies in `κ(FQ k)` makes the headline condition false, so nothing is claimed
there. Proved. -/
theorem not_indep_of_mem_base {K₀ : Type} [Field K₀] {κ : K₀ →+* ℂ} {U : Set ℕ} (s : ℕ → ℂ)
    (i : U) (h : s i ∈ κ.fieldRange) : ¬ AlgebraicIndependent κ.fieldRange (fun j : U => s j) := by
  intro hA
  apply hA.transcendental i
  exact isAlgebraic_algebraMap (R := κ.fieldRange) (A := ℂ) ⟨s i, h⟩

/-- **Sanity (degenerate row: `J = 0` or no symbol used).** The empty family is independent. Proved. -/
theorem indep_empty {K₀ : Type} [Field K₀] (κ : K₀ →+* ℂ) (s : ℕ → ℂ) :
    AlgebraicIndependent κ.fieldRange (fun j : (∅ : Set ℕ) => s j) :=
  algebraicIndependent_empty_type

end Defs

section FQ

variable {k : ℕ}

/-- **S4-D4 (new). The transcendental class with independent ledger constants**, for a
representative `rep`: defined at real parameter values `κ`, transcendental chain there, and the
run's ledger constants independent over `κ(FQ k)` there (the same `κ`, `r`). -/
def InTransClassI (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧
    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r

/-- **S4-D5 (C-D14″, new). The headline's scope after step 4**: step 3's, or the class with
independent ledger constants and no witness generator in pass 1. -/
def S2bInW₂ (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  Risch.S2b.S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)

/-- **S4-S0 (new; pinned). The headline form and the internal form agree.** `→`: extend `κ` and
the values `s` of the used symbols to a ring hom on `FQ (k + J)` (the unused symbols sent to values
independent of the rest; `ℂ` has infinite transcendence degree over any countable subfield).
`←`: `s := κ' ∘ σ`; a subfamily of the injective `κ'`'s variables is independent.
(Restated under `NoWitRun`, D2(b), the lead 2026-12-11: `←` reads the ledger's symbol order, proved
for witness-free passes.) -/
theorem ledgerIndep_iff (rep : FQRep) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r ↔ IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r := by
  sorry

/-- **S4-S1a (new). Conservativity: an empty-ledger witness-free run is witness-free.** -/
theorem noWitRun_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) : NoWitRun cf e₀ := by
  sorry

/-- **S4-S1b (new). Conservativity: an empty ledger has independent constants**, at every `κ`, `r`
(no symbol is used: the empty family is independent, every ledger is `[]`). This is step 4's
non-vacuity, with step 3's `log(log x)` (S3-N1; the lead's decision 4). -/
theorem ledgerIndep_of_noLedgerRun {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : NoLedgerRun cf e₀) (κ : K₀ →+* ℂ) (r : ℝ) :
    LedgerIndep cf e₀ κ r := by
  sorry

/-- **S4-S1c (new). Conservativity of the scope.** -/
theorem S2bInW₂_of_S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) (h : Risch.S2b.S2bInW rep e₀) :
    S2bInW₂ rep e₀ :=
  .inl h

/-- **S4-S2 (TB-S8, amended in place; also `TowerBuilderFQ.complete`'s field, with the same third
disjunct).** On the transcendental class at `κ`, `r`, the builder returns a certificate when the
input is `sfIn`, or pass 1 keeps an empty ledger and pushes no witness, or pass 1 pushes no witness
and its ledger constants are independent over `κ(FQ k)`. -/
theorem buildFQ_complete (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨
      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) :
    ∃ c, buildFQ rep k e₀ = .ok c := by
  sorry

/-- **S4-S2b (TB-S12, amended in place).** The fuel suffices on witness-free runs. (If 4.3 finds
that no-repeat on ledger runs needs the independence, this statement takes `κ`, `r` and
`LedgerIndep` as S4-S2 does; recorded as a risk.) -/
theorem fuelOf_sufficient (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoWitRun (cfFQ rep k (nEL e₀)) e₀) :
    buildFQ rep k e₀ ≠ .error (.outOfScope "fuel") := by
  sorry

/-- **S4-S3 (TB-S6, `TowerBuilderFQ.refused_meaning`, amended: the meaning takes the run's
configuration).** -/
theorem buildFQ_refused_meaning (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildFQ rep k e₀ = .error why) : RefuseC.Meaning₄ (cfFQ rep k (nEL e₀)) e₀ why := by
  -- built in place (4.4): `... : RefuseC.Meaning (cfFQ rep k (nEL e₀)) e₀ why`
  sorry

/-- **S4-S4 (new). On a witness-free run, a built certificate has no witness generator, and if it
has no descent its ledger is a reached pass-1 ledger** (pass 1's last). A certificate with a descent
may be pass 2's, whose ledger can differ from pass 1's (4.0: 6 of 793 ledger runs, all with a
descent, so `ranAbs`, whose hypothesis reads the certificate's own ledger through `LedgerValues`). -/
theorem buildFQ_noWit_cert (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) :
    c.hasW = false ∧ (c.descent = none → ∃ rn,
      Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms rn ∧
      c.ledger = (BR.st (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
        e₀.subterms [] [] (some []))).L) := by
  sorry

/-- **S4-S5 (new). Independent ledger constants make a built certificate's ledger free when it has
no descent** (so `freeE` passes by `freeE_complete`, with no re-proof of F1 off `sfIn`; a descent
goes to `ranAbs`, which reads no freeness). -/
theorem ledgerFree_of_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hκ : RealK κ) (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    {c : RepCertC (FQ k) (FQ (k + nEL e₀))} (hb : buildFQ rep k e₀ = .ok c) (hd : c.descent = none) :
    LedgerFree (symsFQ k (nEL e₀)) c.ledger := by
  sorry

/-- **S4-S7 (new). `noWitB`'s spec.** -/
theorem noWitB_spec {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
    [ConstSpan K₀] [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    (cf : BCfg K₀ K) (e₀ : ExprK K₀) (h : noWitB cf e₀ = true) : NoWitRun cf e₀ := by
  sorry

end FQ

end Risch.TB.Step4Draft

namespace Risch.S2b.Step4Draft

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Analytic
open Risch.TB.Step4Draft
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

/-- **S4-S8 (C-S2, amended in place: `S2bInW rep` → `S2bInW₂ rep`).** -/
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) := by
  sorry

/-- **S4-S8b (A2-S8, amended in place).** C-S2 for the executed run with `repCanon`. -/
theorem integrateE_completeOn_repCanon {k : ℕ} :
    ExpCompleteOn (S2bInW₂ repCanon) (runE (towerBuilderFQ k) repCanon) := by
  sorry

/-- **S4-S6 (new; C-S1 extended; restated, E2 option (a), signed off 2026-12-11: for the headline's
run `runE (towerBuilderFQ k) rep`). Independence is exactly what a `ranGen` answer needs**: on a
witness-free run, at real parameter values where `e₀` is defined and the ledger's constants are
independent over `κ(FQ k)`, every answer's hypothesis holds, `ranGen` included. (§11.17, E3,
option (i), signed off 2026-12-11: `ranGen`'s `Hyp` reads the certificate through `κ'`, `CertInAκ`,
instead of `CertInA`, whose subring misses pass 1's exponent `1/σ₀` in `x·exp(1/log 2)`. Proved.) -/
theorem hyp_real_indep (rep : FQRep) (e₀ : ExprK (FQ k))
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)
    (hcase : match runE (towerBuilderFQ k) rep true e₀ with
      | .ranRel .. => False
      | _ => True) :
    (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r) := by
  sorry

end Risch.S2b.Step4Draft
