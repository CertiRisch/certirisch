import Risch.S2b.Meaning
import Risch.S2b.Run
import Risch.S2b.PointSound

/-!
# ADR 0051 S2b-C2: S2b's run (C-D3 `integrateE`) and what its statements need

Moved verbatim from the signed draft `notes/decisions/0051-draft/v3.4/Draft.lean` (as amended on
`s2b-c`, the lead 2026-12-03: `relRoute` and `runCert` refuse a witness certificate until S2b-W):
* C-D15, C-D15′: `zeroLogs`, `ZeroRebuild`, `zrNone` (the zero-log hook);
* C-D17: `PtProp`, `ptNone`, the library's `zz`/`ptComp`/`ptEnum`/`decEntry`, `ptFuel`,
  `ledgerFreeAt`, `freeE`, with C-S9b `ledgerFreeAt_sound` and C-S9b′ `freeE_sound` (proved);
* C-D3 `integrateE`, with its guards `relRoute_hasW` and `runCert_hasW` (proved);
* C-D6 `S2bIn` and C-D8a `ExpSound`.

Not moved (S2b-P's): C-S9c (`exists_decPt`, its lawful form), `ptDyn`, C-S9d, the headline's
`runE`, `relDyn`, `zrDyn`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe v

variable {k : ℕ}

/-- **C-D15 (v2; the spike's whole-number relations, found on CE2 under the merged builder: a
witness certificate's ledger carries `log 1`).** The log entries whose value side is `1`: their
symbols are `0` in every reading consistent with the ledger (C-S6). The run substitutes `σᵢ ↦ 0`
before the witness and relation routes (executable substitution in `FQ(k+J)`: S2b-N). -/
def zeroLogs {K : Type} [Field K] [DecidableEq K] (Lg : List (LedgerE K)) : List ℕ :=
  Lg.filterMap fun e => match e with
    | .logK i _ b false => if b = 1 then some i else none
    | _ => none

/-- **C-D15′ (v3, re-review "the two new findings": the hook in the run's body now). The zero-log
rebuild** (untrusted, like `rel`): given the input and the symbols `zeroLogs` found (`E(c·σᵢ) = 1`,
so `σᵢ = 0` by C-S6), propose a certificate for the **same input** in which those symbols are `0`
(no `log 1` entry). The run re-checks it with ADR 0055's checker (`repOfC`) and uses it only if it
passes and its ledger has no zero log entry, so soundness holds for any proposer (rule 9c). The
headline's instance `zrDyn` is S2b-W's (the builder re-run with the substitution). -/
abbrev ZeroRebuild (k : ℕ) :=
  FQRep → (e₀ : ExprK (FQ k)) → List ℕ → Option (RepCertC (FQ k) (FQ (k + nEL e₀)))

/-- The rebuild that proposes nothing (the guards' stand-in: the run is then v2's on `log 1`). -/
def zrNone : ZeroRebuild k := fun _ _ _ => none

/-! ## C-D17 (v3.1, the lead's decision on the scope failure: option A, made complete) -/

/-- **C-D17a. A point proposer** (untrusted, like `rel` and `zr`): given the log entries' arguments,
propose rational points. The run re-checks every point with `outSpanAt` (v3.3), so soundness holds
for any proposer (C-S9b; rule 9c). -/
abbrev PtProp := FQRep → ∀ {m : ℕ}, List (FQ m) → List (ℕ → ℚ)

/-- The proposer that proposes nothing (the run is then v3's: `ledgerFreeB` alone). -/
def ptNone : PtProp := fun _ _ _ => []

/-! **C-D17b, C-D17c (v3.4: moved to ADR 0055, `Risch/TB/Point.lean`).** The enumeration of integer
points (`zz`, `ptComp`, `ptEnum`: amendment S's) and the per-entry stop condition `decEntry`
(`outSpanAt` or `relAt`; amendment S′'s). One copy each, the library's. -/
export Risch.TB.FQOps (zz ptComp ptEnum decEntry)

/-- The search with fuel (the guards' instance): for each entry, the first of
`ptEnum 0, …, ptEnum (F − 1)` that decides it against the entries before it. -/
def ptFuel (F : ℕ) : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    ((List.range F).find? fun n => decEntry rep (ptEnum n) (bs.take i) (bs.getD i 0)).map ptEnum

/-- **C-D17e (v3.3: per entry). Ledger freedom at given points**: `ledgerFreeB`'s two halves, with
each log entry certified outside the span of the entries before it (`outSpanAt`) at some point of
`pts`. Whole-list independence follows by induction over prefixes (`indep_of_prefixes`). -/
def ledgerFreeAt (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ)) (L : List (LedgerE (FQ (k + J)))) :
    Bool :=
  let cf := cfFQ rep k J
  let bs := L.filterMap fun e => match e with | .logK _ _ bb _ => some bb | _ => none
  let as := L.map (·.a cf.σ)
  (List.range bs.length).all (fun i => pts.any fun pt => outSpanAt rep pt (bs.take i) (bs.getD i 0)) &&
    (List.range as.length).all fun i =>
      let pre := as.take i
      (spanQS (k := 0) (fun j : Fin pre.length => LvlK.cst 0 (pre.get j))
        (LvlK.cst 0 (as.getD i 0))).isNone

/-- **C-D17f. S2b's freedom check**: ADR 0055's, or the proposer's points. -/
def freeE (rep : FQRep) (pp : PtProp) (k J : ℕ) (L : List (LedgerE (FQ (k + J)))) : Bool :=
  ledgerFreeB (cfFQ rep k J) L || ledgerFreeAt rep k J (pp rep (logBs L)) L

/-- **C-S9b (proved; v3.3: per entry). `ledgerFreeAt` is sound** for every representative and every
point list (C-S9a′ for each entry, then `indep_of_prefixes`). -/
theorem ledgerFreeAt_sound (rep : FQRep) (k J : ℕ) (pts : List (ℕ → ℚ))
    (Lg : List (LedgerE (FQ (k + J)))) (h : ledgerFreeAt rep k J pts Lg = true) :
    LedgerFree (symsFQ k J) Lg := by
  unfold ledgerFreeAt at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.all_eq_true] at h1 h2
  refine ⟨?_, ?_⟩
  · generalize hb : List.filterMap _ Lg = bs at h1
    have hbs : logBs Lg = bs := by
      rw [← hb]; unfold logBs; apply List.filterMap_congr; intro e _; cases e <;> rfl
    rw [hbs]
    refine Risch.TB.indep_of_prefixes bs fun i hi m hm => ?_
    obtain ⟨pt, -, hpt⟩ := List.any_eq_true.mp (h1 i (List.mem_range.mpr hi))
    have := Risch.TB.outSpanAt_sound rep k J pt _ _ hpt m hm
    have he : (⟨(bs.take i).length, by simp⟩ : Fin (bs.take i ++ [bs.getD i 0]).length) =
        ⟨i, by simp; omega⟩ := Fin.ext (by simp; omega)
    rwa [he] at this
  · exact qindep_of_spanQS_none _ fun i hi => h2 i (List.mem_range.mpr (by simpa using hi))

/-- **C-S9b′ (proved). `freeE` is sound** for every representative and every proposer. -/
theorem freeE_sound (rep : FQRep) (pp : PtProp) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : freeE rep pp k J Lg = true) : LedgerFree (symsFQ k J) Lg := by
  unfold freeE at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ledgerFreeB_sound rep k J Lg h
  · exact ledgerFreeAt_sound rep k J _ Lg h

/-- **ADR 0064 N1-D5 (signed off 2026-12-11; amended, W, signed off 2026-12-12: the W check and
parts). The radical route** on a checked certificate's output:
the first candidate whose radical certificate and split pass, whose tower is free of the dependent
symbols, and whose free entries (the ledger without the dependent ones) pass `freeE`; its parts run.
C-D3's `relRoute` answers `ranRel` with it. -/
def radRoute (P : (m : ℕ) → RunParamsE (FQ m)) (rad : RelProp) (pp : PtProp) (rep : FQRep)
    (e₀ : ExprK (FQ k)) (o : RepOutC (FQ k) (FQ (k + nEL e₀))) :
    Option (RadCert × SplitCertR (k + nEL e₀) o.n ×
      List (Σ f : LvlK (FQ (k + nEL e₀)) o.n, RischResultK o.T f)) :=
  let cf := cfFQ rep k (nEL e₀)
  let ok := fun (cand : RadCert × SplitCertR (k + nEL e₀) o.n) =>
    cand.1.check rep k cf.σ o.ledger && cand.2.check k cf.σ o.ledger cand.1 o.top &&
      cand.1.dep.all (fun j => towerFreeOfVar rep (symVar k j) o.T) &&
      freeE rep pp k (nEL e₀) (o.ledger.filter fun ent => !cand.1.dep.contains ent.idx)
  match (rad cf.σ o.ledger o.top).find? ok with
  | none => none
  | some (rc, sc) => some (rc, sc, sc.parts.map fun fi =>
      ⟨fi, rischK₀E (P (k + nEL e₀)) checkTowerS o.T fi⟩)

/-- **C-D3 (v3; v2 M-1, H-3; re-review N-1, N-2, the CE2 hook). S2b's run**, over its run
parameters `P` (`RunParamsE.dyn` in the headline; stubs in the tests, M-1), a relation proposer
`rel` and a zero-log rebuild `zr` (both untrusted), and `kummer` (route (a)'s `notFree` half;
`false` refuses every non-free ledger). Consumes any `TowerBuilderFQ` through its interface.
- ADR 0044's producer first (`viaP`); then the builder's checked certificate (`runCert`): a descent
  gives `ranAbs`/`ranAbsW`, a certified-free ledger `ranGen`/`ranGenW`: **(v3.1)** certified by
  `freeE`, ADR 0055's check or `outSpanAt` per entry at the proposer `pp`'s points (C-D17).
- **(v3)** Otherwise, if the ledger has zero log entries (`log 1`, CE2), the rebuild `zr` is asked
  for a certificate without them; a checked one with none is run the same way.
- Otherwise the relation route (`relRoute`): a candidate is taken only if the relation, the
  irreducibility certificate and the split pass, **the tower is free of `σ_j`** (N-1), and **the
  ledger without `σ_j`'s entry is certified free** (N-2: the parts are run with the other symbols
  generic, so their relations must be absent; `e6`, `e23`). **(S2b-C1, the lead 2026-12-03,
  decision (a))** A certificate with a witness generator (`c.hasW`) is refused (`notFree`) by the
  relation route until S2b-W: `ranRel`'s `Hyp` has no `WitExt`, and in scope (`S2bInR`) no witness
  certificate reaches the route. -/
def integrateE (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp)
    (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k)) : ResultE rep e₀ :=
  match buildS e₀ with
  | some c =>
    match h : repOfS e₀ c with
    | .ok o => .viaP c o h (rischK₀E (P k) checkTowerS o.T o.top)
    | .error _ => fromBuilder
  | none => fromBuilder
where
  /-- The relation route on a checked certificate without a descent (C-D9–C-D11, C-D16; **amended,
  ADR 0064 N1-D5 (signed off 2026-12-11): the radical route**): the first candidate whose radical
  certificate (N1-D2) and split (N1-D3) pass, whose tower is free of the dependent symbols, and whose
  free entries (the ledger without the dependent ones) pass `freeE`; its parts are run. -/
  relRoute (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) : ResultE rep e₀ :=
    -- S2b-C1 (the lead, 2026-12-03, decision (a)): a witness certificate is refused here until S2b-W
    if !kummer || c.hasW then .refused .notFree
    else
      match radRoute P rel pp rep e₀ o with
      | none => .refused .notFree
      | some (rc, sc, parts) => .ranRel c o h hd rc sc parts
  /-- A checked certificate, run; `onNotFree` is called without a descent and a free ledger.
  **(S2b-C2, the lead 2026-12-03, decision (1))** A certificate with a witness generator
  (`c.hasW`) is refused (`notFree`) until S2b-W, which realizes `WitExt`; `S2bInR` excludes every
  input producing one, so no completeness in scope is lost. The `ranAbsW`/`ranGenW` branches stay
  for S2b-W. -/
  runCert (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
      (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
      (onNotFree : o.descent = none → ResultE rep e₀) : ResultE rep e₀ :=
    -- S2b-C2 (the lead, 2026-12-03, decision (1)): a witness certificate is refused until S2b-W
    if c.hasW then .refused .notFree else
    match hd : o.descent with
    | some (T₀, top₀) =>
      let r := rischK₀E (P k) checkTowerS T₀ top₀
      if c.hasW then .ranAbsW c o h T₀ top₀ hd r else .ranAbs c o h T₀ top₀ hd r
    | none =>
      if freeE rep pp k (nEL e₀) o.ledger then
        let r := rischK₀E (P (k + nEL e₀)) checkTowerS o.T o.top
        if c.hasW then .ranGenW c o h hd r else .ranGen c o h hd r
      else onNotFree hd
  fromBuilder : ResultE rep e₀ :=
    let cf := cfFQ rep k (nEL e₀)
    match B.build rep e₀ with
    | .error w => .refused (.builder w)
    | .ok c =>
      match h : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c with
      | .error m => .refused (.unchecked m)
      | .ok o =>
        runCert c o h fun hd =>
          -- (v3) the zero-log hook (C-D15′): only where the certificate would otherwise end in
          -- the relation route, so every other answer is unchanged (conservativity, N-7)
          match zeroLogs o.ledger, zr rep e₀ (zeroLogs o.ledger) with
          | _ :: _, some c' =>
            match h' : repOfC cf.ι (nEL e₀) cf.σ (e₀.mapC cf.ι) c' with
            | .ok o' =>
              if (zeroLogs o'.ledger).isEmpty then runCert c' o' h' (relRoute c' o' h')
              else relRoute c o h hd
            | .error _ => relRoute c o h hd
          | _, _ => relRoute c o h hd

/-- **(S2b-C1, the lead 2026-12-03, decision (a)) Guard: the relation route refuses a witness
certificate** (`c.hasW`), whatever the proposer, so `ranRel`'s answers come only from certificates
without witness generators (C-S7's `ranRel` branch, `ranRel_notElementary_sound`'s `hW`). -/
theorem relRoute_hasW (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (pp : PtProp) (kummer : Bool) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (hW : c.hasW = true) :
    integrateE.relRoute (P := P) (rel := rel) (pp := pp) (kummer := kummer) (rep := rep) (e₀ := e₀)
      c o h hd = ResultE.refused .notFree := by
  simp [integrateE.relRoute, hW]

/-- **(S2b-C2, the lead 2026-12-03, decision (1)) Guard: `runCert` refuses a witness certificate**
(`c.hasW`), whatever the parameters and `onNotFree`, so no `ranAbsW`/`ranGenW` answer is given until
S2b-W. -/
theorem runCert_hasW (P : (m : ℕ) → RunParamsE (FQ m)) (pp : PtProp) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o)
    (onNotFree : o.descent = none → ResultE rep e₀) (hW : c.hasW = true) :
    integrateE.runCert (P := P) (pp := pp) (rep := rep) (e₀ := e₀) c o h onNotFree =
      ResultE.refused .notFree := by
  simp [integrateE.runCert, hW]

/-- **C-D6. S2b's class** (R1; decision 4: `sfIn` only). v3's headline scope is `S2bInR`. -/
def S2bIn (e₀ : ExprK (FQ k)) : Prop := InTransClass e₀ ∧ sfIn e₀ = true

/-- An exp argument mentions a log (`exp(… log u …)`). -/
def expArgHasLog (e₀ : ExprK (FQ k)) : Bool :=
  e₀.subterms.any fun s => match s with
    | .exp a => a.subterms.any fun t => match t with | .log _ => true | _ => false
    | _ => false

/-- **C-D14 (v4, known debt 27 closed: the two exp narrowings of S2b-P removed, the lead
2026-12-09). The headline's scope** (input-only, R1): `S2bIn`, and no exp's argument mentions a
log. Exps may occur inside exps' arguments as far as `sfIn` allows: an x-free exp anywhere in an
x-free exp's argument (`exp(e^e)`, `exp(e²/2)`), and inside an x-dependent exp's argument only in
an x-free summand (`exp(x + e)`; `exp(x·e)` is outside `sfIn`). -/
def S2bInR (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ expArgHasLog e₀ = false

/-- **S3-D1 (C-D14′, ADR 0063 step 3). The headline's scope on step 2's class, for a representative
`rep`:** `S2bInR` (C-D14 v4), or ADR 0055's transcendental class with a run whose pass 1 keeps an
empty ledger and pushes no witness generator (`NoLedgerRun`, ADR 0063 S2-D2c v3). Indexed by `rep`
because the run's configuration takes it; `S2bInR` stays input-only. -/
def S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bInR e₀ ∨ (InTransClass e₀ ∧ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)

/-- **S3-S2. Conservativity: the widened scope contains the signed one**, for every
representative. -/
theorem S2bInW_of_S2bInR (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInR e₀) : S2bInW rep e₀ :=
  .inl h

/-- **S4-D5 (C-D14″, ADR 0063 step 4; signed off 2026-12-11). The headline's scope after step 4**:
step 3's, or the class with independent ledger constants and no witness generator in pass 1. -/
def S2bInW₂ (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bInW rep e₀ ∨ (InTransClassI rep e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀)

/-- **S4-S1c (ADR 0063 step 4). Conservativity of the scope.** -/
theorem S2bInW₂_of_S2bInW (rep : FQRep) (e₀ : ExprK (FQ k)) (h : S2bInW rep e₀) :
    S2bInW₂ rep e₀ :=
  .inl h

open Risch.Analytic in
/-- **C-D8a (v3, re-review N-6). Soundness of a run on every input** (ADR 0052's A-D6 `sound`): in
every structure where `e₀` is defined, an answer's hypothesis gives its claim. -/
def ExpSound {rep : FQRep} (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop :=
  ∀ (e₀ : ExprK (FQ k)) (C L : Type) [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (κ : FQ k →+* C), (∀ c : C, (algebraMap C L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
    e₀.Defined ((algebraMap C L).comp κ) S X → (run e₀).Hyp κ S → (run e₀).Holds κ S X

end Risch.S2b
