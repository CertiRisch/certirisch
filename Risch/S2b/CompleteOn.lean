import Risch.S2b.FreeRun
import Risch.S2b.NoLedgerCert
import Risch.S2b.NoWitCert
import Risch.S2b.IntegrateESound
import Risch.S2b.RadDyn
import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 S2b-P3: the headline C-S2

Moved verbatim from the v3.4 draft: C-D5 `ResultE.Decided`, C-D7 `RefuseE.Meaning`, C-D8
`ExpCompleteOn`, C-D13 `relDyn` and C-D15″ `zrDyn` with their signed placeholder bodies (signed off
2026-12-07: no relation candidates; `zrNone`), and C-D3′ `runE` as amended (signed off 2026-12-07).
C-S2 `integrateE_completeOn`: S2b is complete on `S2bInR`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.Roots
open Risch.Build (ExpLog)
open scoped Differential

variable {k : ℕ}

/-- **C-D5 (v2). Decided.** -/
def ResultE.Decided {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Prop
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r
  | .ranGenW _ _ _ _ r =>
    match r with
    | .integral _ _ | .notElementary => True
    | _ => False
  | .ranRel _ _ _ _ _ _ parts =>
    parts.all (fun pr => match pr.2 with | .integral .. => true | _ => false) = true ∨
    parts.any (fun pr => match pr.2 with | .notElementary => true | _ => false) = true
  | .refused _ => False

/-- **C-D7 (amended, ADR 0063 E1, signed off 2026-12-11: takes `rep`).** A builder refusal means
what TB-D8 (v7, S4-D6) says at the run's configuration `cfFQ rep k (nEL e₀)`. -/
def RefuseE.Meaning (rep : FQRep) (S : ExprK (FQ k) → Prop) (e₀ : ExprK (FQ k)) : RefuseE → Prop
  | .builder w => w.Meaning (cfFQ rep k (nEL e₀)) e₀
  | _ => ¬ (ValidC e₀ ∧ S e₀)

/-- **C-D8 (v3; amended, ADR 0063 E1, signed off 2026-12-11: `refused_meaning` reads
`why.Meaning rep S e₀`). ADR 0052's `CompleteOn` (A-D6) for exp towers over `FQ k`.** No
`refused_of_invalid` field (decision 3, the lead). `sound` is on every input (`ExpSound`). -/
structure ExpCompleteOn {rep : FQRep} (S : ExprK (FQ k) → Prop)
    (run : (e₀ : ExprK (FQ k)) → ResultE rep e₀) : Prop where
  sound : ExpSound run
  total : ∀ e₀, ValidC e₀ → S e₀ → (run e₀).Decided
  refused_meaning : ∀ e₀ why, run e₀ = .refused why → why.Meaning rep S e₀

/-- **C-D13. The relation proposer of the headline** (untrusted, computable). **ADR 0064 N1.2: its body
is `radDyn`** (signed off 2026-12-12, §9, with §10's `gensOf` and §13's multiplier): `splitLedger`,
the Smith-form generators `gensOf`, and the split `reduceTop`. Soundness holds for any proposer
(N1-S3). -/
def relDyn : RelProp := RadDyn.radDyn

/-! ## ADR 0064 N1-D7: N1's scope -/

/-- **N1-D7′ (new, (G1); signed off 2026-12-12, ADR 0064 §14.3). The radicals stay out of the tower and out of the radicands**, on every
pass of pass 1 from every reached choice (as `NoWitRun`). The pass's ledger is split as the run
splits it (`splitLedger`, C-D13's signed body), and then:
- (i) the tower's generators are free of every dependent symbol (`radRoute`'s own check);
- (ii) every log entry on which a dependent entry has a nonzero coordinate has an argument free of
  every dependent symbol (so the radicands `w_g` and the free factors `w′_j` are free);
- (iii) **(ADR 0064 §16.13, signed off 2026-12-13)** every ledger entry's data have denominators free of
  every dependent symbol (`RadCert.check`'s last clause: the ledger lies in `R_D`).
**(R1, signed off 2026-12-13)** The clauses read the canonical representative (`canonRep`). -/
def RadFlatRun (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let deps := (RadDyn.splitLedger cf.σ st.L).2
    let dep := deps.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    (∀ j ∈ dep, towerFreeOfVar canonRep (symVar k j) st.s.T = true) ∧
    (∀ d ∈ deps, ∀ ir ∈ d.2, ir.2 ≠ 0 → ∀ j ∈ dep,
      freeOfVar canonRep (symVar k j) ((st.L.getD ir.1 (.expK 0 0)).b cf.σ) = true) ∧
    ∀ ent ∈ st.L, ∀ j ∈ dep,
      denFreeOfVar canonRep (symVar k j) (ent.a cf.σ) = true ∧
        denFreeOfVar canonRep (symVar k j) (ent.b cf.σ) = true


/-- **N1-D7″ (new, K; signed off 2026-12-12, ADR 0064 §16.7). The radical algebra is a field**, on every pass of pass 1 from every reached
choice (as `RadFlatRun`). The pass's ledger is split as the run splits it (`splitLedger`), with the
run's Smith-form generators (`gensOf`, C-D13's signed body). The algebra
`F[T_g] / (T_g^{n_g} − w_g)` over the free field `F` (N1-D6's `freeField`) is a field, where the
`w_g` are the generators' radicands. -/
def KummerRun (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let sp := RadDyn.splitLedger cf.σ st.L
    let dep := sp.2.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    ∀ gens ders, RadDyn.gensOf st.L sp.1 sp.2 = some (gens, ders) →
      ∃ w : Fin gens.length → freeField rep k (nEL e₀) dep,
        (∀ g, (w g : FQ (k + nEL e₀)) = freeMono cf.σ st.L (gens.get g).ns) ∧
        IsField (MvPolynomial (Fin gens.length) (freeField rep k (nEL e₀) dep) ⧸
          Ideal.span (Set.range fun g : Fin gens.length =>
            MvPolynomial.X (R := freeField rep k (nEL e₀) dep) g ^ (gens.get g).n -
              MvPolynomial.C (σ := Fin gens.length) (w g)))

open Risch.Analytic in
/-- **N1-D7‴ (new, (d); signed off 2026-12-13, ADR 0064 §16.19). The free constants are independent, and with the dependent
symbols read by `ψ` they read the ledger**, on every pass of pass 1 from every reached choice (as
`RadFlatRun`). The pass's ledger is split as the run splits it (`splitLedger`). There are values `s`
of the symbols such that the pass's free used symbols (`U`: entries' symbols outside `dep`) have
values algebraically independent over `κ(FQ k)`, and every reading `κ'` of `FQ (k + J)` extending `κ`
with the free used symbols at `s`, together with every evaluation `ψ` of `R_D` agreeing with `κ'` on
`F` with the dependent symbols at `s`, reads every ledger entry consistently in `cS r` (`HypRad`'s
ledger clause). `LedgerIndep` with the dependent symbols read by `ψ` instead of `κ'`
(`LedgerIndep` itself is false on every pass with a dependent entry: `σ_d² = 2` at the values). -/
def LedgerIndepN1 (rep : FQRep) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∃ s : ℕ → ℂ, ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let dep := (RadDyn.splitLedger cf.σ st.L).2.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    let U : Set ℕ := {i | (∃ ent ∈ st.L, ent.idx = i) ∧ i ∉ dep}
    AlgebraicIndependent κ.fieldRange (fun i : U => s i) ∧
    ∀ (κ' : FQ (k + nEL e₀) →+* ℂ) (ψ : radRing rep k (nEL e₀) dep →+* ℂ),
      (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ U, κ' (cf.σ.getD i 0) = s i) →
      (∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), y ∈ freeField rep k (nEL e₀) dep →
        ψ ⟨y, hy⟩ = κ' y) →
      (∀ j ∈ dep, ∀ hj : cf.σ.getD j 0 ∈ radRing rep k (nEL e₀) dep, ψ ⟨_, hj⟩ = s j) →
      ∀ ent ∈ st.L, ∃ (ha : ent.a cf.σ ∈ radRing rep k (nEL e₀) dep)
          (hb : ent.b cf.σ ∈ radRing rep k (nEL e₀) dep),
        algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩) ∈ (cS r).A ∧ match ent with
          | .logK _ _ _ true =>
              (cS r).E (2 * algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩)) =
                algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, hb⟩) ^ 2
          | _ => (cS r).E (algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩)) = algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, hb⟩)

open Risch.Analytic in
/-- **N1-D7⁗ (new, (d); signed off 2026-12-13, ADR 0064 §16.19). N1's class with independent free constants** (as step 4's
`InTransClassI`, at the same `κ`, `r`): defined at real parameter values, transcendental chain there,
and `LedgerIndepN1` there. -/
def InTransClassN1 (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧
    LedgerIndepN1 rep e₀ κ r

/-- **N1-D7 (C-D14‴; amended, (G1), K and (d); signed off 2026-12-12, (d) 2026-12-13). N1's scope**:
`S2bIn` inputs whose pass 1 pushes no witness generator, whose radicals stay out of the tower and the
radicands (`RadFlatRun`), whose radical algebra is a field (`KummerRun`), and whose free constants are
independent at the values where the input is defined (`InTransClassN1`). `HypRad`'s degree clause is
not stated: it follows from `KummerRun` and `LedgerIndepN1`.
Perfect-power radicands with a zero-divisor denominator (`e^{x²}/(√4 + 2)`) are outside. The
perfect-power reduction (PP, ADR 0064 §16.2) is known debt. -/
def S2bInN1 (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ RadFlatRun rep e₀ ∧ KummerRun rep e₀ ∧
    InTransClassN1 rep e₀

/-- **C-D15″ (v3). The zero-log rebuild of the headline** (untrusted; body at S2b-W: the builder
re-run with `σᵢ ↦ 0` for the zero log entries, its certificate re-checked by the run). -/
def zrDyn : ZeroRebuild k := zrNone

/-- **C-D3′ (v3; amended at S2b-P3, the lead 2026-12-07: `dyn` with the representative's root
finder, as `dyn` takes one since S2b-E1b).** The headline's run. Computable (S2b-S, 2026-12-08: the
`noncomputable` marker removed, signed off on condition that the unmarked copy is `rfl`-equal). -/
abbrev runE (B : TowerBuilderFQ k) (rep : FQRep) (kummer : Bool := true) :
    (e₀ : ExprK (FQ k)) → ResultE rep e₀ :=
  integrateE (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn zrDyn ptDyn kummer B rep


/-! ## C-S2: helpers -/

section Help

theorem checkTowerS_of_regularS {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    {n : ℕ} {T : TowerK K n} (h : regularS T = true) : checkTowerS T = .regular := by
  unfold regularS at h
  split at h
  · assumption
  · cases h

/-- The descent tower of a checked certificate is regular. -/
theorem repOfC_descent_regular {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {ι : K₀ → K} {J : ℕ} {σ : List K}
    {e : ExprK K} {c : RepCertC K₀ K} {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o)
    {T₀ : TowerK K₀ o.n} {top₀ : LvlK K₀ o.n} (hd : o.descent = some (T₀, top₀)) :
    checkTowerS T₀ = .regular := by
  unfold repOfC at h
  by_cases h1 : σ.length = J
  swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2 : ledgerOK J c.ledger = true
  swap; · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  by_cases h2' : exactOK c.ledger c.visit = true
  swap; · simp [h1, h2, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  cases hw : walkC σ c.ledger e.subterms c.visit with
  | error m => simp [h1, h2, h2', hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
  | ok s =>
    by_cases h3 : s.val.length = e.subterms.length
    swap; · simp [h1, h2, h2', hw, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    cases hv : s.get (e.subterms.length - 1) with
    | none => simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, StC.getE] at h
    | some v =>
      simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure, StC.getE] at h
      split at h
      · split_ifs at h; cases h; simp at hd
      · rename_i d hdc
        split_ifs at h with hn h4 h5 h6 h7 h8 h9
        cases h
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, -⟩ := hd
        exact checkTowerS_of_regularS (by simpa using h8)

/-- The answer kinds `Decided` accepts. -/
def decidedR {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ}
    {T : TowerK K₀ n} {f : LvlK K₀ n} : RischResultK T f → Prop
  | .integral _ _ | .notElementary => True
  | _ => False

/-- **On a regular tower the run decides** (`dyn` with a lawful representative's finder). -/
theorem rischDyn_decided (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (m : ℕ)
    {n : ℕ} (T : TowerK (FQ m) n) (f : LvlK (FQ m) n) (hT : checkTowerS T = .regular) :
    decidedR (rischK₀E (E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) checkTowerS T f) := by
  have htot := E1b.RunParamsE.dyn_total_FQ (k := m) rep hrep
    (fun orc hc => E1b.RunParamsE.dynOrc_sound _ orc hc)
  have hne := rischK₀E_total _ checkTowerS htot (fun T hc => checkTowerS_regular T hc) T f
  revert hne
  unfold rischK₀E
  beta_reduce
  rw [hT]
  dsimp only
  split
  · split
    · intro _; trivial
    · intro h; exact (h rfl).elim
  · intro _; trivial
  · intro h; exact (h rfl).elim

end Help



section Conv

variable {rep : FQRep} {e₀ : ExprK (FQ k)}

theorem decided_viaP {c : RepCertK} {o : RepOutK (FQ k)} {h : repOfS e₀ c = .ok o}
    {r : RischResultK o.T o.top} (hr : decidedR r) : (ResultE.viaP (rep := rep) c o h r).Decided := by
  cases r <;> simp_all [ResultE.Decided, decidedR]

theorem decided_ranAbs {c : RepCertC (FQ k) (FQ (k + nEL e₀))} {o : RepOutC (FQ k) (FQ (k + nEL e₀))}
    {h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o} {T₀ : TowerK (FQ k) o.n} {top₀ : LvlK (FQ k) o.n}
    {hd : o.descent = some (T₀, top₀)} {r : RischResultK T₀ top₀} (hr : decidedR r) :
    (ResultE.ranAbs c o h T₀ top₀ hd r).Decided := by
  cases r <;> simp_all [ResultE.Decided, decidedR]

theorem decided_ranGen {c : RepCertC (FQ k) (FQ (k + nEL e₀))} {o : RepOutC (FQ k) (FQ (k + nEL e₀))}
    {h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o} {hd : o.descent = none}
    {r : RischResultK o.T o.top} (hr : decidedR r) : (ResultE.ranGen c o h hd r).Decided := by
  cases r <;> simp_all [ResultE.Decided, decidedR]

end Conv

/-! ## C-S2 -/

/-- The empty ledger is certified free (`freeE_complete`, both hypotheses vacuous). -/
theorem freeE_nil (rep : FQRep) (k J : ℕ) : freeE rep ptDyn k J [] = true :=
  freeE_complete rep k J [] (fun b hb => by simp [logBs] at hb)
    ⟨fun m _ => funext fun i => absurd i.2 (by simp [logBs]),
     fun r _ => funext fun i => absurd i.2 (by simp)⟩

open Risch.Analytic in
/-- **The builder route decides** when the certificate is witness-free and its ledger certified free
(the common core of C-S2's two cases). -/
theorem fromBuilder_decided (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hc : buildFQ rep k e₀ = .ok c)
    (hw : c.hasW = false) (hfe : freeE rep ptDyn k (nEL e₀) c.ledger = true) :
    (integrateE.fromBuilder (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn
      zrDyn ptDyn true (towerBuilderFQ k) rep e₀).Decided := by
  unfold integrateE.fromBuilder
  simp only [show (towerBuilderFQ k).build rep e₀ = .ok c from hc]
  split
  · rename_i m hm
    obtain ⟨o, ho⟩ := (towerBuilderFQ k).checked rep e₀ c hc
    rw [ho] at hm; cases hm
  · rename_i o h
    unfold integrateE.runCert
    simp only [hw, Bool.false_eq_true, if_false]
    split
    · rename_i T₀ top₀ hd
      exact decided_ranAbs (rischDyn_decided rep hrep k T₀ _ (repOfC_descent_regular h hd))
    · rename_i hd
      obtain ⟨s, -, -, hreg, v, -, ho⟩ := repOfC_ok_none h hd
      have hledger : o.ledger = c.ledger := by rw [ho]
      have hfe' : freeE rep ptDyn k (nEL e₀) o.ledger = true := by rw [hledger]; exact hfe
      simp only [hfe', if_true, hw, Bool.false_eq_true, if_false]
      have hT : checkTowerS o.T = .regular := by
        subst ho; exact (checkTowerS_regular_iff _).mpr hreg
      exact decided_ranGen (rischDyn_decided rep hrep (k + nEL e₀) o.T _ hT)

section W2

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- (ADR 0063 S4-S8) A checked certificate's ledger is well formed. -/
theorem repOfC_ledgerOK {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) : ledgerOK J c.ledger = true := by
  unfold repOfC at h
  by_cases h1 : σ.length = J
  swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  by_cases h2 : ledgerOK J c.ledger = true
  · exact h2
  · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- (ADR 0063 S4-S8) A checked output without a descent comes from a certificate without one. -/
theorem repOfC_descent_none {ι : K₀ → K} {J : ℕ} {σ : List K} {e : ExprK K} {c : RepCertC K₀ K}
    {o : RepOutC K₀ K} (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none) : c.descent = none := by
  obtain ⟨s, -, -, -, v, -, ho⟩ := repOfC_ok_none h hd
  unfold repOfC at h
  cases hc : c.descent with
  | none => rfl
  | some dd =>
    exfalso
    by_cases h1 : σ.length = J
    swap; · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    by_cases h2 : ledgerOK J c.ledger = true
    swap; · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    by_cases h2' : exactOK c.ledger c.visit = true
    swap; · simp [h1, h2, h2', throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases hw : walkC σ c.ledger e.subterms c.visit with
    | error m => simp [h1, h2, h2', hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | ok s' =>
      by_cases h3 : s'.val.length = e.subterms.length
      swap; · simp [h1, h2, h2', hw, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases hv : s'.get (e.subterms.length - 1) with
      | none => simp [h1, h2, h2', hw, h3, hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, StC.getE] at h
      | some v' =>
        simp [h1, h2, h2', hw, h3, hv, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
          Except.pure, StC.getE] at h
        split_ifs at h <;> first | (cases h; simp at hd) | cases h

/-- (ADR 0063 S4-S8) A well-formed ledger's log arguments are nonzero. -/
theorem logBs_ne_zero {J : ℕ} {Lg : List (LedgerE K)} (h : ledgerOK J Lg = true) :
    ∀ b ∈ logBs Lg, b ≠ 0 := by
  intro b hb
  unfold logBs at hb
  obtain ⟨ent, hent, hb'⟩ := List.mem_filterMap.mp hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hent
  unfold ledgerOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (ent, i) (List.mem_zipIdx_iff_getElem?.mpr hi)
  cases ent with
  | logK j c b' ab =>
    simp only [Option.some.injEq] at hb'
    subst hb'
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this.2
  | expK j a => simp at hb'

end W2

/-- **(ADR 0063 S4-S8) `fromBuilder_decided` with freeness needed only without a descent.** -/
theorem fromBuilder_decided₂ (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (e₀ : ExprK (FQ k)) (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hc : buildFQ rep k e₀ = .ok c)
    (hw : c.hasW = false) (hfe : c.descent = none → freeE rep ptDyn k (nEL e₀) c.ledger = true) :
    (integrateE.fromBuilder (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn
      zrDyn ptDyn true (towerBuilderFQ k) rep e₀).Decided := by
  unfold integrateE.fromBuilder
  simp only [show (towerBuilderFQ k).build rep e₀ = .ok c from hc]
  split
  · rename_i m hm
    obtain ⟨o, ho⟩ := (towerBuilderFQ k).checked rep e₀ c hc
    rw [ho] at hm; cases hm
  · rename_i o h
    unfold integrateE.runCert
    simp only [hw, Bool.false_eq_true, if_false]
    split
    · rename_i T₀ top₀ hd
      exact decided_ranAbs (rischDyn_decided rep hrep k T₀ _ (repOfC_descent_regular h hd))
    · rename_i hd
      have hfe := hfe (repOfC_descent_none h hd)
      obtain ⟨s, -, -, hreg, v, -, ho⟩ := repOfC_ok_none h hd
      have hledger : o.ledger = c.ledger := by rw [ho]
      have hfe' : freeE rep ptDyn k (nEL e₀) o.ledger = true := by rw [hledger]; exact hfe
      simp only [hfe', if_true, hw, Bool.false_eq_true, if_false]
      have hT : checkTowerS o.T = .regular := by
        subst ho; exact (checkTowerS_regular_iff _).mpr hreg
      exact decided_ranGen (rischDyn_decided rep hrep (k + nEL e₀) o.T _ hT)

open Risch.Analytic in
/-- **The totality half of C-S2** (ADR 0063 S3-S3: on `S2bInW rep`; S4-S8: on `S2bInW₂ rep`). -/
theorem runE_total (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) (e₀ : ExprK (FQ k))
    (hS : S2bInW₂ rep e₀) : (runE (towerBuilderFQ k) rep true e₀).Decided := by
  have fromB : (integrateE.fromBuilder (fun m => E1b.RunParamsE.dyn (rootFinderFQ (k := m) rep)) relDyn
      zrDyn ptDyn true (towerBuilderFQ k) rep e₀).Decided := by
    rcases hS with (⟨⟨⟨κ, r, hκ, hdef, hch⟩, hsf⟩, hnl⟩ | ⟨⟨κ, r, hκ, hdef, hch⟩, hnr⟩) |
      ⟨⟨κ, r, hκ, hdef, hch, hi⟩, hw⟩
    rotate_right
    · -- (S4-S8) the class with independent ledger constants and no witness generator in pass 1
      obtain ⟨c, hc⟩ := (towerBuilderFQ k).complete rep e₀ κ r hκ hdef hch (Or.inr (Or.inr ⟨hw, hi⟩))
      have hc' : buildFQ rep k e₀ = .ok c := hc
      obtain ⟨hW, -⟩ := buildFQ_noWit_cert rep k e₀ hw hc'
      refine fromBuilder_decided₂ rep hrep e₀ c hc' hW fun hd => ?_
      obtain ⟨o, ho⟩ := (towerBuilderFQ k).checked rep e₀ c hc
      refine freeE_complete rep k (nEL e₀) c.ledger (fun b hb => ⟨logBs_ne_zero (repOfC_ledgerOK ho) b hb, ?_⟩)
        (ledgerFree_of_indep rep k e₀ κ r hκ hdef hw hi hc' hd)
      simp [FQOps.rep?, hrep]
    · obtain ⟨c, hc⟩ := (towerBuilderFQ k).complete rep e₀ κ r hκ hdef hch (Or.inl hsf)
      have hc' : buildFQ rep k e₀ = .ok c := hc
      have hw := buildFQ_noW rep k e₀ κ r hdef hch hsf hnl hc'
      obtain ⟨hfree, hnz⟩ := buildFQ_ledgerFree rep hrep k e₀ κ r hdef hch hsf hnl hc'
      refine fromBuilder_decided rep hrep e₀ c hc' hw ?_
      refine freeE_complete rep k (nEL e₀) c.ledger (fun b hb => ⟨hnz b hb, ?_⟩) hfree
      simp [FQOps.rep?, hrep]
    · obtain ⟨c, hc⟩ := (towerBuilderFQ k).complete rep e₀ κ r hκ hdef hch (Or.inr (Or.inl hnr))
      have hc' : buildFQ rep k e₀ = .ok c := hc
      obtain ⟨hw, hL⟩ := buildFQ_noLedger_cert rep k e₀ hnr hc'
      exact fromBuilder_decided rep hrep e₀ c hc' hw (by rw [hL]; exact freeE_nil rep k (nEL e₀))
  show (integrateE _ relDyn zrDyn ptDyn true (towerBuilderFQ k) rep e₀).Decided
  unfold integrateE
  split
  · split
    · rename_i c _ o h
      obtain ⟨s, -, -, hreg, w, -, rfl⟩ := repOfS_ok h
      exact decided_viaP (rischDyn_decided rep hrep k s.T _ ((checkTowerS_regular_iff _).mpr hreg))
    · exact fromB
  · exact fromB


section Ref

variable (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp)
  (kummer : Bool) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))

theorem relRoute_ne_builder (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (hd : o.descent = none) (w : RefuseC) :
    integrateE.relRoute (P := P) (rel := rel) (pp := pp) (kummer := kummer) (rep := rep) (e₀ := e₀)
      c o h hd ≠ .refused (.builder w) := by
  unfold integrateE.relRoute
  dsimp only
  repeat' split
  all_goals simp

theorem runCert_ne_builder (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) (on : o.descent = none → ResultE rep e₀) (w : RefuseC)
    (hon : ∀ hd, on hd ≠ .refused (.builder w)) :
    integrateE.runCert (P := P) (pp := pp) (rep := rep) (e₀ := e₀) c o h on ≠ .refused (.builder w) := by
  unfold integrateE.runCert
  dsimp only
  repeat' split
  all_goals first | (simp; done) | exact hon _

/-- **A builder refusal of the run is the builder's.** -/
theorem integrateE_builder (w : RefuseC) (h : integrateE P rel zr pp kummer B rep e₀ = .refused (.builder w)) :
    B.build rep e₀ = .error w := by
  have fromB : integrateE.fromBuilder P rel zr pp kummer B rep e₀ = .refused (.builder w) →
      B.build rep e₀ = .error w := by
    intro h
    unfold integrateE.fromBuilder at h
    dsimp only at h
    split at h
    · cases h; assumption
    · split at h
      · cases h
      · rename_i c hc o ho
        exact (runCert_ne_builder P pp rep e₀ c o ho _ w (fun hd => by
          split
          · split
            · split_ifs
              · exact runCert_ne_builder P pp rep e₀ _ _ _ _ w
                  (fun hd' => relRoute_ne_builder P rel pp kummer rep e₀ _ _ _ hd' w)
              · exact relRoute_ne_builder P rel pp kummer rep e₀ _ _ _ hd w
            · exact relRoute_ne_builder P rel pp kummer rep e₀ _ _ _ hd w
          · exact relRoute_ne_builder P rel pp kummer rep e₀ _ _ _ hd w) h).elim
  unfold integrateE at h
  split at h
  · split at h
    · cases h
    · exact fromB h
  · exact fromB h

end Ref

/-- **C-S2 (goal; v3; v3.3: R-3; ADR 0063 S3-S3: on `S2bInW rep`; S4-S8: on `S2bInW₂ rep`). The headline: S2b is `CompleteOn` the re-derived scope** `S2bInR`,
widened by ADR 0063 step 3 to `S2bInW rep` (`S2bInR`, or the transcendental class with a `NoLedgerRun` run), and by
step 4 to `S2bInW₂ rep` (or the class with independent ledger constants and no witness generator in pass 1),
over **ADR 0055's builder** `towerBuilderFQ k` (TB-S9), for every **lawful** representative (v3.3,
re-review R-3: a representative that does not check certifies no log entry, so every in-scope
input with a log is refused; a lawful one exists, `Quot.out`). v2 quantified over every
builder meeting the interface; v3's proof obligation is a property of the instance, not of the
interface (a builder that never re-bases gives non-free ledgers in scope), so the headline names
it. Its proof obligation (v3.3): on `S2bInR` every certificate the instance gives has a descent or
a certified-free ledger (`freeE`, v3.1), and no witness generator. **(v3.4) Offered for sign-off
over the builder with ADR 0055 amendments F (merged: `expVecs`' fuel from the size) and S′ (form
(a), on `adr55-amendSp`: amendment S's fuel-64 search, then `Nat.find` over the per-entry C-S9c), with
C-S9c (`exists_decPt`, stated in ADR 0055's `Risch/TB/PointExists.lean`; S2b-P's proof) its named
dependency.** Against S′ the fuel-64 gap's inputs `gE` and `gF` are answered without a proposer. Soundness
is C-S7, for every builder. The `notFree` half (`ranRel` complete on `S2bIn`) is its own ADR, built last (the
lead's split). -/
theorem integrateE_completeOn (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x) :
    ExpCompleteOn (S2bInW₂ rep) (runE (towerBuilderFQ k) rep) := by
  refine ⟨integrateE_sound _ (fun m => E1b.RunParamsE.dyn_sound _) _ _ _ _ _ _,
    fun e₀ _ hS => runE_total rep hrep e₀ hS, fun e₀ why h => ?_⟩
  cases why with
  | builder w =>
    exact (towerBuilderFQ k).refused_meaning rep e₀ w (integrateE_builder _ _ _ _ _ _ _ _ w h)
  | _ =>
    rintro ⟨-, hS⟩
    have := runE_total rep hrep e₀ hS
    rw [h] at this
    exact this

end Risch.S2b
