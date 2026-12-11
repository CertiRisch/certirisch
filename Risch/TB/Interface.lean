import Risch.TB.PointExists
import Risch.NatFindImpl
import Risch.FF.Rebase

/-!
# ADR 0055: the run, what an answer means, the class, the configuration over `FQ k` and the interface `TowerBuilderFQ` (TB-D6–TB-D8)

Moved verbatim from the signed-off draft `notes/decisions/0055-draft/signed/Draft.lean` (lines 1187–1591).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D6: the run -/

section Run

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D6 (v2).** The certificate has a witness generator. -/
def RepCertC.hasW (c : RepCertC K₀ K) : Bool :=
  c.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false

/-- **TB-D6.** The run's data: the inclusion, the builder's configuration. -/
structure RunC (K₀ K : Type) [Field K₀] [Field K] where
  cf : BCfg K₀ K

/-- **TB-D6.** The answer. -/
inductive ResultC (e₀ : ExprK K₀) (R : RunC K₀ K) where
  /-- ADR 0044's run answered (conservativity: tried first, unchanged). -/
  | viaP (r : ParamResult e₀)
  /-- The symbols cancelled: S2's run on the tower and top value over `K₀` (a log tower). -/
  | ranAbs (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- Not absorbed: S2's run over `K'`, the remaining symbols generic parameters (decision 1 (b)). -/
  | ranGen (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- **(v3, H3)** A checked certificate with a witness generator: claims nothing (the later ADR
  realizes witnesses in an extension `L' ⊇ L` and transfers both answers down). -/
  | withW (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  /-- **(v3, decision 6)** No descent and a ledger not certified free (`ledgerFreeB`): `ranGen`'s
  hypothesis would be known false or unknown, so this claims nothing. -/
  | notFree (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  /-- A checked representation with an exp step: S2b's (ADR 0051). Claims nothing yet. -/
  | toS2b (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  | refused (why : RefuseC)
  /-- The builder's certificate failed the checker (claims nothing). -/
  | unchecked (m : String)

/-- **TB-D6 (v3). The run.** ADR 0044's run first (`buildS`); on its refusal, the tower builder; a
witness certificate claims nothing (H3); without a descent, `ranGen` only with a certified-free
ledger (decision 6). -/
def integrateC (R : RunC K₀ K) (e₀ : ExprK K₀) : ResultC e₀ R :=
  match integrateP buildS e₀ with
  | .ran c o h hL r => .viaP (.ran c o h hL r)
  | .refused _ =>
    let e := e₀.mapC R.cf.ι
    match buildC R.cf e₀ with
    | .error w => .refused w
    | .ok c =>
      match h : repOfC R.cf.ι R.cf.J R.cf.σ e c with
      | .error m => .unchecked m
      | .ok o =>
        if c.hasW then .withW c o h else
        match hd : o.descent with
        | some (T₀, top₀) =>
          if logTowerB T₀ then .ranAbs c o h T₀ top₀ hd (rischK₀ PD checkTowerS T₀ top₀)
          else .toS2b c o h
        | none =>
          if !ledgerFreeB R.cf o.ledger then .notFree c o h
          else if logTowerB o.T then .ranGen c o h hd (rischK₀ PD checkTowerS o.T o.top)
          else .toS2b c o h

end Run


/-! ## TB-D7: what an answer means -/

section Meaning

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **TB-D7.** A reading of `K'` agrees with the ledger: each entry's `E(a) = b` holds. -/
def LedgerConsistent (σ : List K) (Lg : List (LedgerE K)) (κ' : K →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, algebraMap C L (κ' (ent.a σ)) ∈ S.A ∧ match ent with
    | .logK _ _ _ true => S.E (2 * algebraMap C L (κ' (ent.a σ))) = algebraMap C L (κ' (ent.b σ)) ^ 2
    | _ => S.E (algebraMap C L (κ' (ent.a σ))) = algebraMap C L (κ' (ent.b σ))

/-- **TB-D7.** The ledger's data lie in `K₀` and, read by `κ`, each `log` entry's `b` lies in
`S.P` (its log is defined). -/
def LedgerDefined (ι : K₀ → K) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, match ent with
    | .logK _ c b ab => ∃ c₀ b₀, ι c₀ = c ∧ ι b₀ = b ∧ κ c₀ ≠ 0 ∧
        (if ab then algebraMap C L (κ b₀) ^ 2 ∈ S.P else algebraMap C L (κ b₀) ∈ S.P)
    | .expK _ a => ∃ a₀, ι a₀ = a

/-- **TB-D7.** `s` are the symbols' values the ledger determines: `sᵢ = Lg b / c` for a `log`
entry, `sᵢ = E a` for an `exp` entry; a symbol with no entry is `0`. -/
def LedgerValues (ι : K₀ → K) (J : ℕ) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L)
    (s : List C) : Prop :=
  s.length = J ∧ ∀ i < J, match Lg[i]? with
    | some (.logK _ c b ab) => ∀ c₀ b₀, ι c₀ = c → ι b₀ = b →
        if ab then 2 * algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) =
            S.Lg (algebraMap C L (κ b₀) ^ 2)
        else algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) = S.Lg (algebraMap C L (κ b₀))
    | some (.expK _ a) => ∀ a₀, ι a₀ = a → algebraMap C L (s.getD i 0) = S.E (algebraMap C L (κ a₀))
    | none => s.getD i 0 = 0

/-- **TB-D7 (v3, H1).** What a certificate needs of the structure's domain `A`, instead of v2's
`QDiv` (which no structure with the true exponential on constants satisfies: review H1). A
specialization `ψ` of the polynomials in the symbols over `K₀` (`κ` on `K₀`, `s` the symbols'
values) under which the certificate's shifts and the ledger's exponents lie in `A`, and `A` closed
under division by every scale `d` of the certificate's rescaled exp generators. ADR 0040's `cS r`
meets the last for every `d` (`Ac_div`, proved below) and the first at real parameter values
(TB-S7). -/
def CertInA (ι : K₀ → K) (σ : List K) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (κ : K₀ →+* C)
    (s : List C) (S : ExpLog L) : Prop :=
  ∃ ψ : Subring.closure (Set.range ι ∪ {y | y ∈ σ}) →+* C,
    (∀ c₀ (h : ι c₀ ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ})), ψ ⟨ι c₀, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∀ h : σ.getD i 0 ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}),
      ψ ⟨σ.getD i 0, h⟩ = s.getD i 0) ∧
    (∀ y ∈ o.sh ++ o.ledger.map (·.a σ),
      ∃ h : y ∈ Subring.closure (Set.range ι ∪ {y | y ∈ σ}), algebraMap C L (ψ ⟨y, h⟩) ∈ S.A) ∧
    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)

/-- **TB-D7′ (ADR 0063 E3, option (i), signed off 2026-12-11). What a certificate needs of `A`, read
through `κ'`** on the whole field `K'` (as `ranGen` reads it): `CertInA`'s clauses with its subring
specialization `ψ` replaced by `κ'`. The certificate's shifts and the ledger's exponents, read by `κ'`,
lie in `A`, and `A` is closed under division by every scale `d` of the certificate's rescaled exp
generators. (`CertInA` asks the shifts and exponents to lie in `ι(K₀)[σ]`; pass 1 can make an exp
entry with exponent `1/σ₀`, `x·exp(1/log 2)`, which `κ'` reads and `ψ` does not.) -/
def CertInAκ (σ : List K) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (κ' : K →+* C) (S : ExpLog L) :
    Prop :=
  (∀ y ∈ o.sh ++ o.ledger.map (·.a σ), algebraMap C L (κ' y) ∈ S.A) ∧
    (∀ pa ∈ c.visit, ∀ d cv q m, pa.2 = AnnC.genE d cv q m → ∀ a ∈ S.A, a / (d : L) ∈ S.A)

/-- The log entries' arguments `bᵢ` and the exp entries' exponents `aⱼ`. -/
def logBs (Lg : List (LedgerE K)) : List K :=
  Lg.filterMap fun e => match e with | .logK _ _ b _ => some b | _ => none

def expAs (Lg : List (LedgerE K)) : List K :=
  Lg.filterMap fun e => match e with | .expK _ a => some a | _ => none

/-- **TB-D7 (v2). A free ledger** (decision: symbols avoid every known relation): the log entries'
arguments are multiplicatively independent modulo `±1`, and the exponents (`c·σᵢ` for log
entries, `a` for exp entries) are `ℚ`-linearly independent in `K'`. -/
def LedgerFree (σ : List K) (Lg : List (LedgerE K)) : Prop :=
  (∀ m : Fin (logBs Lg).length → ℤ, (∏ i, (logBs Lg).get i ^ m i) ^ 2 = 1 → m = 0) ∧
  (∀ r : Fin (Lg.map (·.a σ)).length → ℚ, ∑ i, (r i : K) * (Lg.map (·.a σ)).get i = 0 → r = 0)

/-- **TB-D7.** The answer's claim. `κ` reads `K₀`; `κ'` reads `K'` (used by `ranGen` only). -/
def ResultC.Holds {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) (X : L) :
    ResultC e₀ R → Prop
  | .viaP r => r.Holds κ S X
  | .ranAbs _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranGen _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .withW .. | .notFree .. | .toS2b .. | .refused _ | .unchecked _ => True

/-- **TB-D7 (v3). The hypotheses an answer needs, per kind** (the statement says where): `ranAbs`
needs the ledger's data defined, the symbols' values, and `CertInA` (no `QDiv`, no `SpecDefined`: the
specialization is TB-S2a, proved from `Defined`); `ranGen` needs a reading `κ'` of `K'` extending `κ`
and consistent with the ledger (the symbols as generic parameters; the run gives `ranGen` only with
a certified-free ledger), and `CertInA` at `κ'`. -/
def ResultC.Hyp {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) :
    ResultC e₀ R → Prop
  | .ranAbs c o _ _ _ _ _ => LedgerDefined R.cf.ι o.ledger κ S ∧
      ∃ s, LedgerValues R.cf.ι R.cf.J o.ledger κ S s ∧ CertInA R.cf.ι R.cf.σ c o κ s S
  | .ranGen c o _ _ _ => ∃ κ' : K →+* C, (∀ c₀, κ' (R.cf.ι c₀) = κ c₀) ∧
      LedgerConsistent R.cf.σ o.ledger κ' S ∧ CertInA R.cf.ι R.cf.σ c o κ (R.cf.σ.map κ') S
  | _ => True

end Meaning

/-! ## TB-D8: the class (stated without the builder) and the interface -/

section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D8 (v3, H1).** ADR 0040's model is the one the classes are stated in: `cS r` at a real
point, with real parameter values (`ValidC` was modelled on ADR 0053's `TanValid`, which has no
`QDiv`; review H1). -/
def RealK (κ : K₀ →+* ℂ) : Prop := ∀ c, (κ c).im = 0

open Risch.Analytic in
/-- **TB-D8 (v3).** Valid: defined in ADR 0040's `cS r` at a real point, for real parameter values. -/
def ValidC (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))

/-- **TB-D8.** The exp/log subterms form a transcendental chain **in post-order** (v3, review L4:
the class depends on the order of the subterms, as the builder does: `eˣ + e^{x/2}` is outside it,
`e^{x/2} + eˣ` inside): each exp or log subterm's value is in the field generated over the constants
by `X` and the earlier subterms' values, or transcendental over it (never algebraic of degree
`≥ 2`). -/
def ChainTrans {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (σ' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) : Prop :=
  ∀ p < e₀.subterms.length, (match e₀.subterms.getD p .x with
      | .exp _ | .log _ => True
      | _ => False) →
    let F := IntermediateField.adjoin C
      (insert X {y | ∃ q < p, y = (e₀.subterms.getD q .x).eval σ' S X})
    let v := (e₀.subterms.getD p .x).eval σ' S X
    IsAlgebraic F v → v ∈ F

open Risch.Analytic in
/-- **TB-D8 (v3). The transcendental class (post-order):** defined in `cS r` at real parameter
values, its exp/log subterms form a transcendental chain there. -/
def InTransClass (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀

-- TB-D8's `RefuseC.Meaning` (v7, ADR 0063 S4-D6) is below, after `NoWitRun` and `LedgerIndep`.

end Class

/-! ## The configuration over `FQ k` (v2: `J` symbols, `J` the input's exp/log count) -/

/-- **TB-D8 (v2).** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + J)`. -/
def symsFQ (k J : ℕ) : List (FQ (k + J)) :=
  (List.range J).map fun i => if h : k + 1 + i < k + J + 1 then FQ.fvar (k + J) ⟨k + 1 + i, h⟩ else 0

namespace FQOps

open Risch.FF

/-- **(amendment S″, the lead 2026-12-08: option (b)) The point that decides `κ` against `bs`.**
Untrusted in its choice: the first of `nzFuel` points with every coordinate nonzero (`nzPt`) at
which `decEntry` holds, else the first enumerated one (`Nat.find` over C-S9c). Every use relies
only on `decPt_spec`, so soundness does not depend on which point is chosen; liveness in practice
rests on the first stage (`ptEnum` reaches a point with `d` nonzero coordinates only past an index
growing like `2^(2^d)`; ADR 0051, known debt 27 step 0). -/
def decPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) : ℕ → ℚ :=
  match (List.range nzFuel).find? (fun j => decEntry rep (nzPt k j) bs κ) with
  | some j => nzPt k j
  | none => ptEnum (Nat.find (exists_decPt rep bs κ h))

/-- **(amendment S″)** `decPt` decides the entry. -/
theorem decPt_spec (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k)
    (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) :
    decEntry rep (decPt rep bs κ h) bs κ = true := by
  unfold decPt
  split
  · rename_i j hj
    exact List.find?_some (p := fun j => decEntry rep (nzPt k j) bs κ) hj
  · exact Nat.find_spec (exists_decPt rep bs κ h)

/-- **(amendment S)** A searched point (untrusted: every use re-checks it): the first of
`ptEnum 0, …, ptEnum (searchFuel − 1)` at which `κ` is certified independent of `bs` or given a
relation that passes `relAt`'s exact check. Two fixed points can miss a relation or an independence
(ADR 0051 v3.3, v3.8 item 5: at `c₀ = 3, 7` the values `2, c₀ + 1, 2c₀ + 2` have extra relations).
**(amendment S′, form (a))** If none of those 64 does, the first enumerated point that decides `κ`
against `bs` per entry (`decEntry`, by `Nat.find` over C-S9c, `exists_decPt`). The first stage is
kept: the per-entry point can be one where the whole-list `indepAt` fails, so S′ alone would lose
amendment S's certifications (ADR 0051 v3.3 re-review V-1: `log 2·log(c₀+1)·log 5·x`). -/
def searchPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k) : Option (ℕ → ℚ) :=
  ((List.range searchFuel).findSome? fun n =>
    if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)
    else none).orElse fun _ =>
  -- (amendment S′, form (a); the lead 2026-12-01) then a point that decides `κ` against `bs` per
  -- entry, when C-S9c's hypotheses hold: (amendment S″, 2026-12-08) `decPt`, a nonzero-coordinate
  -- point first, else the first enumerated one (`Nat.find` over C-S9c)
  if h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome then
    some (decPt rep bs κ h)
  else none

/-- **(amendment S)** The points tried: the two fixed points, then the searched one. -/
def pointsFor (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k) : List (ℕ → ℚ) :=
  points ++ (searchPt rep bs κ).toList

/-- The variable of a symbol (its representative `c_v`). -/
def varOf (rep : FQRep) {k : ℕ} (x : FQ k) : Option ℕ :=
  match (rep x).n.val with
  | .p v [(1, .c 1)] => some v
  | _ => none

mutual
/-- The order of a sparse polynomial in variable `v` (coefficients have smaller variables). -/
def ordV (v : ℕ) : SP → ℕ
  | .c _ => 0
  | .p w ts => if w = v then ordD ts else if w < v then 0 else ordTs v ts
def ordD : List (ℕ × SP) → ℕ
  | [] => 0
  | [(d, _)] => d
  | (d, _) :: ts => min d (ordD ts)
def ordTs (v : ℕ) : List (ℕ × SP) → ℕ
  | [] => 0
  | [(_, a)] => ordV v a
  | (_, a) :: ts => min (ordV v a) (ordTs v ts)
end

/-- **(v3)** The FQ constant operations from a representative (untrusted proposers whose outputs
the builder checks; `logIndep` is a sound check for every representative, TB-S10a). -/
def opsFQ (rep : FQRep) (k J : ℕ) : ConstOps (FQ k) (FQ (k + J)) where
  back x := do
    let r ← rep? rep x
    if h : SP.wfB r.n.val = true ∧ SP.bdB (k + 1) r.n.val = true ∧ SP.wfB r.d.val = true ∧
        SP.bdB (k + 1) r.d.val = true then
      let y : FQ k := FQ.mk ⟨⟨r.n.val, SP.wfB_sound h.1, SP.bdB_sound h.2.1⟩,
        ⟨r.d.val, SP.wfB_sound h.2.2.1, SP.bdB_sound h.2.2.2⟩, r.hd⟩
      if FQL.liftFn J y = x then some y else none
    else none
  splitSym syms κ := do
    let r ← rep? rep κ
    let vs ← syms.mapM (varOf rep)
    let n : List ℤ := vs.map fun v => (ordV v r.n.val : ℤ) - (ordV v r.d.val : ℤ)
    pure (κ / ((syms.zip n).foldr (fun sn acc => zpowB sn.1 sn.2 * acc) 1), n)
  -- (amendment F, R-7) lazily: the fixed points first, the search only if they fail; the same
  -- answers as reading `pointsFor` (`logRel_eq_pointsFor`, `logIndep_eq_pointsFor`)
  logRel bs κ := (points.findSome? fun pt => relAt rep pt bs κ).orElse fun _ =>
    (searchPt rep bs κ).bind fun pt => relAt rep pt bs κ
  logIndep bs κ := points.any (fun pt => indepAt rep pt bs κ) ||
    (searchPt rep bs κ).any fun pt => indepAt rep pt bs κ
  -- (known debt 27 step 1) the `j`-th symbol is the parameter `c_{k+1+j}`: `c_{k+1+j} ↦ c_{k+1+j}ᵈ`
  rebase j d x := if h : k + 1 + j < k + J + 1 then FQ.rebase ⟨k + 1 + j, h⟩ d x else x


/-- **(amendment F, R-7)** The lazy `logRel` gives `pointsFor`'s answer. -/
theorem logRel_eq_pointsFor (rep : FQRep) (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J)) :
    (opsFQ rep k J).logRel bs κ = (pointsFor rep bs κ).findSome? fun pt => relAt rep pt bs κ := by
  simp only [opsFQ, pointsFor, List.findSome?_append]
  cases points.findSome? (fun pt => relAt rep pt bs κ) <;> cases searchPt rep bs κ <;>
    simp [Option.orElse, Option.or]

/-- **(amendment F, R-7)** The lazy `logIndep` gives `pointsFor`'s answer. -/
theorem logIndep_eq_pointsFor (rep : FQRep) (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J)) :
    (opsFQ rep k J).logIndep bs κ = (pointsFor rep bs κ).any fun pt => indepAt rep pt bs κ := by
  simp only [opsFQ, pointsFor, List.any_append]
  cases searchPt rep bs κ <;> simp

end FQOps

/-- **TB-D8 (v3).** The run over `FQ k` with `J` symbols and a representative. -/
def cfFQ (rep : FQRep) (k J : ℕ) : BCfg (FQ k) (FQ (k + J)) :=
  ⟨FQL.liftFn J, J, symsFQ k J, FQOps.opsFQ rep k J⟩

/-- **TB-D8 (v3).** The builder over `FQ k`, with as many symbols as the input has exp/log
subterms (decision 1), for a representative `rep` (untrusted, H4). -/
def buildFQ (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) :
    Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀))) :=
  buildC (cfFQ rep k (nEL e₀)) e₀

section NoLedger

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **ADR 0063 S2-D2c (v3: the hypothesis, the lead 2026-12-10, options (A) and (A′)).** Every pass
of pass 1, from every restart choice `Reached` from `{}`, ends with an empty ledger and no witness
generator among its annotations. -/
def NoLedgerRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).L = [] ∧
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all
      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true

/-- **ADR 0063 S2-D2a.** A state's tower is symbol-free: every `wⱼ` is the image of a `K₀` element. -/
def SymFreeSt (cf : BCfg K₀ K) (b : BSt K₀ K) : Prop :=
  ∀ j : Fin b.s.n, ∃ w₀ : LvlK K₀ b.s.n, LvlK.mapF cf.ι b.s.n w₀ = b.s.T.w j

/-- **ADR 0063 S2-D2b.** Every pass of pass 1 from every reached choice ends in a symbol-free state. -/
def NoSymRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn → SymFreeSt cf (BR.st (bpass cf rn sub sub0 [] [] (some [])))

/-- **ADR 0063 S4-D2 (signed off 2026-12-11). No witness generator in pass 1**: every pass of
pass 1, from every restart choice `Reached` from `{}`, ends with no witness generator among its
annotations. `NoLedgerRun` without its empty-ledger half. -/
def NoWitRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∀ rn, Reached cf sub sub0 rn →
    (BR.st (bpass cf rn sub sub0 [] [] (some []))).anns.all
      (fun pa => match pa.2 with | .genW .. => false | _ => true) = true

/-- **ADR 0063 (signed off 2026-12-11, with S4-D1h).** The symbols pass 1's ledgers use: the indices
of the entries of every reached pass. -/
def usedSyms (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Set ℕ :=
  {i | ∃ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn ∧
    ∃ ent ∈ (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L,
      ent.idx = i}

/-- **ADR 0063 S4-D1 (signed off 2026-12-11; internal). The run's ledger read at the actual
constants by one ring hom**: `κ` extends to `κ' : K →+* ℂ` (injective, since `K` is a field) under
which every reached pass-1 ledger is consistent in `cS r` (TB-D7's `LedgerConsistent`: each entry's
`E(a) = b`). -/
def IndepRun (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) : Prop :=
  ∃ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) ∧
    ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →
      LedgerConsistent cf.σ
        (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ'
        (Risch.Analytic.cS r)

/-- **ADR 0063 S4-D1h (signed off 2026-12-11; the headlines' form, the lead's decision 2). The
ledger's constants are algebraically independent over `κ(K₀)`**: there are values `s` of the used
symbols, `AlgebraicIndependent` over the subfield `κ.fieldRange` of `ℂ`, such that every reading
`κ'` of `K` that extends `κ` and sends each used symbol to its value reads every reached pass-1
ledger consistently in `cS r`. (So `s` are the actual constants: `log 2`, `e`, `e^{κ c₀}`, ….) -/
def LedgerIndep (cf : BCfg K₀ K) (e₀ : ExprK K₀) (κ : K₀ →+* ℂ) (r : ℝ) : Prop :=
  ∃ s : ℕ → ℂ, AlgebraicIndependent κ.fieldRange (fun i : usedSyms cf e₀ => s i) ∧
    ∀ κ' : K →+* ℂ, (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ usedSyms cf e₀, κ' (cf.σ.getD i 0) = s i) →
      ∀ rn, Reached cf (e₀.mapC cf.ι).subterms e₀.subterms rn →
        LedgerConsistent cf.σ
          (BR.st (bpass cf rn (e₀.mapC cf.ι).subterms e₀.subterms [] [] (some []))).L κ'
          (Risch.Analytic.cS r)

end NoLedger

section Meaning4

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

open Risch.Analytic in
/-- **TB-D8 (v7; ADR 0063 S4-D6, signed off 2026-12-11: takes the run's configuration). What a
refusal claims.** `undefined`: `e₀` is defined in no `cS r` at real parameter values. `rootOverLog`:
wherever `e₀` is defined there **and the run is in step 4's class there** (`sfIn`, or an empty-ledger
witness-free pass 1, or a witness-free pass 1 whose ledger constants are independent), its post-order
chain is not transcendental (v6 claimed it unconditionally; `buildCT` refuses it only on `sfIn` inputs
or runs whose pass 1 pushes no witness generator, `noWitB`, S4-D7). `outOfScope`: nothing (the fuel).
`internal`: `False`. -/
def RefuseC.Meaning (cf : BCfg K₀ K) (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => ∀ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
      (sfIn e₀ = true ∨ NoLedgerRun cf e₀ ∨ (NoWitRun cf e₀ ∧ LedgerIndep cf e₀ κ r)) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

end Meaning4

open Risch.Analytic in
/-- **ADR 0063 S4-D4 (signed off 2026-12-11). The transcendental class with independent ledger
constants**, for a representative `rep`: defined at real parameter values `κ`, transcendental chain
there, and the run's ledger constants independent over `κ(FQ k)` there (the same `κ`, `r`). -/
def InTransClassI {k : ℕ} (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧
    LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r

open Risch.Analytic in
/-- **TB-D8 (v4). The interface over `FQ k`** (ADR 0052 decision 5): for every representative, the
certificates pass the checker; on `sfIn` inputs in the class the builder returns a certificate
(v4, re-review H-A: no run-decided escape; the builder that refuses everything is not an instance,
`0055-draft/v4/negctl/TrivialTB.lean`); refusals mean what they say; a certified-free ledger is free.
This completeness is the **builder's** (a tower is built). Answer-level completeness is S2b's: on
`sfIn` inputs the run may still claim nothing (`withW` for witness certificates, as CE2; `notFree`;
`toS2b` for exp towers; re-review M-2). -/
structure TowerBuilderFQ (k : ℕ) where
  build : FQRep → (e₀ : ExprK (FQ k)) → Except RefuseC (RepCertC (FQ k) (FQ (k + nEL e₀)))
  checked : ∀ rep e₀ c, build rep e₀ = .ok c →
    ∃ o, repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o
  complete : ∀ rep e₀ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ →
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ →
    (sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀ ∨
      (NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r)) →
    ∃ c, build rep e₀ = .ok c
  refused_meaning : ∀ rep e₀ why, build rep e₀ = .error why → why.Meaning (cfFQ rep k (nEL e₀)) e₀
  ledger_free : ∀ rep e₀ c, build rep e₀ = .ok c →
    ledgerFreeB (cfFQ rep k (nEL e₀)) c.ledger = true → LedgerFree (symsFQ k (nEL e₀)) c.ledger

end Risch.TB
