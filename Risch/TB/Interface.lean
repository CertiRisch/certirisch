import Risch.TB.Builder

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

open CompPoly CPolynomial in
/-- Every coefficient in `K` of a level element (numerators and denominators, through the levels). -/
def coeffsF : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n)

/-- **(v2, measurement)** A computable reading of SF on a trace: every coefficient of every `wⱼ` has
a checked preimage under `ι` (`back`). The reach measurement compares it with `sfIn`. -/
def sfB (cf : BCfg K₀ K) (b : BSt K₀ K) : Bool :=
  (List.finRange b.s.n).all fun j => (coeffsF b.s.n (b.s.T.w j)).all fun c => (cf.ops.back c).isSome

open Risch.Analytic in
/-- **TB-D8 (v5). What a refusal claims.** `undefined`: `e₀` is defined in no `cS r` at real
parameter values. `rootOverLog`: `e₀` is `sfIn` and, wherever it is defined there, its post-order
chain is not transcendental (v5: the `sfIn` part is claimed, not assumed). `outOfScope`: nothing (the fuel). `internal`: `False`. -/
def RefuseC.Meaning (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => sfIn e₀ = true ∧ ∀ (κ : K₀ →+* ℂ) (r : ℝ), RealK κ →
      e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) →
      ¬ ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀
  | .outOfScope _ => True
  | .internal _ => False

end Class

/-! ## The configuration over `FQ k` (v2: `J` symbols, `J` the input's exp/log count) -/

/-- **TB-D8 (v2).** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + J)`. -/
def symsFQ (k J : ℕ) : List (FQ (k + J)) :=
  (List.range J).map fun i => if h : k + 1 + i < k + J + 1 then FQ.fvar (k + J) ⟨k + 1 + i, h⟩ else 0

/-- **TB-D8 (v3, H4). A representative of `FQ`'s elements: an untrusted argument** of the run (every
use is checked, `FQ.mk r = x`), so `Risch/` needs no `@[implemented_by]` (ADR 0052 R2(a)). The
compiled one (`Quot.unquot`) lives with the runner and the tests, outside `Risch/`; every statement
holds for every representative. -/
abbrev FQRep := ∀ {n : ℕ}, FQ n → FQpair n

namespace FQOps

open Risch.FF

/-- A checked representative. -/
def rep? (rep : FQRep) {k : ℕ} (x : FQ k) : Option (FQpair k) :=
  let r := rep x
  if FQ.mk r = x then some r else none

mutual
/-- Evaluation of a sparse polynomial at a rational point. -/
def evalSP (pt : ℕ → ℚ) : SP → ℚ
  | .c z => z
  | .p v ts => evalTs pt v ts
def evalTs (pt : ℕ → ℚ) (v : ℕ) : List (ℕ × SP) → ℚ
  | [] => 0
  | (d, a) :: ts => evalSP pt a * pt v ^ d + evalTs pt v ts
end

/-- The value of a checked representative at a point (`none` if its denominator vanishes). -/
def evalAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (x : FQ k) : Option ℚ := do
  let r ← rep? rep x
  let d := evalSP pt r.d.val
  if d = 0 then none else some (evalSP pt r.n.val / d)

/-- The points tried (two). -/
def points : List (ℕ → ℚ) := [fun i => (3 + 2 * i : ℚ), fun i => (7 + 5 * i : ℚ)]

/-- One refinement step of a list of naturals toward a coprime base: the first pair with a common
factor `g > 1` is replaced by `g`, `a/g`, `b/g` (ones dropped). -/
def refineStep (xs : List ℕ) : Option (List ℕ) :=
  let xs := xs.filter (· > 1)
  (List.range xs.length).findSome? fun i => (List.range xs.length).findSome? fun j =>
    if i < j then
      let a := xs.getD i 1; let b := xs.getD j 1; let g := Nat.gcd a b
      if g > 1 then
        some (((xs.eraseIdx j).eraseIdx i ++ [g, a / g, b / g]).filter (· > 1))
      else none
    else none

/-- A coprime base of the naturals `> 1` in `xs` (gcd refinement, fuel; untrusted: every use checks
the reconstruction). -/
def cbase : ℕ → List ℕ → List ℕ
  | 0, xs => xs.filter (· > 1)
  | fuel + 1, xs => match refineStep xs with
    | some ys => cbase fuel ys
    | none => (xs.filter (· > 1)).eraseDups

/-- The multiplicity of `f > 1` in `n ≥ 1`. -/
def multB : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, f, n => if f > 1 ∧ n > 0 ∧ n % f = 0 then multB fuel f (n / f) + 1 else 0

/-- Exponent vectors of nonzero rationals over a coprime base of their numerators and denominators
(signs dropped), as elements of `ℚ(x)` (`Σ eᵢ xⁱ`) so that `spanQS` decides their `ℚ`-span exactly;
`none` unless every rational is reconstructed exactly from its vector. -/
def expVecs (qs : List ℚ) : Option (List (LvlK ℚ 0)) :=
  let ns := qs.flatMap fun q => [q.num.natAbs, q.den]
  -- (amendment F, ADR 0051 v3.2 re-review R-1) the fuel from the size: each refinement step divides
  -- the product of the list (ones dropped) by `g ≥ 2`, so `log₂ (Π ns) + 1` steps reach a coprime
  -- base (v3's `8·n² + 8` was a count, and `[2, 6¹⁴⁰]` ran out of it)
  let ps := cbase (Nat.log 2 ns.prod + 1) ns
  let e (f n : ℕ) : ℕ := multB (Nat.log 2 n + 1) f n
  let ok := qs.all fun q =>
    (ps.map fun f => f ^ e f q.num.natAbs).prod = q.num.natAbs ∧
      (ps.map fun f => f ^ e f q.den).prod = q.den
  -- (amendment, the lead 2026-11-25, decision 2) the base is checked here, not assumed of `cbase`
  -- (whose fuel can run out): every element `> 1` and the elements pairwise coprime
  let cop := ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)
  if !(ok && cop) then none else
  some <| qs.map fun q => (ps.zipIdx.map fun pi =>
    LvlK.cst 0 ((((e pi.1 q.num.natAbs : ℤ) - (e pi.1 q.den : ℤ) : ℤ) : ℚ)) * LvlK.x 0 ^ pi.2).sum

/-- Independence of `bs ++ [κ]` certified at a point: every exponent vector outside the span of the
earlier ones (sound: TB-S10a). -/
def indepAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match expVecs qs with
    | none => false
    | some vs =>
    (List.range vs.length).all fun i =>
      let pre := vs.take i
      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD i 0)).isNone

/-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}` from a point (checked by the builder). -/
def relAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) :
    Option (ℕ × List ℤ) := do
  let qs ← (bs ++ [κ]).mapM (evalAt rep pt)
  if qs.any (· = 0) then none else
  let vs ← expVecs qs
  let pre := vs.take bs.length
  let r ← spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)
  let N := denL r
  let m := (List.finRange pre.length).map fun j => ((N : ℚ) * r j).num
  if 0 < N ∧ npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 then
    pure (N, m) else none

/-- `ℕ → ℤ`, onto: `0, −1, 1, −2, 2, …` (amendment S, ADR 0051 v3.8). -/
def zz (n : ℕ) : ℚ := if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) else -(((n + 1) / 2 : ℕ) : ℚ)

/-- The `i`-th component of `n` under iterated `Nat.unpair`. -/
def ptComp : ℕ → ℕ → ℕ
  | n, 0 => n.unpair.1
  | n, i + 1 => ptComp n.unpair.2 i

/-- **(amendment S)** The enumeration of integer points: every finitely supported point of `ℤ^ℕ` is
`ptEnum n` for some `n`. -/
def ptEnum (n : ℕ) : ℕ → ℚ := fun i => zz (ptComp n i)

/-- **(amendment S)** The search's fuel. -/
def searchFuel : ℕ := 64

/-- **(amendment S)** A searched point (untrusted: every use re-checks it): the first of
`ptEnum 0, …, ptEnum (searchFuel − 1)` at which `κ` is certified independent of `bs` or given a
relation that passes `relAt`'s exact check. Two fixed points can miss a relation or an independence
(ADR 0051 v3.3, v3.8 item 5: at `c₀ = 3, 7` the values `2, c₀ + 1, 2c₀ + 2` have extra relations). -/
def searchPt (rep : FQRep) {k : ℕ} (bs : List (FQ k)) (κ : FQ k) : Option (ℕ → ℚ) :=
  (List.range searchFuel).findSome? fun n =>
    if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)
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
    sfIn e₀ = true → ∃ c, build rep e₀ = .ok c
  refused_meaning : ∀ rep e₀ why, build rep e₀ = .error why → why.Meaning e₀
  ledger_free : ∀ rep e₀ c, build rep e₀ = .ok c →
    ledgerFreeB (cfFQ rep k (nEL e₀)) c.ledger = true → LedgerFree (symsFQ k (nEL e₀)) c.ledger

end Risch.TB
