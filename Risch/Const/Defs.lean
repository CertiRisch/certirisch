import Risch.Build.Builder
import Risch.Interval.Eval

/-!
# ADR 0026, part C: constants as indeterminates, `integral` with side conditions (C1–C9)

Definitions signed off in ADR 0026 (draft v2.1, Appendix A, part C), verbatim. The statements
KC2–KC8 are in `Risch/Const/Sound.lean`; KC1 is `Risch/Const/Spec.lean`.

* **Constants are tower steps with derivative `0`.** `log κ` (any constant argument) and `exp q`
  (any constant argument) become generators `t` with `t′ = 0`, i.e. indeterminates. The walk
  (ADR 0008's D4, unchanged) already builds such steps: `Step.log κ` has `t′ = κ′/κ = 0`. Only the
  builder's `decide` turned them into `logConst`/`expConst` reports; `decideC` makes them `gen`,
  after trying a relation over the constant steps so far (`log 4 = 2·log 2`, `e^{x+1} = e·eˣ`).
* **No regularity, no embedding.** The meaning is a **specialization**: a ring hom `ψ` from a
  subring of the formal tower's top level into `L`, compatible with the derivations, sending each
  value to its subterm (KC1, `walkC_sound`). It needs no transcendence of the constants, so it
  holds in every exp/log structure where the expression is defined, whatever `Lg 2` is there.
  The tower check (`regularB`) is not run.
* **Side conditions** are `G`'s conditions (`Expr.conditions`), classified (C5, computed from `e`
  and `G`): `fromE` (also a condition of `e`), `structural` (holds in every structure, KC2),
  `realOnly` (closed, neither: a **stated hypothesis** until S7, and its real reading is checked by
  the interval layer, KC4), `openC` (involves `x`, neither: a hypothesis, as ADR 0018's `G` defined).
* **The run** (`integrateC`, C8): build `e + G` with `buildC` (untrusted), walk, decide
  `D(vG) = ve`, check `famOK` (the formal model exists: KC6), and check **every condition of `e`
  and `G`** on a neighbourhood of the certificate's sample point `x₀`, at one precision of a fixed
  schedule (v2: the real reading is non-vacuous, KC8; the classes are kept for the meaning only).
  Any failure is a refusal (as ADR 0018 v2: no report exit).
-/

namespace Risch.Const

open Risch Risch.Build Risch.Interval
open scoped Differential

/-! ## C1: constant steps -/

/-- **C1.** The constant steps of a state: those whose `wⱼ = ρⱼ′/ρⱼ` is `0`. -/
def constIdx (s : St) : List (Fin s.n) := (List.finRange s.n).filter fun j => s.T.w j = 0

/-! ## C2: the builder's relation search over the constant steps (untrusted helpers) -/

/-- The multiplicity of the prime `p` in `n`. -/
def mult (p n : ℕ) : ℕ := (Nat.primeFactorsList n).count p

/-- Integer exponents `k` with `|κ| = ∏ |ρⱼ|^{kⱼ}` and matching sign, if the prime-exponent system
has an integral solution (untrusted: the walk re-checks the identity). -/
def factorOver (κ : ℚ) (ρs : List ℚ) : Option (List ℤ) :=
  if κ = 0 ∨ ρs.any (· = 0) then none else
  let ps := ((κ :: ρs).flatMap fun q =>
    Nat.primeFactorsList q.num.natAbs ++ Nat.primeFactorsList q.den).dedup
  let ev (q : ℚ) (p : ℕ) : ℚ := ((mult p q.num.natAbs : ℤ) - (mult p q.den : ℤ) : ℤ)
  let m := ρs.length
  let A : Array (Array ℚ) := (ps.map fun p => (ρs.map fun ρ => ev ρ p).toArray).toArray
  let b : Array ℚ := (ps.map fun p => ev κ p).toArray
  match Risch.Linear.solveArr ps.length m A b with
  | .inl x =>
    let k := (List.range m).map fun j => x.getD j 0
    if k.all (·.den = 1) then
      let kz := k.map (·.num)
      if ((ρs.zip kz).map fun (ρz : ℚ × ℤ) => ρz.1 ^ ρz.2).prod = κ then some kz else none
    else none
  | .inr _ => none

/-- An exponent list of length `s.n` from `(step, exponent)` pairs. -/
def kvec (s : St) (pairs : List (Fin s.n × ℤ)) : List ℤ :=
  (List.finRange s.n).map fun j => ((pairs.find? (·.1 = j)).map (·.2)).getD 0

/-- Entrywise sum. -/
def addL (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

/-- `κ = ∏ ρⱼ^{kⱼ}` over the constant `log` steps with a rational argument. -/
def ratRel (s : St) (κ : ℚ) : Option (List ℤ) :=
  let js := (constIdx s).filterMap fun j =>
    if Tower.isLog s.T j then (ratOf (s.T.rad j)).map fun q => (j, q) else none
  (factorOver κ (js.map (·.2))).map fun k => kvec s ((js.zip k).map fun (jq, z) => (jq.1, z))

/-- `v = Σ kⱼθⱼ` over the constant steps, with integer `k`. -/
def thetaRel (s : St) (v : Lvl s.n) : Option (List ℤ) :=
  let js := (constIdx s).toArray
  match spanQ (fun i : Fin js.size => s.T.theta js[i]) v with
  | some r =>
    if (List.finRange js.size).all fun i => (r i).den = 1 then
      some (kvec s ((List.finRange js.size).map fun i => (js[i], (r i).num)))
    else none
  | none => none

/-- A constant `log` argument: a rational over the rational constant `log` steps, or equal to one
constant step's `ρ`. -/
def constLogRel (s : St) (v : Lvl s.n) : Option (List ℤ) :=
  match ratOf v with
  | some κ => ratRel s κ
  | none =>
    ((constIdx s).find? fun j => s.T.rad j = v).map fun j => kvec s [(j, 1)]

/-! ## C3: the builder (untrusted completeness code; v2, review M-4) -/

/-- The step coefficients of a non-constant argument, as `decide` reads them (`spanQ` on the step
targets), if they are integers. -/
def intSpan (s : St) (t : Lvl s.n) : Option (List ℤ) :=
  match spanQ s.T.w t with
  | some r => if denL r = 1 then some ((List.finRange s.n).map fun j => (r j).num) else none
  | none => none

/-- **C3 (untrusted).** ADR 0008's `decide`, except at `exp`/`log` nodes:
* a **constant** argument (`v′ = 0`): a relation over the constant steps (`rw`), else a new
  constant step (`gen`), where `decide` would report `logConst`/`expConst`;
* a non-constant argument where `decide` does not give a witness: the integer step coefficients
  `k` (`spanQ` on the step targets, `N = 1`), and the **constant remainder** (`v − Σ kⱼθⱼ` for
  `exp`, `v / ∏ ρⱼ^{kⱼ}` for `log`) re-expressed over the constant steps (`rw` with the summed
  exponents: `e^{x+1} = e·eˣ`, `log(2x) = log 2 + log x`, `2^{2x−1} = (2ˣ)²·2⁻¹`); else
  `decide`'s own answer (a report or a failure; the run refuses). -/
def decideC (sub : List Expr) (s : St) (p : ℕ) : Except (Option Report) Ann := do
  let some node := sub[p]? | throw none
  let ch (c : Expr) : Except (Option Report) (Lvl s.n) :=
    match s.get (posOf sub c) with
    | some v => .ok v
    | none => .error none
  match node with
  | .exp b => do
      let v ← ch b
      if s.T.D v = 0 then
        match thetaRel s v with
        | some k => pure (.rw 1 k)
        | none => pure .gen
      else
        match decide sub s p with
        | .ok a => pure a
        | .error r =>
          match intSpan s (s.T.D v) with
          | some k =>
            match thetaRel s (v - combZ (vecOf k s.n) s.T.theta) with
            | some k' => pure (.rw 1 (addL k k'))
            | none => throw r
          | none => throw r
  | .log b => do
      let v ← ch b
      if v = 0 then throw (some .undefined)
      if s.T.D v = 0 then
        match constLogRel s v with
        | some k => pure (.rw 1 k)
        | none => pure .gen
      else
        match decide sub s p with
        | .ok a => pure a
        | .error r =>
          match intSpan s (s.T.D v / v) with
          | some k =>
            match constLogRel s (v / radProd (vecOf k s.n) s.T.rad) with
            | some k' => pure (.rw 1 (addL k k'))
            | none => throw r
          | none => throw r
  | _ => decide sub s p

/-- The height of a rational: `|num| + den`. -/
def qHeight (κ : ℚ) : ℕ := κ.num.natAbs + κ.den

/-- The weight of an expression: the sum of the heights of its `log (rat κ)` subterms. -/
def logWeight (a : Expr) : ℕ :=
  (a.subterms.filterMap fun s => match s with
    | .log (.rat κ) => some (qHeight κ)
    | _ => none).sum

/-- **C3 (untrusted).** The visiting order: first the `log` subterms with a rational argument,
by height (so `log 2` before `log 4`, and `log 2`, `log 5` before `log 10`: the smaller argument
becomes the step and the larger a rewrite); then the `exp` subterms whose argument contains such a
`log`, by weight (so `2ˣ` before `4ˣ`: `4ˣ = (2ˣ)²` is a rewrite, while `2ˣ = (4ˣ)^{1/2}` would need
rescaling); each after its own subterms; then ADR 0008's `visitOrder` (signed off; unchanged), which
orders everything else. Untrusted (review M-4): the walk accepts any children-first order and
re-checks every annotation, KC1 holds for any successful walk, and the side conditions and their
classes are functions of `e` and `G` alone; the order decides only answer versus refusal. -/
def visitOrderC (e : Expr) : List ℕ :=
  let sub := e.subterms
  let cl : List (ℕ × ℕ) := (List.range sub.length).filterMap fun p =>
    match (sub[p]? : Option Expr) with
    | some (Expr.log (Expr.rat κ)) => some (qHeight κ, p)
    | _ => none
  let ce : List (ℕ × ℕ) := (List.range sub.length).filterMap fun p =>
    match (sub[p]? : Option Expr) with
    | some (Expr.exp a) => if logWeight a = 0 then none else some (logWeight a, p)
    | _ => none
  let subOf (hp : ℕ × ℕ) : List ℕ :=
    match sub[hp.2]? with
    | some s => s.subterms.map (posOf sub)
    | none => []
  let pre := (cl.mergeSort fun a b => a.1 ≤ b.1).flatMap subOf
  let pre2 := (ce.mergeSort fun a b => a.1 ≤ b.1).flatMap subOf
  dedupKeep (pre ++ pre2 ++ visitOrder e)

/-- **C3 (untrusted).** ADR 0008's `build` with `decideC` and `visitOrderC`. -/
def buildC (e : Expr) : BuildOut :=
  let sub := e.subterms
  let rec go : List ℕ → St → List (ℕ × Ann) → BuildOut
    | [], _, acc => .rep ⟨acc⟩
    | p :: ps, s, acc =>
      match decideC sub s p with
      | .error (some r) => .report ⟨acc, p, r⟩
      | .error none => .failed s!"internal at position {p}"
      | .ok a =>
        match visitOne sub s p a with
        | .ok s' => go ps s' (acc ++ [(p, a)])
        | .error m => .failed m
  go (visitOrderC e) St.init []

/-! ## C4: structural conditions (hold in every exp/log structure) -/

/-- **C4.** Is the expression closed (no `x`)? -/
def closedB : Expr → Bool
  | .x => false
  | .rat _ => true
  | .add a b | .mul a b => closedB a && closedB b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => closedB a

/-- **C4.** A rational linear form in logs of rationals, `Σ rᵢ·log κᵢ`, as `(rᵢ, κᵢ)`. -/
def logLin? : Expr → Option (List (ℚ × ℚ))
  | .log (.rat κ) => some [(1, κ)]
  | .add a b => do pure ((← logLin? a) ++ (← logLin? b))
  | .neg a => do pure ((← logLin? a).map fun rk => (-rk.1, rk.2))
  | .mul (.rat q) a => do pure ((← logLin? a).map fun rk => (q * rk.1, rk.2))
  | _ => none

/-- **C4.** `Σ rᵢ·log κᵢ ≠ 0` in every structure where each `log κᵢ` is defined: with `N` the
common denominator, `∏ κᵢ^{N·rᵢ} ≠ 1` (then `E` of the form is not `1`). -/
def logLinNZ (l : List (ℚ × ℚ)) : Bool :=
  let N : ℕ := l.foldl (fun acc rk => Nat.lcm acc rk.1.den) 1
  (l.map fun rk => rk.2 ^ ((N : ℚ) * rk.1).num).prod ≠ 1

/-- **C4.** Nonzero in every structure where it is defined. -/
def nzB : Expr → Bool
  | .rat q => q ≠ 0
  | .mul a b => nzB a && nzB b
  | .neg a => nzB a
  | .inv _ => true                         -- defined ⟹ the argument is nonzero (review N-2)
  | .zpow a k => decide (k < 0) || nzB a   -- likewise for a negative power
  | .exp _ => true
  | .add (.rat r) (.exp b) | .add (.exp b) (.rat r) =>
      r == 1 || (r == -1 && match b with | .rat q => q ≠ 0 | _ => false)
  | a => match logLin? a with
    | some l => logLinNZ l
    | none => false

/-- **C4.** In `P` in every structure where it is defined. -/
def inPB : Expr → Bool
  | .exp _ => true
  | _ => false

/-- **C4.** In `A` in every structure where it is defined. -/
def inAB : Expr → Bool
  | .log _ => true
  | .add a b => inAB a && inAB b
  | .neg a => inAB a
  | .mul (.rat q) a => q.den == 1 && inAB a
  | .rat q => q == 0
  | _ => false

/-- The argument of a condition. -/
def condArg : Expr.Cond → Expr
  | .nonzero a | .expArg a | .logArg a => a

/-- **C4.** A structural condition. -/
def structOK : Expr.Cond → Bool
  | .nonzero a => nzB a
  | .logArg a => inPB a
  | .expArg a => inAB a

/-! ## C5: the side conditions and their classes -/

/-- **C5.** The class of one of `G`'s conditions (computed from `e` and the condition). -/
inductive SideClass where
  | fromE | structural | realOnly | openC
  deriving DecidableEq, Repr

/-- **C5.** The classifier. -/
def classify (e : Expr) (c : Expr.Cond) : SideClass :=
  if c ∈ e.conditions then .fromE
  else if structOK c then .structural
  else if closedB (condArg c) then .realOnly
  else .openC

/-- **C5.** `G`'s conditions of one class, in `G.conditions` order. -/
def sideConds (e G : Expr) (k : SideClass) : List Expr.Cond :=
  G.conditions.filter fun c => classify e c = k

/-! ## C6: the formal model's precondition -/

/-- **C6, helper.** Is `|κ|`'s prime-exponent vector in the ℚ-span of the `|ρ|`'s (a rational
multiplicative dependence, e.g. `2 = 4^{1/2}`)? -/
def expSpan (κ : ℚ) (ρs : List ℚ) : Bool :=
  let ps := ((κ :: ρs).flatMap fun q =>
    Nat.primeFactorsList q.num.natAbs ++ Nat.primeFactorsList q.den).dedup
  let ev (q : ℚ) (p : ℕ) : ℚ := ((mult p q.num.natAbs : ℤ) - (mult p q.den : ℤ) : ℤ)
  let A : Array (Array ℚ) := (ps.map fun p => (ρs.map fun ρ => ev ρ p).toArray).toArray
  let b : Array ℚ := (ps.map fun p => ev κ p).toArray
  match Risch.Linear.solveArr ps.length ρs.length A b with
  | .inl _ => true
  | .inr _ => false

/-- **C6.** The formal model exists (`ofFamilies`; KC6): the `θ` are ℚ-independent; the `w` of
the non-constant steps are ℚ-independent; every constant step is an `exp` step or a `log` step with
a rational argument, and those arguments are multiplicatively independent over ℚ (their
prime-exponent vectors are ℚ-independent, so no `∏ κᵢ^{kᵢ} = ±1` with `k ≠ 0`). -/
def famOK (s : St) : Bool :=
  let all := List.finRange s.n
  let indep (f : Fin s.n → Lvl s.n) (js : List (Fin s.n)) : Bool :=
    (List.range js.length).all fun i =>
      let pre := (js.take i).toArray
      match js[i]? with
      | some j => (spanQ (fun a : Fin pre.size => f pre[a]) (f j)).isNone
      | none => true
  let cs := constIdx s
  let ncs := all.filter fun j => !(cs.contains j)
  let ratLogs : List (Option ℚ) := cs.map fun j =>
    if Tower.isLog s.T j then ratOf (s.T.rad j) else some 0
  indep s.T.theta all && indep s.T.w ncs &&
    ratLogs.all (·.isSome) &&
    (let qs := (cs.filter fun j => Tower.isLog s.T j).filterMap fun j => ratOf (s.T.rad j)
     (List.range qs.length).all fun i =>
       match qs[i]? with
       | some q => q ≠ 0 && !expSpan q (qs.take i)
       | none => true)

/-! ## C7: the precision schedule (a constant of the run) -/

/-- **C7.** The precisions tried, in order, for the sample-point check (C8). -/
def precs : List ℕ := [24, 64, 160]

/-! ## C8: the answer, the run, and its meaning -/

/-- **C8.** The answer: `integral` (the checked walk of `e + G`, the identity, the formal model's
precondition, and a precision at which **every condition of `e` and of `G`** is certified on the
neighbourhood `nearI x₀ prec` of the certificate's sample point `x₀`), or a refusal. The
sample-point check (v2, reviews M-1, M-2) does not look at the classes: closed and open conditions
alike are checked. -/
inductive IntResultC (e G : Expr) (x₀ : ℚ) where
  | integral (c : RepCert) (s : St)
      (hw : walk (Expr.add e G).subterms c.visit = .ok s)
      (hid : ∃ ve vG, s.get ((Expr.add e G).subterms.idxOf e) = some ve ∧
        s.get ((Expr.add e G).subterms.idxOf G) = some vG ∧ s.T.D vG = ve)
      (hfam : famOK s = true)
      (prec : ℕ)
      (hsample : ∀ c ∈ e.conditions ++ G.conditions, checkRealAt prec (nearI x₀ prec) c = true)
  | refused (why : String)

/-- **C8. The run** (rule 9c: the tower, values, identity, side conditions and their classes are
computed from `e` and `G`; the witnesses are `G`, the sample point `x₀` and the builder's checked
annotations; any `x₀` that passes is fine). -/
def integrateC (e G : Expr) (x₀ : ℚ) : IntResultC e G x₀ :=
  let j := Expr.add e G
  match buildC j with
  | .rep c =>
    match hw : walk j.subterms c.visit with
    | .ok s =>
      match hve : s.get (j.subterms.idxOf e), hvG : s.get (j.subterms.idxOf G) with
      | some ve, some vG =>
        if hid : s.T.D vG = ve then
          if hfam : famOK s = true then
            match hp : precs.find? (fun p =>
                (e.conditions ++ G.conditions).all (checkRealAt p (nearI x₀ p))) with
            | some p =>
              .integral c s hw ⟨ve, vG, hve, hvG, hid⟩ hfam p (by
                have := List.find?_some hp
                simpa [List.all_eq_true, or_imp, forall_and] using this)
            | none => .refused "a side condition is not certified at the sample point at any precision"
          else .refused "the formal model's precondition (famOK) fails"
        else .refused "the identity G′ = e fails"
      | _, _ => .refused "a value is missing"
    | .error m => .refused m
  | .report _ => .refused "the certificate does not build: a report on e + G"
  | .failed m => .refused m

section Meaning

variable {L : Type} [Field L] [Differential L]

/-- **C9.** What an answer means in `S` at `X`: `integral` says that `e = G′` wherever `G`'s
open and real-only side conditions hold (its `fromE` conditions hold where `e` is defined, its
structural ones everywhere: KC2). Refusals claim nothing. -/
def IntResultC.Holds {e G : Expr} {x₀ : ℚ} (S : ExpLog L) (X : L) : IntResultC e G x₀ → Prop
  | .integral .. =>
      (∀ c ∈ sideConds e G .openC, c.Holds S X) →
      (∀ c ∈ sideConds e G .realOnly, c.Holds S X) →
      e.eval S X = (G.eval S X)′
  | .refused _ => True

end Meaning

end Risch.Const
