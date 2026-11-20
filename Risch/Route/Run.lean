import Risch.Route.XYSound
import Risch.Build.EndToEnd
import Risch.G0.Answer
import Risch.G0.Sub.Answer
import Risch.Hyp.Sound

/-!
# ADR 0014, R2: the routed run and its meaning (F4–F6)

F4 and F5 are the signed-off text (ADR 0014, Appendix A), verbatim. F6's `integral` clauses
quantify over Amendment F3's predicates (`G0Result.Holds`, `SubResult.Holds`, `HypResult.Holds`,
the certificate identity; merged at `431f687`), as ADR 0014's decision 7 ("R2's form") says:
there is a realization of the routed input whose source integrand is `e`'s value, and through
every such realization the signed-off run's answer holds. `certRHS` is dropped for F3's
`certVal` (they are identical: ADR 0014, Appendix D).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp
open scoped Differential

/-! ## F4: the stored parts (from untrusted producers) and the inputs -/

/-- **F4.** What a G0 or G0.Sub producer adds: the coordinate and the stored tower and integrand
(problem data **checked against the computed source** by `checkSrc`/`checkSrcS`). -/
structure G0Stored where
  coord : List (Lvl 0)
  m : ℕ
  T : Tower m
  f : Lvl m

/-- **F4.** What a Hyp producer adds: the stored integrand `A + B·y` (checked by `checkSrcH`). -/
structure HypStored where
  A : Lvl 0
  B : Lvl 0

/-- **F4.** The inputs: the computed problem with the stored part. -/
def XYProblem.toG0 (p : XYProblem) (s : G0Stored) : G0Input :=
  ⟨p.n, p.a, s.coord, p.src, s.m, s.T, s.f⟩

def XYProblem.toSub (p : XYProblem) (k : SubKind) (s : G0Stored) : SubInput :=
  ⟨p.n, p.a, s.coord, k, p.src, s.m, s.T, s.f⟩

def XYProblem.toHyp (p : XYProblem) (s : HypStored) : HypInput :=
  ⟨p.a, p.src.f, s.A, s.B⟩

/-- **F4.** The producers (untrusted): for a computed problem, a stored part and a
certificate, or nothing. -/
structure Producers where
  g0 : XYProblem → Option (G0Stored × ParamCert)
  sub : XYProblem → Option (G0Stored × ParamCert)
  hyp : XYProblem → Option (HypStored × HypCert)

/-! ## F5: the routed answer and the run -/

/-- **F5.** The routed answer: ADR 0008's, or a radicals entry point's on the problem `toXY`
computed from `e` (`hp`), with the route `toXY` chose (`hk`). -/
inductive Routed (e : Expr) where
  | direct (r : ExprResult e)
  | g0 (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored)
      (r : G0Result (p.toG0 s))
  | sub (p : XYProblem) (k : SubKind) (hp : toXY e = some p) (hk : p.kind = .sub k)
      (s : G0Stored) (r : SubResult (p.toSub k s))
  | hyp (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2)
      (s : HypStored) (r : HypResult (p.toHyp s))

/-- **F5.** Is the answer a report that routes (`rootOverLog`, `expPair`)? -/
def routable {e : Expr} : ExprResult e → Bool
  | .report _ o _ => o.kind == .rootOverLog || o.kind == .expPair
  | _ => false

/-- **F5 (v2).** Is a routed answer `invalidTower`? (For K6: never returned; L-1.) -/
def g0Invalid {inp : G0Input} : G0Result inp → Bool
  | .answer _ _ _ (.invalidTower _) => true
  | _ => false

def subInvalid {inp : SubInput} : SubResult inp → Bool
  | .answer _ _ _ (.invalidTower _) => true
  | _ => false

/-- **F5. The run.** `integrateExpr`; on a routable report with `toXY e = some p`: route `g0`
runs G0 (then, on a G0 refusal with `n = 2`, Hyp), route `sub k` runs G0.Sub. A refusal of the
routed entry point gives the report back; **so does a routed `invalidTower` (v2, L-1).** -/
def routeExpr (pr : Producers) (e : Expr) : Routed e :=
  let r := integrateExpr e
  if routable r then
    match hp : toXY e with
    | none => .direct r
    | some p =>
      match hk : p.kind with
      | .g0 =>
        let viaHyp : Routed e :=
          if hn : p.n = 2 then
            match pr.hyp p with
            | some (s, c) =>
              match rischHyp (fun _ => some c) (p.toHyp s) with
              | .refused _ => .direct r
              | h => .hyp p hp hk hn s h
            | none => .direct r
          else .direct r
        match pr.g0 p with
        | some (s, c) =>
          match rischG0With (fun _ => some c) (p.toG0 s) with
          | .refused _ => viaHyp
          | .answer _ _ _ (.invalidTower _) => .direct r   -- v2, L-1: the report, without trying Hyp
          | a => .g0 p hp hk s a
        | none => viaHyp
      | .sub k =>
        match pr.sub p with
        | some (s, c) =>
          match rischSubWith (fun _ => some c) (p.toSub k s) with
          | .refused _ => .direct r
          | .answer _ _ _ (.invalidTower _) => .direct r   -- v2, L-1
          | a => .sub p k hp hk s a
        | none => .direct r
  else .direct r

/-! ## F6: meaning -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **F6 (decision 7, R2's form).** Hyp's `integral`: there is a `D`-stable `K ⊆ L` with a
realization of the routed input whose source integrand is `e`'s value, and through every such
realization Hyp's answer holds (F3's E7: the certificate's antiderivative `(h + b)·y`). -/
def hypReads (C : Type u) [Field C] [CharZero C] [Algebra C L] (inp : HypInput) (r : HypResult inp)
    (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **F6 (decision 7, R2's form).** What a routed answer means in `S` at `X`: as ADR 0008's D8,
**about `e.eval S X`**. `integral`: there is a realization of the routed input in `L` whose
source integrand is `e`'s value, and through **every** such realization F3's predicate holds
(the certificate's identity). A routed `invalidTower` is never returned (L-1, K6); its case keeps
its meaning. -/
def Routed.Holds {e : Expr} (C : Type u) [Field C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed e → Prop
  | .direct r => r.Holds S X
  | .g0 p _ _ s r =>
    match r with
    | .answer _ _ _ (.integral _ _) =>
        (∃ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X) ∧
        ∀ R : OrigRealization (p.toG0 s) C L, R.srcVal (p.toG0 s).src.f = e.eval S X →
          r.Holds R
    | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower (p.toG0 s).T
    | .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) =>
        (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .sub p k _ _ s r =>
    match r with
    | .answer _ _ _ (.integral _ _) =>
        (∃ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X) ∧
        ∀ R : SubRealization (p.toSub k s) C L, R.srcVal (p.toSub k s).src.f = e.eval S X →
          r.Holds R
    | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower (p.toSub k s).T
    | .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) =>
        (∀ q ∈ qs, ¬ q.Holds) → ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .hyp p _ _ _ s r =>
    match r with
    | .integral .. => hypReads C (p.toHyp s) r (e.eval S X)
    | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .refused _ => True

/-- **F6.** The verdict, for the no-flip statement: `some true` integral, `some false` not
elementary, `none` otherwise. -/
def Routed.verdict {e : Expr} : Routed e → Option Bool
  | .direct (.ran _ _ _ (.integral _ _)) => some true
  | .direct (.ran _ _ _ .notElementary) => some false
  | .g0 _ _ _ _ (.answer _ _ _ (.integral _ _)) => some true
  | .g0 _ _ _ _ (.answer _ _ _ .notElementary) => some false
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral _ _)) => some true
  | .sub _ _ _ _ _ (.answer _ _ _ .notElementary) => some false
  | .hyp _ _ _ _ _ (.integral ..) => some true
  | .hyp _ _ _ _ _ (.notElementary ..) => some false
  | _ => none

end Meaning

end Risch.Route
