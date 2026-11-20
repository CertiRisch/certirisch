import Risch.Route.Run
import Risch.G0K.Defs
import Risch.Hyp.LogCert
import Risch.HypK.LogCert
import Risch.Sqrt.Defs
import Risch.Const.Quadratic

/-!
# ADR 0017: routing to the newer entry points (G0K, HypB, HypK, Sq): the definitions

Definitions E1–E9 of ADR 0017, signed off 2026-11-10 (draft v2, Appendix A), verbatim. The new
run `routeExpr2` calls ADR 0014's `routeExpr` first and acts only where it gives ADR 0008's report
back. The statements N1–N8 are proved in the stages' files.
-/

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open scoped Differential

universe u

/-! ## E1: several square roots (`toXYk`) -/

/-- **E1.** The several-square-roots problem computed from `e`: the radicands `Pᵢ` (`yᵢ² = Pᵢ`,
in order of first occurrence) and the source in `x` and the `yᵢ`. No steps: `e` may contain no
`exp`/`log` other than the radical nodes. -/
structure XYkProblem where
  P : List (Lvl 0)
  src : XYkExpr

/-- **E1.** The radicands of `e`'s radical nodes `exp(c·log a)` with `c ∉ ℤ`: every such `c` has
denominator `2` (square roots only), else `none`. In order of first occurrence, without
repetition (syntactic equality). -/
def sqRadicands (e : Expr) : Option (List Expr) :=
  e.subterms.foldl (fun acc s => do
    let cur ← acc
    match radNode? s with
    | some (c, a) =>
      if c.den = 1 then pure cur
      else if c.den = 2 then pure (if cur.contains a then cur else cur ++ [a])
      else none
    | none => pure cur) (some [])

/-- `v^k` for an integer `k` in `XYkExpr`. -/
def zpowXYk (v : XYkExpr) (k : ℤ) : XYkExpr :=
  if 0 ≤ k then .pow v k.toNat else .inv (.pow v (-k).toNat)

/-- **E1.** The source: a radical node `exp(c·log aᵢ)` (with `2c ∈ ℤ`) is `yᵢ^{2c}`; `x`,
rationals and the field operations are themselves; any other `exp`/`log` gives `none`. -/
def trk (rads : List Expr) : Expr → Option XYkExpr
  | .x => some .x
  | .rat q => some (.rat q)
  | .add a b => do pure (.add (← trk rads a) (← trk rads b))
  | .mul a b => do pure (.mul (← trk rads a) (← trk rads b))
  | .neg a => do pure (.neg (← trk rads a))
  | .inv a => do pure (.inv (← trk rads a))
  | .zpow a k => do pure (zpowXYk (← trk rads a) k)
  | e@(.exp _) =>
    match radNode? e with
    | some (c, a) => do
      let i ← rads.idxOf? a
      if (2 * c).den = 1 then pure (zpowXYk (.y i) (2 * c).num) else none
    | none => none
  | .log _ => none

/-- **E1.** `toXYk`: at least two square-root radicands, each a rational function of `x`, and a
source with no other `exp`/`log`. -/
def toXYk (e : Expr) : Option XYkProblem := do
  let rads ← sqRadicands e
  if rads.length < 2 then none else
  let P ← rads.mapM (toLvl0 (some (Lvl.x 0)) (fun _ => none))
  let src ← trk rads e
  pure ⟨P, src⟩

/-- **E2.** The stored part for `rischSq` (the components, written by the producer). -/
structure SqStored where
  comps : List (Lvl 0)

/-- **E2.** The input: problem data from `toXYk`, the stored components from the producer. -/
def XYkProblem.toSq (p : XYkProblem) (s : SqStored) : SqInput := ⟨p.P, p.src, s.comps⟩

/-! ## E3: G0K's input (a conic over `ℚ(√d)`) -/

/-- **E3.** G0K's stored part over `K = ℚ(√d)`: the coordinate and the stored integrand. -/
structure G0KStored (d : ℚ) [Fact (¬ IsSquare d)] where
  coord : List (LvlK (QF d) 0)
  f : LvlK (QF d) 0

/-- **E3.** G0K's input from the routed problem: `n`, `a` and the source integrand are `toXY`'s,
the steps are dropped (G0K's source has none; the radicand's own `log a`, decision 3 of ADR
0014, is transported by N2, as K4 does for Hyp). -/
def XYProblem.toG0K (p : XYProblem) {d : ℚ} [Fact (¬ IsSquare d)] (s : G0KStored d) :
    G0KInput (QF d) :=
  ⟨p.n, p.a, s.coord, ⟨[], p.src.f⟩, s.f⟩

/-- **E3.** A producer's G0K offer: the field `ℚ(√d)` (with its non-square proof, checked by the
kernel when the producer is elaborated), the stored part and the witness. -/
structure G0KOffer where
  d : ℚ
  [hd : Fact (¬ IsSquare d)]
  s : G0KStored d
  w : G0KWitness (QF d)

attribute [instance] G0KOffer.hd

/-- **E3′.** A producer's HypK offer (ADR 0015): the field `ℚ(√d)` (non-square proof checked by
the kernel) and the log certificate over it. -/
structure HypKOffer where
  d : ℚ
  [hd : Fact (¬ IsSquare d)]
  c : HypLogCertK (QF d)

attribute [instance] HypKOffer.hd

/-! ## E4: the producers -/

/-- **E4.** The new producers (untrusted). `hypB` gives Hyp's stored part, an optional stage-2a
certificate and a log certificate (ADR 0013). -/
structure Producers2 where
  g0k : XYProblem → Option G0KOffer
  hypB : XYProblem → Option (HypStored × Option HypCert × HypLogCert)
  hypK : XYProblem → Option (HypStored × HypKOffer)
  sq : XYkProblem → Option (SqStored × SqCert)

/-! ## E5–E6: the routed answer and the run -/

/-- **E5.** The answer of the extended run: ADR 0014's (`base`), or one of the newer entry
points on a problem computed from `e` (`hp`). -/
inductive Routed2 (e : Expr) where
  | base (r : Routed e)
  | g0k (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
      (r : G0KResult (p.toG0K o.s))
  | hypB (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2)
      (s : HypStored) (r : HypBResult (p.toHyp s))
  | hypK (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2)
      (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (p.toHyp s))
  | sq (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))

/-- **E6. The run.** `routeExpr` first. Only where it gives ADR 0008's report back on a routable
report: on route `g0`, G0K, then (for `n = 2`) HypB, then HypK; with `toXY e = none`, Sq on
`toXYk e`. A refusal of the newer entry point gives the report back. HypK is run only with the
HypK producer's own stored part, with no stage-2a or ℚ log certificate (`rischHypK` re-runs
`rischHypB` first; with empty producers that part refuses). -/
def routeExpr2 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed2 e :=
  match routeExpr pr e with
  | .direct r =>
    if routable r then
      match hp : toXY e with
      | some p =>
        match hk : p.kind with
        | .g0 =>
          let viaHypK : Routed2 e :=
            if hn : p.n = 2 then
              match pr2.hypK p with
              | some (s, o) =>
                match rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) with
                | .refused .. => .base (.direct r)
                | h => .hypK p hp hk hn s o h
              | none => .base (.direct r)
            else .base (.direct r)
          let viaHypB : Routed2 e :=
            if hn : p.n = 2 then
              match pr2.hypB p with
              | some (s, ca, cl) =>
                match rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s) with
                | .refused _ _ => viaHypK
                | h => .hypB p hp hk hn s h
              | none => viaHypK
            else .base (.direct r)
          match pr2.g0k p with
          | some o =>
            match rischG0K (fun _ => some o.w) (p.toG0K o.s) with
            | .refused _ => viaHypB
            | a => .g0k p hp hk o a
          | none => viaHypB
        | .sub _ => .base (.direct r)
      | none =>
        match hq : toXYk e with
        | some q =>
          match pr2.sq q with
          | some (s, c) =>
            match rischSq (fun _ => some c) (q.toSq s) with
            | .refused _ => .base (.direct r)
            | a => .sq q hq s a
          | none => .base (.direct r)
        | none => .base (.direct r)
    else .base (.direct r)
  | r => .base r

/-! ## E7–E8: what a routed answer means -/

variable {L : Type u} [Field L] [Differential L]

/-- **E7.** A G0K answer read in `L`: realizations live in `D`-stable subfields `K ⊆ L` (the
user's `L` also holds the radicand's `log a`), as ADR 0014's `hypReads`. -/
def g0kReads (C : Type u) [Field C] [Algebra C L] (o : G0KOffer) (inp : G0KInput (QF o.d))
    (r : G0KResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp C K, ((R.srcVal inp.src.f : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : OrigRealizationK inp C K, ((R.srcVal inp.src.f : K) : L) = v → r.Holds R

/-- **E7.** A HypB answer read in `L` (ADR 0014's `hypReads`, for `HypBResult`). -/
def hypBReads (C : Type u) [Field C] [CharZero C] [Algebra C L] (inp : HypInput) (r : HypBResult inp)
    (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **E7.** A HypK answer read in `L` (realizations over `ℚ(√d)`, in subfields). -/
def hypKReads (C : Type u) [Field C] [CharZero C] [Algebra C L] (o : HypKOffer) (inp : HypInput)
    (r : HypKResult (QF o.d) inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **E7.** A Sq answer read in `L`. -/
def sqReads (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] (inp : SqInput)
    (r : SqResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : SqRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **E8.** What a routed answer means in `S` at `X`, about `e.eval S X`: ADR 0014's `Holds` on
`base`; an `integral`-kind answer of a newer entry point holds through every realization (in a
subfield) whose source is `e`'s value, and one exists; a `notElementary`-kind answer means `e`'s
value has no elementary integral over `L`, with any constants: ADR 0014's precedent (its routed
`notElementary` for G0, G0.Sub and Hyp is the same `L`-level claim, the user-facing one), so the
routed statement does not restate the entry points' certificates (review L-1, recorded). Refusals
are never returned (N6); their case claims nothing. HypK's `.base` case is `False`: the router
passes empty stage-2a and `ℚ` log producers, so `rischHypK` never returns it, and a `.base`
answer cannot hold vacuously (review L-1). -/
def Routed2.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed2 e → Prop
  | .base r => r.Holds C S X
  | .g0k p _ _ o r =>
    match r with
    | .integral .. => g0kReads C o (p.toG0K o.s) r (e.eval S X)
    | .refused _ => True
  | .hypB p _ _ _ s r =>
    match r with
    | .stage2a (.integral ..) | .integralLog .. => hypBReads C (p.toHyp s) r (e.eval S X)
    | .stage2a (.notElementary ..) | .notElementaryLog .. =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .hypK p _ _ _ s o r =>
    match r with
    | .integralLogK .. => hypKReads C o (p.toHyp s) r (e.eval S X)
    | .base _ => False
    | .refused .. => True
  | .sq p _ s r =>
    match r with
    | .integral .. => sqReads C (p.toSq s) r (e.eval S X)
    | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .refused _ => True

/-- **E9.** The verdict, for the no-flip statement. -/
def Routed2.verdict {e : Expr} : Routed2 e → Option Bool
  | .base r => r.verdict
  | .g0k _ _ _ _ (.integral ..) => some true
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) | .hypB _ _ _ _ _ (.integralLog ..) => some true
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) | .hypB _ _ _ _ _ (.notElementaryLog ..) =>
      some false
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => some true
  | .sq _ _ _ (.integral ..) => some true
  | .sq _ _ _ (.notElementary ..) => some false
  | _ => none

end Risch.Route
