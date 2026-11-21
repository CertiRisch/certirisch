import Risch.G0F.Route
import Risch.GCInt5b.Defs

/-!
# ADR 0045 (R1): routing to the general-curve runs, definitions GC-D1–GC-D5

Signed off by the lead as ADR 0045 draft v2 (2026-11-21); the text is Appendix A's, verbatim (the
statements are in later files). `routeExpr6` extends ADR 0031's `routeExpr5`: only where it gives
ADR 0008's `rootOverLog` report back (RF2b's allowlist), `toXY e` (one radicand), the curve
`wⁿ = T` computed from it, the producer's stored integrand checked against the source
(`checkSrcGC`) and Eisenstein's witness (`checkDegGC`), then ADR 0043's `rischGC5b`.

* **GC-D1.** `ℚ(x)[w]` arithmetic and reduction modulo `wⁿ − T`.
* **GC-D2.** `curveT`, `curveOf`.
* **GC-D3.** `fracGC`, `GCStored`, `inpOf`, `checkDegGC`, `checkSrcGC`.
* **GC-D4.** `ProducerGC`, `Routed6`, `gcTrigger`, `gcAnswer`, `routeExpr6`.
* **GC-D5.** `gcReads`, `Routed6.Holds`, `Routed6.verdict`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCRoute

open Risch Risch.Build Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route Risch.GC Risch.GCInt

/-! ## GC-D1: polynomials in `w` over `ℚ(x)` -/

/-- Polynomials in `w` with coefficients in `ℚ(x)` (index `i` is the coefficient of `wⁱ`). -/
abbrev WP := List (Lvl 0)

def wGet (a : WP) (i : ℕ) : Lvl 0 := a.getD i 0

def wAdd (a b : WP) : WP := (List.range (max a.length b.length)).map fun i => wGet a i + wGet b i

def wNeg (a : WP) : WP := a.map (- ·)

def wMul (a b : WP) : WP :=
  (List.range (a.length + b.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => wGet a i * wGet b (k - i)).sum

def wPow (a : WP) : ℕ → WP
  | 0 => [1]
  | k + 1 => wMul (wPow a k) a

/-- One step of the reduction: `c·wᵏ ↦ c·T·w^{k−n}` (`k ≥ n`). -/
def wStep (n : ℕ) (T : Lvl 0) (b : WP) (k : ℕ) : WP :=
  let c := wGet b k
  (List.range (max b.length (k + 1))).map fun i =>
    if i = k then 0 else if i = k - n then wGet b i + c * T else wGet b i

/-- **GC-D1.** Reduction modulo `wⁿ − T` to exactly `n` coefficients (from the top; `[]` for
`n = 0`). -/
def wRed (n : ℕ) (T : Lvl 0) (a : WP) : WP :=
  if n = 0 then [] else
  let a' := ((List.range a.length).reverse.filter (n ≤ ·)).foldl (wStep n T) a
  (List.range n).map (wGet a')

/-- **GC-D1.** `a ≡ 0` modulo `wⁿ − T`. -/
def wZero (n : ℕ) (T : Lvl 0) (a : WP) : Bool := (wRed n T a).all (· == 0)

/-! ## GC-D2: the curve computed from the problem -/

/-- **GC-D2.** `T = P·Q^{n−1}` for `a = P/Q` (reduced): `w = Q·y` gives `wⁿ = Qⁿ·a = T`. -/
def curveT (p : XYProblem) : PQ := p.a.1.num * p.a.1.den ^ (p.n - 1)

/-- **GC-D2.** The curve `wⁿ − T = 0` in ADR 0029's form (`low = [−T, 0, …, 0]`). -/
def curveOf (p : XYProblem) : Curve := ⟨p.n, (-curveT p) :: List.replicate (p.n - 1) 0⟩

/-! ## GC-D3: the source, the stored part and its checks -/

/-- **GC-D3.** `toXY`'s source as a fraction `N/M` over `ℚ(x)[w]`, reading `y` as `w/Q`. `none` on
a generator (`e` not algebraic) or on an inverse of an element `≡ 0` modulo `wⁿ − T`. -/
def fracGC (n : ℕ) (T Q : Lvl 0) : XYExpr → Option (WP × WP)
  | .x => some ([Lvl.x 0], [1])
  | .y => some ([0, 1], [Q])
  | .gen _ => none
  | .rat q => some ([(q : Lvl 0)], [1])
  | .add a b => do
    let (na, ma) ← fracGC n T Q a
    let (nb, mb) ← fracGC n T Q b
    pure (wAdd (wMul na mb) (wMul nb ma), wMul ma mb)
  | .neg a => do
    let (na, ma) ← fracGC n T Q a
    pure (wNeg na, ma)
  | .mul a b => do
    let (na, ma) ← fracGC n T Q a
    let (nb, mb) ← fracGC n T Q b
    pure (wMul na nb, wMul ma mb)
  | .inv a => do
    let (na, ma) ← fracGC n T Q a
    if wZero n T na then none else pure (ma, na)
  | .pow a k => do
    let (na, ma) ← fracGC n T Q a
    pure (wPow na k, wPow ma k)

/-- **GC-D3. The stored part** (from the producer): the integrand in GI1's form
`g = Σ numᵢ wⁱ / den`, and Eisenstein's witness for `wⁿ − T`: `T = π·U` with `π` squarefree
(`s·π + t·π′ = 1`) and coprime to `U` (`u·π + v·U = 1`), so every root of `π` is a simple root of
`T`. Witnesses and problem data checked against the computed source (as ADR 0014's `HypStored`). -/
structure GCStored where
  num : List PQ
  den : PQ
  pi : PQ
  U : PQ
  s : PQ
  t : PQ
  u : PQ
  v : PQ
deriving Inhabited

/-- **GC-D3.** The input of the general-curve runs. -/
def inpOf (p : XYProblem) (st : GCStored) : GInput := ⟨curveOf p, st.num, st.den⟩

/-- **GC-D3.** Eisenstein's witness: a squarefree `π` of degree `≥ 1` with `T = π·U` and
`gcd(π, U) = 1`. -/
def checkDegGC (p : XYProblem) (st : GCStored) : Bool :=
  decide (1 ≤ st.pi.natDegree) && st.pi * st.U == curveT p &&
  st.s * st.pi + st.t * CPolynomial.derivative st.pi == 1 &&
  st.u * st.pi + st.v * st.U == 1

/-- **GC-D3. The source check:** the route is `g0` (`a ∈ ℚ(x)`), `n ≥ 2`, the stored shape, and
`(Σ numᵢ wⁱ)·M ≡ den·N` modulo `wⁿ − T` for `toXY`'s source `N/M`. -/
def checkSrcGC (p : XYProblem) (st : GCStored) : Bool :=
  let T := Frac.ofP (curveT p)
  let Q := Frac.ofP p.a.1.den
  decide (p.kind = .g0) && decide (2 ≤ p.n) && st.den != 0 && st.num.length == p.n &&
  match fracGC p.n T Q p.src.f with
  | some (N, M) =>
    wZero p.n T (wAdd (wMul (st.num.map Frac.ofP) M) (wNeg (wMul [Frac.ofP st.den] N)))
  | none => false

/-! ## GC-D4: the run -/

/-- **GC-D4.** The producer (untrusted): for a problem, a stored part and ADR 0043's certificate. -/
abbrev ProducerGC := XYProblem → Option (GCStored × GCert5b)

/-- **GC-D4.** The answer: `routeExpr5`'s (`base`), or the general-curve runs' on the problem
`toXY` computed from `e` (`hp`). -/
inductive Routed6 (e : Expr) where
  | base (r : Routed5 e)
  | gc (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (r : GResult5b (inpOf p st))

/-- **GC-D4. The trigger, an allowlist:** `routeExpr5`'s answer is `routeExpr4`'s `rootOverLog`
report (ADR 0031's RF2b; so G0-F did not answer). Every other answer is kept. -/
def gcTrigger {e : Expr} : Routed5 e → Bool
  | .base r4 => rootOverLog4 r4
  | _ => false

/-- **GC-D4.** The answers the route keeps: an `integral` or `notElementary`, GI5b's or GI5a's. -/
def gcAnswer {inp : GInput} : GResult5b inp → Bool
  | .integral .. | .notElementary .. => true
  | .gi5a (.integral ..) | .gi5a (.notElementary ..) => true
  | _ => false

/-- **GC-D4. The run** (a provenance body, rule 9c). `routeExpr5` first; only on the trigger,
`toXY e`, the producer's stored part and certificate, both checks, and `rischGC5b`; anything else
gives `routeExpr5`'s answer back. -/
def routeExpr6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) : Routed6 e :=
  let r5 := routeExpr5 pr pr2 prF e
  if gcTrigger r5 then
    match hp : toXY e with
    | none => .base r5
    | some p =>
      match prG p with
      | none => .base r5
      | some (st, c) =>
        if checkSrcGC p st && checkDegGC p st then
          let r := rischGC5b (fun _ => c) (inpOf p st)
          if gcAnswer r then .gc p hp st r else .base r5
        else .base r5
  else .base r5

/-! ## GC-D5: the meaning and the verdict -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **GC-D5.** An `integral` answer: there is a `D`-stable `K ⊆ L` with a realization of the input
(ADR 0032's `GReal`) whose integrand is `v`, and through every such realization the run's meaning
holds (as ADR 0014's `hypReads`). -/
def gcReads (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L]
    (inp : GInput) (r : GResult5b inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : GReal inp C K, ((R.gVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : GReal inp C K, ((R.gVal : K) : L) = v → r.Holds R

/-- **GC-D5. What an answer means** in `S` at `X`, about `e.eval S X`: `routeExpr5`'s on `base`;
on `gc`, `integral` is `gcReads`, `notElementary` says no elementary integral (new constants
allowed). -/
def Routed6.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    [CharZero L] (S : ExpLog L) (X : L) : Routed6 e → Prop
  | .base r => r.Holds C S X
  | .gc p _ st r =>
    match r with
    | .integral .. | .gi5a (.integral ..) => gcReads C (inpOf p st) r (e.eval S X)
    | .notElementary .. | .gi5a (.notElementary ..) =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True

end Meaning

/-- **GC-D5. The verdict.** -/
def Routed6.verdict {e : Expr} : Routed6 e → Option Bool
  | .base r => r.verdict
  | .gc _ _ _ r =>
    match r with
    | .integral .. | .gi5a (.integral ..) => some true
    | .notElementary .. | .gi5a (.notElementary ..) => some false
    | _ => none

end Risch.GCRoute
