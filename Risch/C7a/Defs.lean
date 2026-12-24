import Risch.GCRoute.Sound
import Risch.GC.C6c.SemSound5
import Risch.GC.C6c.RunARef
import Risch.AlgC.M3.CompleteM3
import Risch.AlgC.M4.P8.CompleteM4
import Risch.S2b.RadDyn
import Risch.GC.C6c7.Run

/-!
# ADR 0065 C7a: typed input to the class runs (definitions C7a-D1..D4)

Signed off as draft v2.1 (ADR 0065 §29.7). `checkSrc3`, `runC7a` and `Reads` are the signed text; `inpOf3`'s body is
untrusted (what is trusted is `checkSrc3`).
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7a

open Risch Risch.Build Risch.Route Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

/-! ## C7a-D1: the input of form 3, computed from `e` (untrusted body) -/

/-- The lcm of two denominators, up to a constant: `d₁·(d₂/gcd(d₁, d₂))`, read off `ofP d₂ / ofP d₁`'s reduced
numerator. -/
def lcmPQ (d₁ d₂ : PQ) : PQ := d₁ * (Frac.ofP d₂ / Frac.ofP d₁ : Lvl 0).1.num

/-- `u ∈ ℚ(x)ⁿ` as `Σ numᵢ wⁱ / den` with polynomial `numᵢ`: `den` a common denominator. -/
def clearDen (u : List (Lvl 0)) : List PQ × PQ :=
  let den := u.foldl (fun d c => lcmPQ d c.1.den) 1
  (u.map fun c => (c * Frac.ofP den).1.num, den)

/-- **C7a-D1 (form 3: one radical). The input of the class runs, computed from `e`** (rule 9c: computed, never
supplied). `toXY e` gives the routed problem (`kind = .g0`, `y = a^(1/n)` with the exponent's denominator `n` in lowest
terms, `a ∈ ℚ(x)`); the curve is ADR 0045's `curveOf p` (`wⁿ = T`, `w = Q·y`, `Q` the radicand's denominator), and the
integrand's coefficients in `w` are computed by `fracGC` and reduction modulo `wⁿ − T`. The body is an untrusted
deterministic function: what is trusted is C7a-D2's check.

The body: `fracGC` gives the source as `N/M` over `ℚ(x)[w]`; `N/M` in the basis `1, …, wⁿ⁻¹` solves
`(M·)·u = N mod wⁿ − T` (Gaussian elimination over `ℚ(x)`; `none` when singular, i.e. `M` a zero divisor, possible only
on a reducible curve); then a common denominator. -/
def inpOf3 (p : XYProblem) : Option AlgInput := do
  if p.kind ≠ .g0 ∨ p.n < 2 then none
  let n := p.n
  let T : Lvl 0 := Frac.ofP (curveT p)
  let (N, M) ← fracGC n T (Frac.ofP p.a.1.den) p.src.f
  let Nr := wRed n T N
  let cols := (List.range n).map fun j => wRed n T (wMul M (wPow [0, 1] j))
  let rows := (List.range n).map fun i => cols.map (wGet · i) ++ [wGet Nr i]
  let u ← Risch.S2b.RadDyn.gaussSolve n rows
  let (num, den) := clearDen u
  pure ⟨curveOf p, num, den⟩

/-! ## C7a-D2..D4 (signed text, v2.1) -/

/-- **C7a-D2. The source check** (ADR 0045's, reused): the computed input's curve is `curveOf p`, and its integrand
equals `toXY`'s source `N/M` modulo `wⁿ − T` (`checkSrcGC`, whose stored part carries `num`, `den`; its Eisenstein
fields are not read by `checkSrcGC`). `Curve` has exactly the fields `n` and `low`, so this compares the whole curve
(§29.7, amendment 2). -/
def checkSrc3 (p : XYProblem) (inp : AlgInput) : Bool :=
  decide (inp.C.n = (curveOf p).n) && decide (inp.C.low = (curveOf p).low) &&
    checkSrcGC p ⟨inp.num, inp.den, 0, 0, 0, 0, 0, 0⟩

/-- **C7a-D3. The run** (the order `integrateMC` uses, Q1): milestone 3, then milestone 4, each taken only when it
does not refuse, then class C's field-generic run at `ℚ`, `integrateMCcQ` (genus 0 and genus `≥ 1`). Until C6c-7 the
last step was the genus-0 run `integrateMC0`; C6c-7's S6 `integrateMC_eq_runC7a` showed the swap changes no answer the
old body gave (ADR 0065 §29.15). From C6c-7 to route R's switch (§28.48 step 3) it was `integrateMCc` (removed in ADR 0065 §28.59). `runC7a` is
`integrateMC` by definition. -/
def runC7a (inp : AlgInput) : AlgResult2 inp :=
  match Risch.AlgC.M3.integrateM3 inp with
  | .refused _ =>
    match Risch.AlgC.M4.P8.integrateM4 inp with
    | .refused _ => Risch.AlgCK.integrateMCcQ inp
    | r => r
  | r => r

/-- **C7a-D4. What an answer says about `e`** (as ADR 0045's `gcReads`): `integral`, some realization inside `L` has
`e`'s value as its integrand, and the answer holds in every realization; `notElementary`, `e`'s value has no
elementary integral over `L`; `refused`, nothing. -/
def Reads {L : Type} [Field L] [Differential L] (C : Type) [Field C] [Algebra C L] [CharZero L]
    (S : ExpLog L) (X : L) (e : Expr) {inp : AlgInput} [IsAlgClosed C] [CharZero C] : AlgResult2 inp → Prop
  | .integral a =>
    (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X) ∧
    ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), (AlgResult2.integral a : AlgResult2 inp).Holds R
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
  | .refused _ => True

end Risch.C7a
