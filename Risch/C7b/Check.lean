import Risch.C7b.Defs

/-!
# ADR 0065 C7b: the check's statements (S3, S4)

Statements signed off as draft v1.1 (ADR 0065 §28.41, §28.42), copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`.
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

/-- **C7b-S3 (dependent radicals are outside class C).** If `T` is a constant times a `d`-th power with
`d ≥ 2`, `d ∣ m` (e.g. `√x·√(4x)`: `T = 4x²`; `√(4x²+2)·√(6x²+3)`: `T = 12·(2x²+1)²`), the curve is not absolutely
irreducible, so the input is not in `SC` (the run's `total` makes no promise; an answer it gives still reads, S6). -/
theorem notAbsIrr_of_pow (p : XYMProblem) (ex : List ℕ) (c : ℚ) (U : ℚ[X]) (d : ℕ) (hd : 2 ≤ d)
    (hdm : d ∣ mergeM p.n ex) (hT : τ (curveTM p ex) = Polynomial.C c * U ^ d) :
    ¬ Risch.GC.C6c.SC ⟨curveM p ex, [], 1⟩ := by
  sorry

/-- **C7b-S4 (the check's meaning; trusted).** For any values `rᵢ` with `rᵢ^nᵢ = aᵢ(X)` (every branch), a passing
check gives `w^m = T(X)` for `w = q(X)·∏ rᵢ^eᵢ`, and the source's value is `Σ numⱼ(X)·w^j / den(X)` wherever the
source is defined. No sign: the identity holds in `A`. -/
theorem checkSrcM_eval [CharZero L] (p : XYMProblem) (ex : List ℕ) (inp : AlgInput)
    (hc : checkSrcM p ex inp = true) (ev : Lvl 0 →+* L) (X : L) (hX : ev (Lvl.x 0) = X) (r θ : ℕ → L)
    (hr : ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) (hd : MDef X r θ p.src.f) :
    (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ mergeM p.n ex =
        ev (Frac.ofP (curveTM p ex)) ∧
      p.src.f.eval X r θ = (∑ j ∈ Finset.range inp.num.length, ev (Frac.ofP (inp.num.getD j 0)) *
        (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ j) /
        ev (Frac.ofP inp.den) := by
  sorry

end Statements

end Risch.C7b
