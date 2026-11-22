import Risch.GC.Defs
import Risch.NumField.Field
import Risch.DifferentialAlgebra.Elementary

/-!
# ADR 0052 A: the target theorem, as a specification on runs (signed off 2026-11-21)

A-D1–A-D6 and A-S4, verbatim from ADR 0052 Appendix A (draft v3). A-S1–A-S3 are proved with the
headline (W8 of the scoping report), not in F1.
-/

universe u

namespace Risch.AlgC

open CompPoly Risch.GC Risch.NumField
open scoped Differential

/-! ## A. The target theorem -/

/-- **A-D1. The input:** the curve and the integrand, no witness (rule 9c). -/
structure AlgInput where
  C : Curve
  num : List PQ
  den : PQ
deriving Inhabited

/-- **A-D1. Valid input:** a curve (`n ≥ 2`, `n` lower coefficients), `f` irreducible over `ℚ(x)`,
a nonzero denominator. Absolute irreducibility is **not** required (decision (1)). -/
def AlgInput.Valid (inp : AlgInput) : Prop :=
  inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0

/-- **A-D2. Elements of `k(x, y)` over a constant field `k = ℚ[z]/(μ)`:** `Σᵢ numᵢ yⁱ / den`,
each coefficient a polynomial in `x` whose coefficients are polynomials in `z` (read mod `μ`). -/
structure AElt where
  num : List (List PQ)
  den : List PQ
deriving Inhabited

/-- **A-D2. An antiderivative** `v + Σ cᵢ log uᵢ` over `ℚ[z]/(μ)` (Trager: `μ` from the residues'
splitting field, decision (2)). The meaning (A-D5) requires `μ` monic irreducible over `ℚ`
(review M-1, stated semantically since v3, re-review L-1): the constant field is the explicit
`ℚ[z]/(μ)`. No certificate field: a computable run finds `μ`'s irreducibility through
`IrrCertSystem ℚ` (decision 5), and the answer type depends on no implementation. -/
structure AlgAntider where
  μ : PQ
  v : AElt
  logs : List (PQ × AElt)
deriving Inhabited

/-- **A-D3. Why a run refused.** Each reason has a meaning (`AlgRefuse.Meaning`) that
`CompleteOn` requires to be true of the input (review L-2). -/
inductive AlgRefuse where
  | invalidCurve
  | reducible
  | zeroDenominator
  | outOfScope
deriving DecidableEq, Repr, Inhabited

/-- **A-D3. What a refusal reason claims about the input**, for a run complete on the scope `S`
(no realization needed): an invalid curve, `f` reducible over `ℚ(x)`, a zero denominator, or
(`outOfScope`) an input **outside `S`** (re-review H-1: with v2's `Valid` here, every complete
run decided irreducibility over `ℚ(x)` on all inputs, for every `S`). At `S = fun _ => True`,
`.outOfScope` is never true: the final run decides `Valid` everywhere. -/
def AlgRefuse.Meaning (S : AlgInput → Prop) (inp : AlgInput) : AlgRefuse → Prop
  | .invalidCurve => inp.C.Valid = false
  | .reducible => ¬ Irreducible inp.C.toPolyK
  | .zeroDenominator => inp.den = 0
  | .outOfScope => ¬ S inp

/-- **A-D3. Answers.** `notElementary` carries no data the meaning reads (provenance only). -/
inductive AlgResult (inp : AlgInput) where
  | integral (a : AlgAntider)
  | notElementary
  | refused (why : AlgRefuse)
deriving Inhabited

/-- **A-D4. A realization** of the curve over the constants `Ck`: `x′ = 1`, `f(x, y) = 0`, the
constants are exactly `Ck`, `L = Ck(x, y)`. No degree field: when `f` is not absolutely
irreducible, `y` is a root of one component (decision (1)). -/
structure AlgReal (inp : AlgInput) (Ck L : Type u) [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `p(x)` in `L`. -/
noncomputable def AlgReal.vx (R : AlgReal inp Ck L) (p : PQ) : L :=
  (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) R.x

/-- The integrand's value `(Σ numᵢ(x) yⁱ)/den(x)`. -/
noncomputable def AlgReal.gVal (R : AlgReal inp Ck L) : L :=
  (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den

/-- A constant `c(z) ∈ ℚ[z]` at `z = ρ`. -/
noncomputable def cval (ρ : Ck) (c : PQ) : Ck := (CPolynomial.toPoly c).eval₂ (algebraMap ℚ Ck) ρ

/-- A polynomial in `x` with coefficients in `ℚ[z]`, at `z = ρ`, in `L`. -/
noncomputable def AlgReal.kx (R : AlgReal inp Ck L) (ρ : Ck) (a : List PQ) : L :=
  ∑ j ∈ Finset.range a.length, algebraMap Ck L (cval ρ (a.getD j 0)) * R.x ^ j

/-- An `AElt` at `z = ρ`, in `L`. -/
noncomputable def AlgReal.eval (R : AlgReal inp Ck L) (ρ : Ck) (e : AElt) : L :=
  (∑ i ∈ Finset.range e.num.length, R.kx ρ (e.num.getD i []) * R.y ^ i) / R.kx ρ e.den

/-- **A-D5. What an answer means.** `integral`: `μ` is monic and irreducible over `ℚ` (review
M-1; semantic since v3, re-review L-1), and for some root `ρ` of `μ` in `Ck` the denominators of `v` and of
every `uᵢ` are nonzero at `z = ρ` (review L-1), every `uᵢ ≠ 0`, and the integrand is
`(v)′ + Σ cᵢ (uᵢ)′/uᵢ` at `z = ρ`. `notElementary`: no elementary integral, new constants
allowed. Refusals claim nothing here; their reasons' meaning is `CompleteOn.refused_meaning`. -/
def AlgResult.Holds (R : AlgReal inp Ck L) : AlgResult inp → Prop
  | .integral a => (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) ∧
      ∃ ρ : Ck, cval ρ a.μ = 0 ∧
      R.kx ρ a.v.den ≠ 0 ∧ (∀ cu ∈ a.logs, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval ρ a.v)′ +
        (a.logs.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-- **A-D6. The specification** (decision (3): totality is semantic; runtime is unbounded).
`CompleteOn S run`: sound in every realization; never refuses a valid input in scope `S`; refuses
every invalid input; every refusal's reason is true of the input for the scope `S` (review L-2,
re-review H-1).

**Sign-off rules (ADR 0052 R1–R2; review M-2, M-3; re-review M-1, M-2, L-2).** `CompleteOn` alone
does not make a run a decision procedure: the empty scope, a scope defined through the run or
disjoint from `Valid`, and a noncomputable run answering by choice all satisfy it (Appendix B).
So every milestone's statement, and the headline, are `CompleteOn S run` for
(R1) a scope `S` that is a predicate on the input alone, never referring to a run, producer or
oracle, and containing valid inputs that the run answers (the statement check exhibits them), and
(R2) a specific **computable** `def run`: no declaration in `Risch/` carries `@[implemented_by]`
or `@[extern]` (a pre-flight scan; speed-ups only by `@[csimp]`), and the statement check
`#guard`s the run on valid in-scope inputs with non-refused answers, an `integral` and a
`notElementary` wherever the scope has them (Lean refuses `#guard`/`#eval` on a `noncomputable`
def). R2 covers every interface instance the run uses: a computable `def`, `#guard`ed through
the interface on real inputs. -/
structure CompleteOn (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) : Prop where
  sound : ∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (run inp).Holds R
  total : ∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why
  refused_of_invalid : ∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why
  refused_meaning : ∀ inp why, run inp = .refused why → why.Meaning S inp

/-- **A-S4 (the answer's constant field is explicit; review M-1).** In an `integral` answer that
holds, `μ` is monic and irreducible over `ℚ`: the constants are `ℚ[z]/(μ)`, a number field.
Immediate since v3 (re-review L-1). -/
theorem holds_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider)
    (h : (AlgResult.integral a : AlgResult inp).Holds R) :
    (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) :=
  ⟨h.1, h.2.1⟩

end Risch.AlgC
