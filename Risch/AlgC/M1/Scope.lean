import Risch.AlgC.Spec
import Risch.G5.Defs
import Risch.GCInt.Family

/-!
# ADR 0054 (milestone 1): the scopes and the service structure

M1-D1–M1-D4 and M1-D2⁰–M1-D3⁰, verbatim from ADR 0054 Appendix A (v3, signed off by the lead,
2026-11-22). Rule R1: every scope is a predicate on the input alone.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain
open scoped Differential

/-! ## The scopes (rule R1: predicates on the input alone) -/

/-- **M1-D1.** `T` squarefree over `ℚ`: `gcd(T, T′) = 1` (CompPoly's normalized gcd). -/
def sqfreeQ (T : PQ) : Bool := (CPolynomial.normXgcd T (CPolynomial.derivative T)).1 == 1

/-- **M1-D1. G5's curves:** `yⁿ = T`, `gcd(n, deg T) = 1`, genus `≥ 1` (`inScope5`; genus `≤ 4`
before ADR 0038 amendment H), `T` squarefree. -/
def superM1 (C : Curve) : Bool :=
  inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false

/-- **M1-D2. Rational residues** (semantic, on the input): in every realization, the residue of
`g dx` at every place (GI2's `DPlace`) is rational. -/
def RationalResidues (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
    p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)

/-- **M1-D3. Milestone 1's scope `S₁`.** -/
def S1 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp

/-- **M1-D2⁰. Residue-free** (semantic, on the input; review M-3): in every realization, every
residue of `g dx` is `0`. -/
def ResidueFree (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L), p.res R.gVal = 0

/-- **M1-D3⁰. The first milestone's scope `S₁⁰`** (review M-3: no F2, no TD-S, no finite places;
decided by `resZero`, M1-S13⁰). -/
def S10 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ ResidueFree inp

/-! ## Services (decision 5): contract, soundness, completeness, a computable producer -/

/-- **M1-D4. A certified service:** a computable producer of witnesses, a checker, soundness for
every witness, and completeness on the service's scope. -/
structure Service (α W : Type) (Scope Claim : α → Prop) where
  produce : α → W
  check : α → W → Bool
  sound : ∀ a w, check a w = true → Claim a
  complete : ∀ a, Scope a → check a (produce a) = true

end Risch.AlgC.M1
