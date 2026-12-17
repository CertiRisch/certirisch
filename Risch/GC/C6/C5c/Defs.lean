import Risch.GC.C5c.Defs
import Risch.GC.C6.Prime
import Risch.GC.C6.C5b.Defs

/-!
# ADR 0065 C6-7c: the reduced curve and the reduction of divisors over `K` (definitions; §24.2, signed off §24.7)

C5c-D1/D4 with `ℚ ↦ K` at a degree-one prime `R : DegOnePrime K`, text-identical to the frozen draft
(`~/scratch/adr65/c67c/draft-v1-frozen/Draft.lean`, sha256 `6a62c70c…`), except that the lattice is the
`S[x]`-lattice (`IntK`) in place of the `ℤ[x]`-lattice (D-C67c-1).
-/

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.C5c Risch.GC.C5b.OverK IsDedekindDomain Polynomial Classical
open Risch.GC.K (DegOnePrime pIntK leftInvPK)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K]

section Defs

variable [CharZero K] (R : DegOnePrime K) [Fact R.p.Prime]

/-- **C6-7c-D1.** The reduced curve over `𝔽̄_p` (`default` when `C` is not `R`-integral). -/
noncomputable def redCurveK (C : Curve K) : Curve (Kbar R.p) :=
  match Risch.GC.C6.redCK R C with
  | some C' => CM.mapC (algebraMap (ZMod R.p) (Kbar R.p)) C'
  | none => default

/-- **C6-7c-D1.** The reduced basis over `𝔽̄_p`. -/
noncomputable def redBasisK (B : OrderBasis K) : OrderBasis (Kbar R.p) :=
  match Risch.GC.C6.redBK R B with
  | some B' => CM.mapB (algebraMap (ZMod R.p) (Kbar R.p)) B'
  | none => default

/-- The coefficientwise reduction of a polynomial over `K`, into `𝔽̄_p[x]` (by `R.res`). -/
noncomputable def resKbar (r : K[X]) : (Kbar R.p)[X] :=
  ∑ i ∈ Finset.range (r.natDegree + 1), Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res (r.coeff i))) * X ^ i

/-- Coefficient vectors over `S = {a | R.isInt a}`. -/
def IntK {n : ℕ} (c : Fin n → K[X]) : Prop := ∀ i k, R.isInt ((c i).coeff k) = true

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

local notation "Cb" => redCurveK R C

/-- An element of the `K[x]`-span `⊕ K[x]·bᵢ` (the lattice is cut out by `IntK`). -/
noncomputable def latQK (c : Fin C.n → K[X]) : FF C := ∑ i, algebraMap K[X] (FF C) (c i) * B.elemR C i

noncomputable def latKK (c : Fin C.n → K[X]) : FF Cb :=
  ∑ i : Fin C.n, if h : (i : ℕ) < (Cb).n then
    algebraMap (Kbar R.p)[X] (FF Cb) (resKbar R (c i)) * (redBasisK R B).elemR Cb ⟨i, h⟩ else 0

noncomputable def latQKi (c : Fin C.atInf.n → K[X]) : FF C.atInf :=
  ∑ i, algebraMap K[X] (FF C.atInf) (c i) * Bi.elemR C.atInf i

noncomputable def latKKi (c : Fin C.atInf.n → K[X]) : FF (Cb).atInf :=
  ∑ i : Fin C.atInf.n, if h : (i : ℕ) < (Cb).atInf.n then
    algebraMap (Kbar R.p)[X] (FF (Cb).atInf) (resKbar R (c i)) * (redBasisK R Bi).elemR (Cb).atInf ⟨i, h⟩ else 0

/-- **C6-7c-D4 (affine chart).** -/
noncomputable def redIdealK (P : Risch.GC.K.Place C) : Ideal (Risch.GC.K.OC Cb) :=
  Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P (latQK C B c) < 1 ∧ (u : FF Cb) = latKK R C B c}

/-- **C6-7c-D4 (chart at infinity).** -/
noncomputable def redIdealInfK (P : Risch.GC.K.Place C) : Ideal (Risch.GC.K.OC (Cb).atInf) :=
  Ideal.span {u | ∃ c, IntK R c ∧ Risch.GC.K.Place.val C P ((Risch.GC.K.phiInf C).symm (latQKi C Bi c)) < 1 ∧
    (u : FF (Cb).atInf) = latKKi R C Bi c}

/-- **C6-7c-D4.** -/
noncomputable def redPlaceK (P : Risch.GC.K.Place C) : Risch.GC.K.Divisor Cb :=
  match P with
  | .inl v => factorsFin Cb (redIdealK R C B (.inl v)) +
      if algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X ∈ v.asIdeal then 0
      else factorsInf Cb (redIdealInfK R C Bi (.inl v))
  | .inr w => factorsInf Cb (redIdealInfK R C Bi (.inr w))

/-- **C6-7c-D4.** -/
noncomputable def redDivK (E : Risch.GC.K.Divisor C) : Risch.GC.K.Divisor Cb := E.sum fun P m => m • redPlaceK R C B Bi P

end Defs

end Risch.GC.C5c.OverK
