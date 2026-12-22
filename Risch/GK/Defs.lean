import Risch.AlgC.M2.RB.Answer
import Risch.GC.C6c5.Defs
import Risch.Fac.Instances
import Risch.AlgC.F2.Deliver

/-!
# ADR 0065 field-generic class C, stage 1: the spec over `K₀` (D-K0) and the base-field interface (D-K1)

Definitions verbatim from the signed draft v1 (`~/scratch/adr65/s1/Draft.v1.lean`, ADR 0065 §28.49, signed off
2026-12-21): the class C specification generic in the constant field `K₀` (`AlgInputK`, `Valid`, `SCK`, the answer
types, the realization `AlgRealK`, `Holds`, `meaningK`, `CompleteOn2K`), the conversions from and to the signed ℚ
types (`toK`, `ofKE`, `ofKA`, `ofK`, `toKR`), and `ClassCBase` with its instances at `ℚ` and `NF P`.
-/

set_option autoImplicit false
open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt
open scoped Differential

namespace Risch.AlgCK

universe u
variable (K₀ : Type) [Field K₀]

structure AlgInputK where
  C : Curve K₀
  num : List (Poly K₀)
  den : Poly K₀

variable {K₀}
def AlgInputK.Valid (inp : AlgInputK K₀) : Prop :=
  inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0
def SCK (inp : AlgInputK K₀) : Prop := inp.Valid ∧ AbsIrr inp.C

variable (K₀)
structure AEltK where
  num : List (List (Poly K₀))
  den : List (Poly K₀)
structure AlgAntider2K where
  v : AEltK K₀
  blocks : List (Poly K₀ × List (Poly K₀ × AEltK K₀))
inductive AlgResult2K (inp : AlgInputK K₀) where
  | integral (a : AlgAntider2K K₀)
  | notElementary
  | refused (why : AlgRefuse)
variable {K₀}

structure AlgRealK (inp : AlgInputK K₀) (Ck L : Type u) [Field Ck] [Field L] [Differential L]
    [Algebra K₀ L] [Algebra Ck L] [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K₀ L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤

section Meaning
variable {inp : AlgInputK K₀} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K₀ Ck] [Field L]
  [Differential L] [Algebra K₀ L] [Algebra Ck L] [CharZero L]

noncomputable def AlgRealK.vx (R : AlgRealK inp Ck L) (p : Poly K₀) : L :=
  (CPolynomial.toPoly p).eval₂ (algebraMap K₀ L) R.x
noncomputable def AlgRealK.gVal (R : AlgRealK inp Ck L) : L :=
  (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den
noncomputable def cvalK (ρ : Ck) (c : Poly K₀) : Ck := (CPolynomial.toPoly c).eval₂ (algebraMap K₀ Ck) ρ
noncomputable def AlgRealK.kx (R : AlgRealK inp Ck L) (ρ : Ck) (a : List (Poly K₀)) : L :=
  ∑ j ∈ Finset.range a.length, algebraMap Ck L (cvalK ρ (a.getD j 0)) * R.x ^ j
noncomputable def AlgRealK.eval (R : AlgRealK inp Ck L) (ρ : Ck) (e : AEltK K₀) : L :=
  (∑ i ∈ Finset.range e.num.length, R.kx ρ (e.num.getD i []) * R.y ^ i) / R.kx ρ e.den
open Classical in
noncomputable def rootsZK (Ck : Type u) [Field Ck] [Algebra K₀ Ck] (R : Poly K₀) : Finset Ck :=
  ((CPolynomial.toPoly R).map (algebraMap K₀ Ck)).roots.toFinset
noncomputable def blockValK (R : AlgRealK inp Ck L) (b : Poly K₀ × List (Poly K₀ × AEltK K₀)) : L :=
  ∑ ρ ∈ rootsZK Ck b.1,
    (b.2.map fun cu => algebraMap Ck L (cvalK ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum
def AlgResult2K.Holds (R : AlgRealK inp Ck L) : AlgResult2K K₀ inp → Prop
  | .integral a =>
      (∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZK Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockValK R)).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True
end Meaning

def meaningK (S : AlgInputK K₀ → Prop) (inp : AlgInputK K₀) : AlgRefuse → Prop
  | .invalidCurve => inp.C.Valid = false
  | .reducible => ¬ Irreducible inp.C.toPolyK
  | .zeroDenominator => inp.den = 0
  | .outOfScope => ¬ S inp

variable (K₀)
structure CompleteOn2K (S : AlgInputK K₀ → Prop) (run : (inp : AlgInputK K₀) → AlgResult2K K₀ inp) : Prop where
  sound : ∀ (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K₀ Ck] [Field L]
    [Differential L] [Algebra K₀ L] [Algebra Ck L] [IsScalarTower K₀ Ck L] [CharZero L]
    (R : AlgRealK inp Ck L), (run inp).Holds R
  total : ∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why
  refused_of_invalid : ∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why
  refused_meaning : ∀ inp why, run inp = .refused why → meaningK S inp why
variable {K₀}

/-! ## The instance at `ℚ` -/

def toK (inp : AlgInput) : AlgInputK ℚ := ⟨inp.C, inp.num, inp.den⟩
def ofKE (e : AEltK ℚ) : AElt := ⟨e.num, e.den⟩
def ofKA (a : AlgAntider2K ℚ) : AlgAntider2 := ⟨ofKE a.v, a.blocks.map fun b => (b.1, b.2.map fun cu => (cu.1, ofKE cu.2))⟩
def ofK {inp : AlgInput} : AlgResult2K ℚ (toK inp) → AlgResult2 inp
  | .integral a => .integral (ofKA a)
  | .notElementary => .notElementary
  | .refused w => .refused w

def toKR {inp : AlgInput} {Ck L : Type u} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] (R : AlgReal inp Ck L) : AlgRealK (toK inp) Ck L :=
  ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩


/-! ## Stage 1: the base-field interface (D-K1) -/

/-- **D-K1 (v0.1, after O1/O5). What class C needs of its constant field `K₀`.** A factorization service over
`K₀` (F2's `FactorSystem`; irreducibility certificates come from it, B-S3) and an embedding of `K₀` into an absolute
number field `NF B`. Everything else is derived, as the ℚ run already does it over `ℚ ⊂ NF Qi`: residue fields
`NF B[z]/(q)` are flattened by C6a-1's checked `flattenNF` (C6c-5-D's `embOf`), and their degree-one primes are
`degOnePrimeNF` of the flattened field, pulled back by C6c-4's `comapSys`. Instances: `ℚ` (`B = Qi`, the cast, as
C6c-5 today) and `NF P` (`B = P`, the identity). Real places for readings are not here (supplied separately as checked
witnesses; ADR 0068 / analytic). -/
class ClassCBase (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  fs : Risch.AlgC.FactorSystem K₀
  B : CompPoly.Extension.ExtensionParams ℚ
  irrB : Fact (Irreducible B.poly)
  emb : K₀ →+* Risch.NumField.NF B

/-! ## The two instances (D-K1) -/

instance : ClassCBase ℚ := ⟨Risch.AlgC.factorSystemQ, Risch.GC.C6c.D5.Qi, inferInstance, algebraMap ℚ _⟩
instance {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] : ClassCBase (Risch.NumField.NF P) :=
  ⟨Risch.AlgC.F2.factorSystemNF P, P, inferInstance, RingHom.id _⟩


end Risch.AlgCK
