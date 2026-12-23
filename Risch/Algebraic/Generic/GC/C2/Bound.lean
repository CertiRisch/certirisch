import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.KummerDedekind
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Trace.Basic
import Risch.AlgC.Spec
import Risch.Certificate.Checker
import Risch.Const.Quadratic
import Risch.DifferentialAlgebra.Elementary
import Risch.GC.Defs
import Risch.GC.Div.Band
import Risch.GC.Div.Bridge
import Risch.GC.Div.Data
import Risch.GC.Div.G3b
import Risch.GC.Div.G4a
import Risch.GC.Div.G4b
import Risch.GC.Div.G4c
import Risch.GC.Div.InfBand
import Risch.GC.Div.InfLocal
import Risch.GC.Generic
import Risch.GC.K.Bridge
import Risch.GC.K.DivDefs
import Risch.GC.K.Expansion
import Risch.GC.K.G4a
import Risch.GC.K.G4b
import Risch.GC.K.Ideal
import Risch.GC.K.InfLocal
import Risch.GC.K.Maximal
import Risch.GC.K.OrderGlue
import Risch.GC.K.Place
import Risch.GC.K.PrinComplete
import Risch.GC.K.PrinCompleteG5
import Risch.GC.K.RepExt
import Risch.GC.K.Series
import Risch.GC.K.Valuation
import Risch.GC.Places.Expansion
import Risch.GC.Places.Hensel
import Risch.GC.Places.Ideal
import Risch.GC.Places.Valuation
import Risch.JacK.DistRoots
import Risch.JacK.EvAt
import Risch.JacK.F8Spec
import Risch.JacK.Hensel
import Risch.JacK.LamPow
import Risch.JacK.LocalT6
import Risch.JacK.NewtonPoly
import Risch.JacK.RedPoly
import Risch.JacK.ResAlgClosed
import Risch.JacK.Residue
import Risch.JacK.Unram
import Risch.JacK.UnramPair
import Risch.Lint.DroppedHyp
import Risch.Monomial.Converse
import Risch.Monomial.ElemExtend
import Risch.NonVac.Algebraic
import Risch.Rational.Derivation
import Risch.Rational.Hermite
import Risch.Rational.HermiteReduce
import Risch.Rational.LogPart
import Risch.Rational.LogResultant
import Risch.Rational.RothsteinTrager
import Risch.Run.RootSum
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.MapDeriv
import Risch.Tower.Model
import Risch.Tower.ModelOver
import Risch.Tower.Realization
import Risch.Tower.Regular
import Risch.Tower.Uniqueness

/-!
# Generic declarations from `Bound`

The declarations of `Risch.GC.C2.Bound` (ADR 0065 C2, transport item 5: the precision bound) that do not depend on
ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here so that the generic
layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option linter.unusedSectionVars false
namespace Risch.GC.C2
open Risch.GC Risch.GC.K CompPoly Polynomial
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Divide by `π` while it divides, at most `f` times. -/
def vpiAux (π : Poly K) : ℕ → Poly K → ℕ
  | 0, _ => 0
  | f + 1, q => if q ≠ 0 ∧ q % π = 0 then vpiAux π f (q / π) + 1 else 0

/-- **`v_π(P)`**: how many times `π` divides `P` (ADR 0065 amendment F, F1). -/
def vpi (π P : Poly K) : ℕ := vpiAux π (P.natDegree + 1) P

end Risch.GC.C2

set_option linter.unusedSectionVars false
namespace Risch.GC.C2
open Risch.GC Risch.GC.K CompPoly Polynomial
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
lemma toPoly_mod_eq_zero_iff {q π : Poly K} (hπ : π ≠ 0) : q % π = 0 ↔ tp π ∣ tp q := by
  have hlc : π.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]
    exact Polynomial.leadingCoeff_ne_zero.2 (fun h => hπ (CPolynomial.toPoly_injective
      (by rw [h, CPolynomial.toPoly_zero])))
  rw [← EuclideanDomain.mod_eq_zero]
  constructor
  · intro h
    have h2 := congrArg tp h
    rw [show q % π = q.mod π from rfl, CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.toPoly_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hlc)
  · intro h
    apply CPolynomial.toPoly_injective
    rw [show q % π = q.mod π from rfl, CPolynomial.mod_toPoly_eq_smul_mod, CPolynomial.toPoly_zero, h, smul_zero]

omit [CharZero K] in
lemma vpiAux_spec {π : Poly K} (hπ : 0 < (tp π).natDegree) :
    ∀ (f : ℕ) (q : Poly K), q ≠ 0 → (tp q).natDegree < f →
      ∃ R : K[X], tp q = tp π ^ vpiAux π f q * R ∧ ¬ tp π ∣ R := by
  have hπ0 : π ≠ 0 := by
    rintro rfl; rw [CPolynomial.toPoly_zero, Polynomial.natDegree_zero] at hπ; exact lt_irrefl _ hπ
  have hπ0' : tp π ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hπ; exact lt_irrefl _ hπ
  intro f
  induction f with
  | zero => intro q _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro q hq hdeg
    by_cases hd : q % π = 0
    · have hdvd := (toPoly_mod_eq_zero_iff hπ0).1 hd
      have hq' : q / π ≠ 0 := by
        intro h0
        have := congrArg tp h0
        rw [show q / π = q.div π from rfl, CPolynomial.div_toPoly_eq_div, CPolynomial.toPoly_zero] at this
        have hq0 : tp q ≠ 0 := fun h => hq (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
        rw [← EuclideanDomain.mul_div_cancel' hπ0' hdvd, this, mul_zero] at hq0
        exact hq0 rfl
      have htq : tp (q / π) = tp q / tp π := by
        rw [show q / π = q.div π from rfl, CPolynomial.div_toPoly_eq_div]
      have hmul : tp q = tp π * tp (q / π) := by rw [htq, EuclideanDomain.mul_div_cancel' hπ0' hdvd]
      have hq'0 : tp (q / π) ≠ 0 := fun h => hq' (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
      have hdeg' : (tp (q / π)).natDegree < f := by
        have := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul hπ0' hq'0] at this
        omega
      obtain ⟨R, hR, hnd⟩ := ih (q / π) hq' hdeg'
      refine ⟨R, ?_, hnd⟩
      simp only [vpiAux, ne_eq, hq, not_false_eq_true, hd, and_self, ↓reduceIte]
      rw [hmul, hR, pow_succ]
      ring
    · refine ⟨tp q, ?_, fun h => hd ((toPoly_mod_eq_zero_iff hπ0).2 h)⟩
      simp only [vpiAux, hd, and_false, ↓reduceIte, pow_zero, one_mul]

omit [CharZero K] in
/-- **`vpi_spec`** (F1): `P = π^(vpi π P)·R` with `π ∤ R`. -/
lemma vpi_spec {π P : Poly K} (hπ : 0 < (tp π).natDegree) (hP : P ≠ 0) :
    ∃ R : K[X], tp P = tp π ^ vpi π P * R ∧ ¬ tp π ∣ R :=
  vpiAux_spec hπ _ P hP (by rw [CPolynomial.natDegree_toPoly]; omega)

end Risch.GC.C2

set_option linter.unusedSectionVars false
namespace Risch.GC.C2
open Risch.GC Risch.GC.K CompPoly Polynomial
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **`ord p(a + c·tᵉ) = e·m`**, `m` the root multiplicity of `a` in `p` (F2). -/
lemma order_aeval_eq_mult {L : Type} [Field L] [Algebra K L] (a c : L) (hc : c ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (p : K[X]) (hp : p ≠ 0) :
    (Polynomial.aeval (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) p).order =
      ((e * (p.map (algebraMap K L)).rootMultiplicity a : ℕ) : ℕ∞) := by
  set pL := p.map (algebraMap K L)
  have hpL : pL ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hp
  obtain ⟨h, hh, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pL hpL a
  have hha : h.eval a ≠ 0 := fun h0 => hnd (Polynomial.dvd_iff_isRoot.2 h0)
  set m := pL.rootMultiplicity a with hm
  set xs : PowerSeries L := PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e
  have hconv : Polynomial.aeval xs p = Polynomial.aeval xs pL := (Polynomial.aeval_map_algebraMap L xs p).symm
  have hlin : Polynomial.aeval xs (Polynomial.X - Polynomial.C a) = PowerSeries.C c * PowerSeries.X ^ e := by
    simp [xs]
  have hH : PowerSeries.constantCoeff (Polynomial.aeval xs h) = h.eval a := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hx : PowerSeries.constantCoeff xs = a := by simp [xs, show e ≠ 0 by omega]
    have hc' : (PowerSeries.constantCoeff).comp (algebraMap L (PowerSeries L)) = RingHom.id L := by
      ext r; simp
    rw [hc', hx, Polynomial.eval₂_id]
  have hz : ∀ φ : PowerSeries L, PowerSeries.constantCoeff φ ≠ 0 → φ.order = 0 := by
    intro φ hφ
    have := (PowerSeries.order_eq_nat (φ := φ) (n := 0)).2 ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply],
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    exact_mod_cast this
  have hCc : (PowerSeries.C c : PowerSeries L).order = 0 := hz _ (by simpa using hc)
  have hord0 : (Polynomial.aeval xs h).order = 0 := hz _ (by rw [hH]; exact hha)
  rw [hconv, hh, map_mul, map_pow, hlin, PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_mul,
    hCc, zero_add, PowerSeries.order_X_pow, hord0, add_zero]
  push_cast
  ring

end Risch.GC.C2

set_option linter.unusedSectionVars false
namespace Risch.GC.C2
open Risch.GC Risch.GC.K CompPoly Polynomial
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- At a root `a` of an irreducible `π`, `a`'s multiplicity in `P` is at most `vpi π P` (F2). -/
lemma rootMultiplicity_le_vpi {L : Type} [Field L] [Algebra K L] {π : Poly K} (hπ : Irreducible (tp π))
    {a : L} (ha : Polynomial.aeval a (tp π) = 0) {P : Poly K} (hP : P ≠ 0) :
    ((tp P).map (algebraMap K L)).rootMultiplicity a ≤ vpi π P := by
  have hπd : 0 < (tp π).natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hπ)
  obtain ⟨R, hPR, hnd⟩ := vpi_spec hπd hP
  have hcop : IsCoprime (tp π) R := (Irreducible.coprime_iff_not_dvd hπ).2 hnd
  obtain ⟨u, v, huv⟩ := hcop
  have hπa : ((tp π).map (algebraMap K L)).eval a = 0 := by rw [Polynomial.eval_map_algebraMap]; exact ha
  have hRa : (R.map (algebraMap K L)).eval a ≠ 0 := by
    intro h0
    have := congrArg (fun q : K[X] => (q.map (algebraMap K L)).eval a) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, hπa, h0,
      mul_zero, add_zero, Polynomial.map_one, Polynomial.eval_one] at this
    exact zero_ne_one this
  have hsep : ((tp π).map (algebraMap K L)).Separable := (Irreducible.separable hπ).map
  have hπL0 : (tp π).map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hπ.ne_zero
  have hR0 : R.map (algebraMap K L) ≠ 0 := fun h => hRa (by rw [h, Polynomial.eval_zero])
  rw [hPR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ hπL0) hR0), Polynomial.rootMultiplicity_eq_zero hRa, add_zero]
  have hpow : ∀ k : ℕ, (((tp π).map (algebraMap K L)) ^ k).rootMultiplicity a ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hπL0) hπL0)]
      have := Polynomial.rootMultiplicity_le_one_of_separable hsep a
      omega
  exact hpow _

/-- **`ord P(a + c·tᵉ) ≤ vpi π P · e`** at a root `a` of an irreducible `π` (F2; the valuation form of
`order_aeval_le`). -/
lemma order_aeval_le_vpi {L : Type} [Field L] [Algebra K L] (a c : L) (hc : c ≠ 0) (e : ℕ) (he : 1 ≤ e) {π : Poly K}
    (hπ : Irreducible (tp π)) (ha : Polynomial.aeval a (tp π) = 0) (P : Poly K) (hP : tp P ≠ 0) :
    (Polynomial.aeval (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) (tp P)).order ≤
      ((vpi π P * e : ℕ) : ℕ∞) := by
  have hP' : P ≠ 0 := fun h => hP (by rw [h, CPolynomial.toPoly_zero])
  rw [order_aeval_eq_mult a c hc e he _ hP]
  have := rootMultiplicity_le_vpi (L := L) hπ ha hP'
  exact_mod_cast (by nlinarith : e * ((tp P).map (algebraMap K L)).rootMultiplicity a ≤ vpi π P * e)

/-- `vpi π P ≤ deg P` (so the valuation bound is never weaker than the degree bound). -/
lemma vpi_le_natDegree {π P : Poly K} (hπ : 0 < (tp π).natDegree) : vpi π P ≤ (tp P).natDegree := by
  by_cases hP : P = 0
  · subst hP; simp [vpi, vpiAux]
  obtain ⟨R, hR, -⟩ := vpi_spec hπ hP
  have hR0 : R ≠ 0 := by
    rintro rfl; rw [mul_zero] at hR
    exact hP (CPolynomial.toPoly_injective (by rw [hR, CPolynomial.toPoly_zero]))
  have hπ0 : tp π ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hπ; exact lt_irrefl _ hπ
  have := congrArg Polynomial.natDegree hR
  rw [Polynomial.natDegree_mul (pow_ne_zero _ hπ0) hR0, Polynomial.natDegree_pow] at this
  nlinarith

end Risch.GC.C2
