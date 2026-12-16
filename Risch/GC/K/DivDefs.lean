import Risch.GC.K.Fibre
import Risch.GC.K.Sep

/-!
# K0-2b: divisors over `Kc`, the Mathlib side (ADR 0057 A.6; ADR 0029 G3-D1–D11, G4-D12)

Generic copies of `Risch/GC/Div/Defs.lean`'s Mathlib-side definitions (places, divisors, `L(D)`,
principal divisors, `PlaceIs`, `wdivFun`, the certified basis), over `Kc` with the witnesses of
`Risch.GC.K`. The computable side is `Risch/GC/Generic.lean`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open CompPoly IsDedekindDomain

section Divisors

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

instance factAtInf : Fact (Irreducible C.atInf.toPolyK) := ⟨irreducible_atInf C⟩

instance instFractionOC : IsFractionRing (OC C) (FF C) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (FF C)

/-- **G3-D1.** S5's isomorphism `FF C ≃ FF C.atInf` (`x ↦ 1/t`, `y ↦ w/t^E`), fixed. It is unique
(`phiInf_unique`): a ring hom out of `FF C` is determined by the images of `x` and `y`. -/
noncomputable def phiInf : FF C ≃+* FF C.atInf := Classical.choose (atInf_equiv_any C)

/-- **G3-D2.** The places of `FF C`: the height-one primes of `OC C` (finite places) and those of
`OC C.atInf` over `t = 0` (infinite places). -/
def InfPlace : Type :=
  {w : HeightOneSpectrum (OC C.atInf) //
    algebraMap (Polynomial K) (OC C.atInf) Polynomial.X ∈ w.asIdeal}

abbrev Place : Type := HeightOneSpectrum (OC C) ⊕ InfPlace C

/-- **G3-D2.** The valuation of `z` at a place (Mathlib's `HeightOneSpectrum.valuation`;
`v(z) = exp (-ord z)`); at an infinite place, through `phiInf`. -/
noncomputable def Place.val : Place C → FF C → WithZero (Multiplicative ℤ)
  | .inl v, z => v.valuation (FF C) z
  | .inr w, z => w.1.valuation (FF C.atInf) (phiInf C z)

/-- **G3-D3.** Divisors: finitely supported functions on the places. -/
abbrev Divisor : Type := Place C →₀ ℤ

/-- **G3-D4.** The Riemann–Roch space `L(D) = {z : ord_p z ≥ -D(p) for every place p}` (`0 ∈ L(D)`). -/
def LSpace (D : Divisor C) : Set (FF C) := {z | ∀ p, Place.val C p z ≤ WithZero.exp (D p)}

/-- **G3-D5.** `D = E + (a)`: `a ≠ 0` and `ord_p a = D(p) - E(p)` at every place. -/
def PrincipalRel (D E : Divisor C) (a : FF C) : Prop :=
  a ≠ 0 ∧ ∀ p, Place.val C p a = WithZero.exp (E p - D p)

/-- **G3-D6.** A place of degree 1: its residue field is `K`. -/
def Place.IsRational : Place C → Prop
  | .inl v => ∀ z : OC C, ∃ q : K, z - algebraMap (Polynomial K) (OC C) (Polynomial.C q) ∈ v.asIdeal
  | .inr w => ∀ z : OC C.atInf, ∃ q : K,
      z - algebraMap (Polynomial K) (OC C.atInf) (Polynomial.C q) ∈ w.1.asIdeal

/-- **G3-D7.** Hess Def. 8.1 (p.437): `D` is maximally reduced along `A`: `D ≥ 0` and `L(D - A) = 0`.
Hess asks `dim(D − rA) = 0` for all `r ≥ 1`; that is equivalent, as `A ≥ 0` gives
`L(D − rA) ⊆ L(D − A)` (v2, review L-4). -/
def IsReducedAlong (A : Place C) (D : Divisor C) : Prop :=
  0 ≤ D ∧ LSpace C (D - Finsupp.single A 1) = {0}

end Divisors

section Witnessed

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- **G3-D8.** `P` is the place of the witness `w`: some expansion with `w`'s data (S6) has
valuation `P` (S7). By S8/S9 each checked witness has exactly one such `P`. -/
def PlaceIs (w : (PlaceWK K W)) (P : Ideal (OC C)) : Prop :=
  ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
    IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P

open Classical in
/-- **G3-D9.** The divisor a witnessed divisor denotes: at a place, the multiplicity of the listed
witness that it is (`PlaceIs`), and `0` at places not listed. -/
noncomputable def wdivFun (s : (WSuppK K W)) (m : Mults) : Place C → ℤ
  | .inl v => (((s.fins.zip m.fin).flatMap fun fm => fm.1.places.zip fm.2).map
      fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum
  | .inr w => ((s.inf.places.zip m.inf).map
      fun wk => if PlaceIs C.atInf wk.1 w.1.asIdeal then wk.2 else 0).sum

end Witnessed

section Basis

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- The certified elements `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ`. -/
noncomputable def vElem (B : OrderBasis K) (s : (WSuppK K W)) (lc : LCert K) (j : ℕ) : FF C :=
  vecL B C (colN lc.N C.n j) /
    algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.dexp))

/-- The index set `{(j, i) : j < n, 0 ≤ i ≤ dⱼ}`. -/
abbrev LIdx (lc : LCert K) : Type := Σ j : Fin C.n, Fin (lc.d.getD j 0 + 1).toNat

/-- **G3-D11.** The certified basis `{xⁱ vⱼ : 0 ≤ i ≤ dⱼ}` (Hess Thm 5.1). -/
noncomputable def basisL (B : OrderBasis K) (s : (WSuppK K W)) (lc : LCert K) : LIdx C lc → FF C :=
  fun ji => xF C ^ (ji.2 : ℕ) * vElem C B s lc ji.1

end Basis

section AElem

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]

/-- The element `a = δₐ⁻¹ Σ uₖ bₖ` of a principal-divisor certificate. -/
noncomputable def aElem (B : OrderBasis K) (s : (WSuppK K W)) (pc : PCert K) : FF C :=
  vecL B C pc.u / algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))

end AElem

end Risch.GC.K
