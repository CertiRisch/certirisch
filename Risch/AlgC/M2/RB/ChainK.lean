import Risch.AlgC.M2.RB.ResFactors
import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M1.Real
import Risch.GC.K.BaseChange
import Risch.GC.K.Place
import Risch.NumField.FieldDefs

/-!
# ADR 0058 part B, B3: M2-D9a `resField`, M2-D19 `embRK`, M2-D20 `DOverK` (signed texts)

The draft's proof obligations (`sorry` in Appendix A) are discharged here: `2 ≤ deg(z² + 1)`;
`x ↦ R.x` lifts to `K(x)` through `τ` because `R.x` is transcendental over the constants
(`AlgReal.aeval_x_ne_zero_Ck`, `x′ = 1`); and `R.y` is a root of the base-changed curve's polynomial
(`R.curve` mapped).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

lemma two_le_natDegree_sq_add_one : 2 ≤ (pX ^ 2 + 1 : PQ).natDegree := by
  rw [CPolynomial.natDegree_toPoly]
  have : CPolynomial.toPoly (pX ^ 2 + 1 : PQ) = (X : ℚ[X]) ^ 2 + 1 := by
    simp [pX, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.toPoly_one]
  rw [this, show (1 : ℚ[X]) = Polynomial.C 1 from rfl, natDegree_X_pow_add_C]

/-- **M2-D9a (new; M-5: `Kᵢ` fixed from `inp`).** The parameters of `Kᵢ = ℚ[z]/(Rᵢ)`, `Rᵢ` the
`i`-th residue factor (`resFactors inp`), for `deg Rᵢ ≥ 2`; `ℚ[z]/(z² + 1)` otherwise (never read:
a linear factor's map is `0`, M2-S12c, so it takes no divisor). -/
def resField (inp : AlgInput) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactors inp).getD i 0).natDegree then nfParams ((resFactors inp).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one

section Chain

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `x ↦ R.x` through `τ` sends nonzero polynomials to nonzero values. -/
lemma eval₂_x_ne_zero (K : Type) [Field K] (R : AlgReal inp Ck L) (τ : K →+* Ck) {p : K[X]} (hp : p ≠ 0) :
    p.eval₂ ((algebraMap Ck L).comp τ) R.x ≠ 0 := by
  have h := R.aeval_x_ne_zero_Ck (p := p.map τ) ((Polynomial.map_ne_zero_iff τ.injective).2 hp)
  rwa [aeval_def, eval₂_map] at h

/-- The base-changed curve's polynomial vanishes at `R.y` (through `x ↦ R.x`, `τ`). -/
lemma eval₂_y_baseChange (K : Type) [Field K] [DecidableEq K] [CharZero K] (R : AlgReal inp Ck L) (τ : K →+* Ck) :
    (inp.C.baseChange K).toPoly.eval₂ (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x) R.y = 0 := by
  rw [Risch.GC.toPoly_baseChange, eval₂_map]
  convert R.curve using 2
  ext q
  · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, coe_eval₂RingHom, eval₂_map, eval₂_C]
    exact (RingHom.ext_rat ((algebraMap Ck L).comp (τ.comp (Rat.castHom K))) (algebraMap ℚ L)) ▸ rfl
  · simp

/-- **M2-D19 (new). The embedding over `K`** of a realization, through `τ : K →+* Ck`
(`x ↦ R.x`, `y ↦ R.y`, `c ↦ τ c`): M1-D21 `embR` over `K`. -/
noncomputable def embRK (K : Type) [Field K] [DecidableEq K] [CharZero K]
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)] (R : AlgReal inp Ck L) (τ : K →+* Ck) :
    FF (inp.C.baseChange K) →+* L :=
  AdjoinRoot.lift
    (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
      (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ (nonZeroDivisors.ne_zero hp))))
    R.y (by
      rw [Curve.toPolyK, eval₂_map]
      have hc : (RatFunc.liftRingHom (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
          (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ
            (nonZeroDivisors.ne_zero hp)))).comp (algebraMap K[X] (RatFunc K)) =
            Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x := by
        refine RingHom.ext fun q => ?_
        have := RatFunc.liftRingHom_apply_div (Polynomial.eval₂RingHom ((algebraMap Ck L).comp τ) R.x)
          (fun _ hp => mem_nonZeroDivisors_of_ne_zero (eval₂_x_ne_zero K R τ
            (nonZeroDivisors.ne_zero hp))) q 1
        rw [map_one, div_one, map_one, div_one] at this
        exact this
      rw [hc]
      exact eval₂_y_baseChange K R τ)

/-- **M2-D20 (new). `p` lies over the `K`-place `Q` via `τ`, index `e`** (M1's `DOver` over `K`). -/
def DOverK (K : Type) [Field K] [DecidableEq K] [CharZero K]
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)] (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF (inp.C.baseChange K)) (j : ℤ), a ≠ 0 →
    Risch.GC.K.Place.val (inp.C.baseChange K) Q a = WithZero.exp (-j) →
    (p.φ (embRK K R τ a)).order = (e : ℤ) * j

end Chain

end Risch.AlgC.M2
