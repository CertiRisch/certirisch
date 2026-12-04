import Risch.AlgC.M3.DescMain3
import Risch.AlgC.M2.RB.ResDivKPt
import Risch.AlgC.M2.BCMap
import Risch.K0.DivToK
import Risch.AlgC.M3.RedModel3

/-!
# ADR 0060 stage S4: `principal_descent3` (M1-S25 on K1)

S3's `principal_descentK_core3` at `K = ℚ` (`τ = algebraMap ℚ Ck`), transported along
`inp.C.baseChange ℚ = inp.C` (`baseChange_rat`): the core's hypotheses and conclusion read the curve only
through a ring hom out of `FF C` (`embRK`, resp. `embR`), which agree on `x` and `y`
(`descent_transport`), and K0's `placeVal_eq`/`PrincipalRel_iff` identify the generic places' valuations
and principal relations with ℚ's. The degree hypothesis `hdeg` is not read (as in M2-S25K's core: the
orders of `u` fix the divisor).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
  IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M3

/-- A ℚ-curve's base change to `ℚ` is itself. -/
theorem baseChange_rat (C : Curve) : C.baseChange ℚ = C := by
  obtain ⟨n, low⟩ := C
  simp only [Curve.baseChange, Curve.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id low]
  refine List.map_congr_left fun q _ => ?_
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_mapRingHom]
  exact Polynomial.map_id

/-- The descent conclusion read through a ring hom `φ` out of `FF C₁`, transported along `C₁ = C₂` to a
ring hom agreeing with it on `x` and `y`. -/
theorem descent_transport {C₁ C₂ : Curve} (h : C₁ = C₂) [Fact (Irreducible C₁.toPolyK)]
    [Fact (Irreducible C₂.toPolyK)] {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    (φ₁ : FF C₁ →+* L) (φ₂ : FF C₂ →+* L)
    (hx : φ₁ (xF C₁) = φ₂ (xF C₂)) (hy : φ₁ (yF C₁) = φ₂ (yF C₂))
    (H : ∀ (D : Risch.GC.K.Divisor C₁) (u : L), u ≠ 0 →
      (∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place C₁) (e : ℕ),
        (1 ≤ e ∧ ∀ (a : FF C₁) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val C₁ Q a = WithZero.exp (-j) →
          (q.φ (φ₁ a)).order = (e : ℤ) * j) → (q.φ u).order = (e : ℤ) * D Q) →
      (∀ q : DPlace Ck L, (∀ a : FF C₁, a ≠ 0 → (q.φ (φ₁ a)).order = 0) → (q.φ u).order = 0) →
      ∃ a, Risch.GC.K.PrincipalRel C₁ D 0 a) :
    ∀ (D : Risch.GC.K.Divisor C₂) (u : L), u ≠ 0 →
      (∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place C₂) (e : ℕ),
        (1 ≤ e ∧ ∀ (a : FF C₂) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val C₂ Q a = WithZero.exp (-j) →
          (q.φ (φ₂ a)).order = (e : ℤ) * j) → (q.φ u).order = (e : ℤ) * D Q) →
      (∀ q : DPlace Ck L, (∀ a : FF C₂, a ≠ 0 → (q.φ (φ₂ a)).order = 0) → (q.φ u).order = 0) →
      ∃ a, Risch.GC.K.PrincipalRel C₂ D 0 a := by
  subst h
  obtain rfl : φ₁ = φ₂ := ffHom_ext_Q _ φ₁ φ₂ hx hy
  exact H

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
/-- **M3-K1-principal_descent (`principal_descent`; source: M1-S25 v2 [descent of principality; the link M1-S9 → M1-S12ᵇ, M1-S11]).** Generated K1 text (ADR 0060 part 2). -/
theorem principal_descent3 {inp : AlgInput} (hS : kumSqf inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C)
    (f : PQ) (hf : superF inp.C = some f) (p : ℕ) [Fact p.Prime]
    (hdeg : Risch.AlgC.M3.degK3 (Risch.AlgC.M3.liftDiv3 (p := p) inp.C f D) = 0)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →
      (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ u).order = 0) :
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a := by
  classical
  have hC := Risch.AlgC.M3.baseChange_rat inp.C
  have : Fact (Irreducible (inp.C.baseChange ℚ).toPolyK) := ⟨by rw [hC]; exact Fact.out⟩
  have hx : embRK ℚ R (algebraMap ℚ Ck) (xF (inp.C.baseChange ℚ)) = embR R (xF inp.C) := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, embR_x, eval₂_X]
  have hy : embRK ℚ R (algebraMap ℚ Ck) (yF (inp.C.baseChange ℚ)) = embR R (yF inp.C) := by
    rw [embRK_y, embR_y]
  have H := Risch.AlgC.M3.descent_transport hC (embRK ℚ R (algebraMap ℚ Ck)) (embR R) hx hy
    (fun D u hu hord hun => principal_descentK_core3 hS ℚ Ck L R (algebraMap ℚ Ck) D u hu hord hun)
  obtain ⟨a, ha⟩ := H D u hu (fun q P e hD => hord q P e (by
    rw [Risch.K0.Wrap.placeVal_eq] at hD; exact hD)) hunseen
  exact ⟨a, (Risch.K0.Wrap.PrincipalRel_iff inp.C D 0 a).1 ha⟩
end Risch.AlgC.M1
end

