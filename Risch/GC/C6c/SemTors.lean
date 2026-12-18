import Risch.GC.C6c.SemTorsCoord

/-!
# ADR 0065 C6c-6, S9 (and the residue-free unseen places): the structure argument over ℚ

`torsion_of_elementary_CQ_of`: S9 from S1's conclusion (`resDivC_res`, being proved separately, taken as the
hypothesis `hS1`, verbatim S1's conclusion for every `DPlace` over every place). Trager's span step
(`trager_span_any`) at a `ℚ`-linear `λ` with `λ(1) = 1` gives `u` with `ord_p u = m'·λ(res_p g)`; S1 makes
`ord_p uᵐ = e·m'·Δ(Q)` over every place, residues vanish where nothing is seen (`res_unseen_C`), and the generic
descent (`principal_descent_gen`) with class C's inputs over `ℚ` (`readsQ_fin`, `readsQ_inf`, `coordQ`,
`kconst_of_accept`) makes `m'·D` principal.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
  Risch.NumField Risch.Hyp Risch.Hyp.Laurent
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicST (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Torsion

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **Residues vanish where nothing is seen** (P7's `res_unseen_P`, which does not use class P). -/
theorem res_unseen_C [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) : q.res R.gVal = 0 := by
  have hx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxF0 : xF inp.C ≠ 0 := fun h => hx0 (by rw [← embR_x R, h, map_zero])
  have hNNx : NN (q.φ R.x) := Or.inr (by rw [← embR_x R, hq _ hxF0])
  have hw : q.w = ld (q.φ R.x) := by
    have := q.deriv R.x
    rw [R.x_deriv, map_one, one_mul] at this
    exact this.symm
  have hNNw : NN q.w := by
    rw [hw]
    by_cases h : ld (q.φ R.x) = 0
    · exact Or.inl h
    · exact Or.inr (order_ld_nonneg hNNx h)
  have hNNg : NN (q.φ R.gVal) := by
    obtain ⟨a, ha⟩ := M4.P7.exists_embR_gVal R
    rw [← ha]
    by_cases h : a = 0
    · left; rw [h, map_zero, map_zero]
    · right; rw [hq a h]
  rw [DPlace.res]
  exact res_eq_zero_of_NN (NN_mul hNNg hNNw)

/-- A `ℚ`-linear `λ : Ck → ℚ` with `λ(1) = 1`. -/
lemma exists_lam_one : ∃ lam : Ck →ₗ[ℚ] ℚ, lam 1 = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ Ck, φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : Ck)).1 h)
  exact ⟨(φ 1)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩

/-- `embR` on the constants. -/
lemma embR_C [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (c : ℚ) :
    embR R (algebraMap ℚ[X] (FF inp.C) (Polynomial.C c)) = algebraMap Ck L (algebraMap ℚ Ck c) := by
  rw [M1.embR_poly, aeval_C, ← IsScalarTower.algebraMap_apply]

/-- **S9 from S1** (the structure argument, ℚ branch). -/
theorem torsion_of_elementary_CQ_of [Fact (Irreducible inp.C.toPolyK)] (hC : CHyp inp.C) {B : OrderBasis}
    {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    {m : ℕ} {s : Risch.GC.K.WSuppK ℚ (IrrCert × Option ZCert)} {Δ : Mults}
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (hS1 : ∀ (p : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ), DOverC R p Q e →
      (m : Ck) * p.res R.gVal = (e : Ck) * (Risch.GC.K.wdivFun inp.C s Δ Q : Ck))
    (D : Risch.GC.K.Divisor inp.C) (hD : ⇑D = Risch.GC.K.wdivFun inp.C s Δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel inp.C (N • D) 0 a := by
  classical
  obtain ⟨lam, hlam⟩ := exists_lam_one (Ck := Ck)
  obtain ⟨m', u, hm', hu, hordu⟩ := M4.P8.trager_span_any L R R.gVal hel lam
  have hlamZ : ∀ k : ℤ, lam (k : Ck) = k := fun k => by
    rw [show (k : Ck) = (k : ℚ) • (1 : Ck) by rw [Rat.smul_def]; push_cast; ring, map_smul, hlam, smul_eq_mul,
      mul_one]
  have hlamN : ∀ (n : ℕ) (z : Ck), lam ((n : Ck) * z) = n * lam z := fun n z => by
    rw [show (n : Ck) * z = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ m)).order = (m : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place inp.C) (e : ℕ), DOverG (embR R) q Q e →
      (q.φ (u ^ m)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    have h1 := hS1 q Q e hqQ
    have h2 := hordu q
    have h3 : lam ((m : Ck) * q.res R.gVal) = (e : ℚ) * (D Q : ℚ) := by
      rw [h1, congrFun hD Q, show ((e : Ck) * ((Risch.GC.K.wdivFun inp.C s Δ Q : ℤ) : Ck)) =
        (((e : ℤ) * Risch.GC.K.wdivFun inp.C s Δ Q : ℤ) : Ck) by push_cast; ring, hlamZ]
      push_cast; ring
    rw [hlamN] at h3
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have h4 : (((m : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2]
      linear_combination (m' : ℚ) * h3
    exact_mod_cast h4
  have hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ (u ^ m)).order = 0 := by
    intro q hq
    have h2 := hordu q
    rw [res_unseen_C R q hq, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descent_gen (embR R) (algebraMap ℚ Ck) R.x (embR_C R) (embR_x R)
    (readsQ_fin R hC hA) (readsQ_inf R hC) (coordQ R hC hA) (kconst_of_accept hA) (m' • D) (u ^ m)
    (pow_ne_zero _ hu) hord hunseen
  exact ⟨m', hm', a, ha⟩

end Torsion

end Risch.GC.C6c
