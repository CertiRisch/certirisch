import Risch.GC.C5b.InstA
import Risch.GC.C5b.Step1

/-!
# ADR 0065 C5b-2, amendment B, shared lemma B-J (B2.1–B2.4): the tubes other than A's

* `coordO`: coordinates in C1's basis, a ring homomorphism `O → TabAlg (tab1)`;
* `F`: the fibre at `t = 0` over `ℚ_p` (table `σ(c_{ijk}(x_A))`), and `κQ : O → F`;
* B2.1: `F` is reduced (its trace form has determinant `σ(D(x_A)) ≠ 0`, HC6);
* B2.2: for `g ∈ J`, `κQ(g)·(1 − ε₀(0)) = 0`;
* B2.3: `ψ ∈ J^{Nd}`; B2.4: `(1 − ε₀)ψ̂ ∈ t^{Nd}·Ô`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

section Coord

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)

include hA in
theorem InB_unique {z : FF C} {u v : Fin C.n → Polynomial ℚ} (hu : InB C B z u) (hv : InB C B z v) : u = v :=
  coord_unique hA (hu.symm.trans hv)

/-- **Coordinates in C1's basis**, a ring homomorphism. -/
noncomputable def coordO : Risch.GC.K.OC C →+* TabAlg (tab1 hA) where
  toFun z := TabAlg.ofCoord (Classical.choose (exists_InB C (checkMax_of_accept hA) z))
  map_one' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) 1)
    exact TabAlg.ext fun m => congrFun (InB_unique hA h (InB_one hA (𝒯 := tab1 hA) rfl)) m
  map_mul' z z' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) (z * z'))
    have h1 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)
    have h2 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z')
    have h3 := InB_mul hA (𝒯 := tab1 hA) (fun _ _ _ => rfl) h1 h2
    exact TabAlg.ext fun m => congrFun (InB_unique hA h h3) m
  map_zero' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) 0)
    have h0 : InB C B ((0 : Risch.GC.K.OC C) : FF C) (fun _ => 0) := by
      unfold InB; simp
    exact TabAlg.ext fun m => congrFun (InB_unique hA h h0) m
  map_add' z z' := by
    have h := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) (z + z'))
    have h1 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)
    have h2 := Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z')
    set b1 := Classical.choose (exists_InB C (checkMax_of_accept hA) z)
    set b2 := Classical.choose (exists_InB C (checkMax_of_accept hA) z')
    have h3 : InB C B ((z + z' : Risch.GC.K.OC C) : FF C) (fun i => b1 i + b2 i) := by
      unfold InB at *
      conv_lhs => rw [Subalgebra.coe_add, h1, h2]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
    exact TabAlg.ext fun m => congrFun (InB_unique hA h h3) m

theorem coordO_eq {z : Risch.GC.K.OC C} {b : Fin C.n → Polynomial ℚ} (h : InB C B (z : FF C) b) :
    coordO hA z = TabAlg.ofCoord b :=
  TabAlg.ext fun m => congrFun (InB_unique hA
    (Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)) h) m

end Coord

section Fibre0

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
  (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1)

/-- `c ↦ σ(c(x_A))`. -/
noncomputable def evQ : Polynomial ℚ →+* ℚ_[R.p] := σ.comp (Polynomial.evalRingHom xA)

/-- The fibre at `t = 0`, over `ℚ_p`: table `σ(c_{ijk}(x_A))`. -/
noncomputable abbrev tabQ : Table ℚ_[R.p] C.n := (tab1 hA).map (evQ R σ xA)

/-- `κ_Q : O → F`, `g ↦ ĝ(0)`. -/
noncomputable def kappaQ : Risch.GC.K.OC C →+* TabAlg (tabQ R σ hA xA) :=
  (TabAlg.map (evQ R σ xA)).comp (coordO hA)

include hxA in
theorem zq_cc_shiftZp (c : Polynomial ℚ) (hc : ∀ j, ‖σ (c.coeff j)‖ ≤ 1) :
    zq (PowerSeries.constantCoeff (shiftZp σ xA c)) = σ (c.eval xA) := by
  rw [shiftZp, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
    ← eval₂_hom, ← eval_map, polyZp_map σ c hc, show zq (Risch.AlgC.M4.toZp (σ xA)) = σ xA from
      Risch.AlgC.M4.toZp_coe _ hxA, eval_map, eval₂_hom]

/-- `ζ : Ô → F`, `u ↦ u(0)` in `ℚ_p`. -/
noncomputable def zetaF : TabAlg (tabZp hA hgood σ xA hxA) →+* TabAlg (tabQ R σ hA xA) :=
  TabAlg.mapTo (zq.comp PowerSeries.constantCoeff) _ _
    (fun i j k => by
      show zq (PowerSeries.constantCoeff (shiftZp σ xA (tp (m3 mc i j k)))) = σ ((tp (m3 mc i j k)).eval xA)
      exact zq_cc_shiftZp R σ xA hxA _ fun l => norm_le_of_den σ _ (table_den R.p hgood i j k l)) rfl

end Fibre0

end Risch.GC.C5b
