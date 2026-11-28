import Risch.G5.K.LiftDiv
import Risch.G5.K.RedPrincipal
import Risch.G5.K.S5Prep
import Risch.G5.Base.RiemCore
import Risch.G5.Base.RiemClass
import Risch.G5.Base.RedInfDeg
import Risch.G5.Base.RedBridge
import Mathlib.RingTheory.Jacobson.Ring

/-!
# K0-3 step 4: G5c milestone 3 (C1d, places) over `K`: a point over every place, the pullback

Appendix D's `ptsKσ`, `liftDivK` and its class-A K0-H11, H12, H16, H17 are in `Risch.G5.K.LiftDiv`.
Here, the rest of `main`'s `RiemPlace` that scope (a) reaches (class σ (kind 1), for every map):
* `exists_overPlσ` (review L-5): a `𝕂`-point over every place, through `σ`. The residue field
  `OC C / v` is a finitely generated `K`-algebra and a field, so finite over `K` (Zariski); it is
  `K[z]/(m)` (primitive element, characteristic `0`), and a root of `m` mapped by `σ` gives the
  map to `𝕂` over `σ` (`AdjoinRoot.lift`; no `K`-algebra structure on `𝕂`, D-3, where `main` uses
  `IsAlgClosed.lift` over `ℚ`).
* `ptsK_apply_finσ`, `liftDiv_applyσ`, `liftDiv_addσ`, `liftDiv_zsmulσ`, `liftDiv_singleσ`,
  `liftDiv_not_overσ`, `exists_over_of_liftDivσ`: generic in `σp : K →+* T`.
* `liftDiv_overσ`, `liftDiv_onCurveσ`, `one_le_degK_ptsKσ`: at `σ` (finiteness,
  `overPl_finiteσ`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly IsDedekindDomain

section Generic

variable {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)

open Classical in
lemma ptsK_apply_finσ (v : Risch.GC.K.Place C) (hfin : {P : G5.PtK T | OverPlσ σp C f v P}.Finite)
    (P : G5.PtK T) : ptsKσ σp C f v P = if OverPlσ σp C f v P then 1 else 0 := by
  rw [ptsKσ_apply, if_pos hfin]

open Classical in
lemma liftDiv_applyσ (hfin : ∀ v : Risch.GC.K.Place C, {P : G5.PtK T | OverPlσ σp C f v P}.Finite)
    (D : Risch.GC.K.Divisor C) (P : G5.PtK T) :
    liftDivK σp C f D P = ∑ v ∈ D.support, D v * (if OverPlσ σp C f v P then 1 else 0) := by
  rw [liftDivK_applyσ]
  exact Finset.sum_congr rfl fun v _ => by rw [ptsK_apply_finσ σp C f v (hfin v)]

lemma liftDiv_addσ (D E : Risch.GC.K.Divisor C) :
    liftDivK σp C f (D + E) = liftDivK σp C f D + liftDivK σp C f E :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma liftDiv_zsmulσ (r : ℤ) (D : Risch.GC.K.Divisor C) :
    liftDivK σp C f (r • D) = r • liftDivK σp C f D := by
  unfold liftDivK
  rw [Finsupp.sum_of_support_subset (r • D) Finsupp.support_smul
    (fun v m => m • ptsKσ σp C f v) (fun _ _ => zero_smul _ _), Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma liftDiv_singleσ (v : Risch.GC.K.Place C) :
    liftDivK σp C f (Finsupp.single v 1) = ptsKσ σp C f v := by
  simp [liftDivK]

lemma liftDiv_not_overσ (D : Risch.GC.K.Divisor C) (P : G5.PtK T)
    (h : ∀ v, ¬ OverPlσ σp C f v P) : liftDivK σp C f D P = 0 := by
  classical
  rw [liftDivK_applyσ]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [ptsKσ_apply, if_neg (h v)]
  split_ifs <;> simp

lemma exists_over_of_liftDivσ (D : Risch.GC.K.Divisor C) (P : G5.PtK T)
    (h : liftDivK σp C f D P ≠ 0) : ∃ v, OverPlσ σp C f v P := by
  by_contra hno
  push_neg at hno
  exact h (liftDiv_not_overσ σp C f D P hno)

end Generic

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f)
  (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

set_option synthInstance.maxHeartbeats 200000 in
include hf gw hgw in
/-- **A `𝕂`-point over every place**, through `σ`. -/
theorem exists_overPlσ (σ : K →+* PadicAlgCl p) (v : Risch.GC.K.Place C) :
    ∃ P : G5.PtK 𝕂, OverPlσ σ C f v P := by
  rcases v with v | w
  · have hn : 2 ≤ C.n := two_le_n_of_superFK hf
    have := v.isMaximal
    let L := Risch.GC.K.OC C ⧸ v.asIdeal
    let _ : Field L := Ideal.Quotient.field v.asIdeal
    have : Algebra.FiniteType K (Risch.GC.K.OC C) :=
      Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
    have : Algebra.FiniteType K L :=
      Algebra.FiniteType.trans (S := Risch.GC.K.OC C) inferInstance inferInstance
    have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
    have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
    have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
    -- a map `L → 𝕂` over `σ`, through a primitive element (no `K`-algebra on `𝕂`)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : L →+* 𝕂, ψ.comp (algebraMap K L) = σ := by
      obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
      have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
      obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root ((minpoly K α).map (σ)) (by
        rw [degree_map]; exact (minpoly.degree_pos hαi).ne')
      let e : L ≃ₐ[K] AdjoinRoot (minpoly K α) :=
        ((IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)).trans
          (IntermediateField.adjoinRootEquivAdjoin K hαi).symm)
      refine ⟨(AdjoinRoot.lift (σ) θ (by rwa [IsRoot, eval_map] at hθ)).comp
        (e : L →+* AdjoinRoot (minpoly K α)), ?_⟩
      ext a
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
        RingHom.coe_coe, AlgEquiv.commutes]
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    let φ : Risch.GC.K.OC C →+* 𝕂 := ψ.comp (Ideal.Quotient.mk v.asIdeal)
    let yO : Risch.GC.K.OC C := ⟨yF C, Risch.GC.K.isIntegral_yF C⟩
    set ξ := φ (algebraMap K[X] (Risch.GC.K.OC C) X)
    set η := φ yO
    have hφq : ∀ q : K[X], φ (algebraMap K[X] (Risch.GC.K.OC C) q) = (toKKσ σ q).eval ξ := by
      intro q
      have : φ.comp (algebraMap K[X] (Risch.GC.K.OC C)) = Polynomial.eval₂RingHom (σ) ξ := by
        refine Polynomial.ringHom_ext (fun a => ?_) ?_
        · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, eval₂_C, φ]
          rw [← hψ, RingHom.comp_apply]
          congr 1
        · simp [ξ]
      have h := congrArg (fun g : K[X] →+* 𝕂 => g q) this
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at h
      rw [h, toKKσ, eval_map]
    have hφa : ∀ a : Risch.GC.K.OC C, φ a = evKσ σ (coOCK C hf gw hgw a) ξ η := by
      intro a
      have hA : a = ∑ k : Fin C.n, algebraMap K[X] (Risch.GC.K.OC C) (coOCK C hf gw hgw a k) *
          yO ^ (k : ℕ) := by
        apply Subtype.ext
        rw [coOC_specK C hf gw hgw a]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← IsScalarTower.algebraMap_apply]
      conv_lhs => rw [hA]
      simp only [map_sum, map_mul, map_pow, hφq, evKσ, toKKσ, eval_map]
      rfl
    have hon : η ^ C.n = (toKKσ σ (CPolynomial.toPoly f)).eval ξ := by
      have hy : yO ^ C.n = algebraMap K[X] (Risch.GC.K.OC C) (CPolynomial.toPoly f) := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        exact yF_pow_nK C hf
      rw [← hφq, ← hy, map_pow]
    refine ⟨some (ξ, η), overPl_of_eqσ C hf gw hgw σ ξ η hon v ?_⟩
    ext a
    rw [mem_evIdealσ, ← hφa]
    show a ∈ v.asIdeal ↔ ψ (Ideal.Quotient.mk v.asIdeal a) = 0
    rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]
  · exact ⟨none, trivial⟩

include hf gw hgw in
lemma liftDiv_overσ (σ : K →+* PadicAlgCl p) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D : Risch.GC.K.Divisor C) (v : Risch.GC.K.Place C) (P : G5.PtK 𝕂)
    (hP : OverPlσ σ C f v P) : liftDivK σ C f D P = D v := by
  classical
  rw [liftDiv_applyσ (σ) C f (overPl_finiteσ C hf gw hgw σ) D P]
  have huniq : ∀ w, OverPlσ σ C f w P ↔ w = v := fun w =>
    ⟨fun h => overPl_atMostOneσ C hf gw hgw σ hgcd w v P h hP, fun h => h ▸ hP⟩
  simp only [huniq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h; exact h.symm

include hf gw hgw in
/-- The pullback lies on the curve. -/
lemma liftDiv_onCurveσ (σ : K →+* PadicAlgCl p) (D : Risch.GC.K.Divisor C) (P : G5.PtK 𝕂)
    (h : liftDivK σ C f D P ≠ 0) :
    G5.onCurveK C.n (toKKσ σ (CPolynomial.toPoly f)) P := by
  obtain ⟨v, hv⟩ := exists_over_of_liftDivσ (σ) C f D P h
  exact overPl_onCurveσ C σ v P hv

include hf gw hgw in
/-- **A place pulls back to at least one point.** -/
lemma one_le_degK_ptsKσ (σ : K →+* PadicAlgCl p) (v : Risch.GC.K.Place C) :
    1 ≤ G5.degK (ptsKσ σ C f v) := by
  classical
  have hfin := overPl_finiteσ C hf gw hgw σ v
  obtain ⟨P, hP⟩ := exists_overPlσ C hf gw hgw σ v
  rw [ptsKσ, dif_pos hfin, G5.degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [Finsupp.sum_single_index, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.2 ⟨P, hfin.mem_toFinset.2 hP⟩

end Padic

end Risch.G5.K
