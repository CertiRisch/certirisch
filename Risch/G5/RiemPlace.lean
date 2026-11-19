import Risch.G5.RiemCore
import Risch.G5.RiemClass
import Risch.G5.RedDS2
import Risch.G5.RedOverPl
import Risch.G5.RedBridge
import Risch.G5.RedPrincipal
import Mathlib.RingTheory.Jacobson.Ring

/-!
# G5c milestone 3 (C1d, places): a point over every place, and the pullback of divisors

* `exists_overPl` (review L-5, "a point over every place"): the residue field `OC C / v` is a
  finitely generated `ℚ`-algebra and a field, so finite over `ℚ` (Zariski's lemma,
  `finite_of_finite_type_of_isJacobsonRing`); it embeds in `𝕂` (`IsAlgClosed.lift`), and the images
  of `x`, `y` are a point whose evaluation ideal is `v` (`overPl_of_eq`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section PointOver

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

set_option synthInstance.maxHeartbeats 200000 in
include hf gw hgw in
/-- **A `𝕂`-point over every place.** -/
theorem exists_overPl (v : Place C) : ∃ P : PtK 𝕂, OverPl (p := p) C f v P := by
  rcases v with v | w
  · have hn : 2 ≤ C.n := two_le_n_of_superF hf
    have := v.isMaximal
    let _ : Field (OC C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Algebra.FiniteType ℚ (OC C) :=
      Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance
    have : Algebra.FiniteType ℚ (OC C ⧸ v.asIdeal) :=
      Algebra.FiniteType.trans (S := OC C) inferInstance inferInstance
    have : Module.Finite ℚ (OC C ⧸ v.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing ℚ (OC C ⧸ v.asIdeal)
    have : Algebra.IsAlgebraic ℚ (OC C ⧸ v.asIdeal) := Algebra.IsAlgebraic.of_finite ℚ _
    let ψ : (OC C ⧸ v.asIdeal) →ₐ[ℚ] 𝕂 := IsAlgClosed.lift
    let φ : OC C →+* 𝕂 := (ψ : (OC C ⧸ v.asIdeal) →+* 𝕂).comp (Ideal.Quotient.mk v.asIdeal)
    let yO : OC C := ⟨yF C, isIntegral_yF C⟩
    set ξ := φ (algebraMap ℚ[X] (OC C) X)
    set η := φ yO
    -- `φ` on polynomials in `x`
    have hφq : ∀ q : ℚ[X], φ (algebraMap ℚ[X] (OC C) q) = (toKK (p := p) q).eval ξ := by
      intro q
      have : φ.comp (algebraMap ℚ[X] (OC C)) =
          (Polynomial.eval₂RingHom (algebraMap ℚ 𝕂) ξ) := by
        refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
        simp [ξ]
      have h := congrArg (fun g : ℚ[X] →+* 𝕂 => g q) this
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at h
      rw [h, toKK, eval_map]
    -- `φ a` is the evaluation of `a`'s coordinates
    have hφa : ∀ a : OC C, φ a = evK (p := p) (coOC C hf gw hgw a) ξ η := by
      intro a
      have hA : a = ∑ k : Fin C.n, algebraMap ℚ[X] (OC C) (coOC C hf gw hgw a k) * yO ^ (k : ℕ) := by
        apply Subtype.ext
        rw [coOC_spec C hf gw hgw a]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← IsScalarTower.algebraMap_apply]
      conv_lhs => rw [hA]
      simp only [map_sum, map_mul, map_pow, hφq, evK]
      rfl
    -- the point is on the curve
    have hon : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := by
      have hy : yO ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        exact yF_pow_n C hf
      rw [← hφq, ← hy, map_pow]
    refine ⟨some (ξ, η), overPl_of_eq C hf gw hgw ξ η hon v ?_⟩
    ext a
    rw [mem_evIdeal, ← hφa]
    show a ∈ v.asIdeal ↔ ψ (Ideal.Quotient.mk v.asIdeal a) = 0
    rw [map_eq_zero_iff ψ ψ.injective, Ideal.Quotient.eq_zero_iff_mem]
  · exact ⟨none, trivial⟩

end PointOver

section Lift

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)

open Classical in
/-- Proof-internal: the `𝕂`-points over a place, each once. -/
noncomputable def ptsK (v : Place C) : PtK 𝕂 →₀ ℤ :=
  if h : {P | OverPl (p := p) C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

/-- Proof-internal: the pullback of a divisor of `C` to its `𝕂`-points. -/
noncomputable def liftDiv (D : Divisor C) : PtK 𝕂 →₀ ℤ := D.sum fun v m => m • ptsK (p := p) C f v

open Classical in
lemma ptsK_apply (v : Place C) (hfin : {P : PtK 𝕂 | OverPl (p := p) C f v P}.Finite) (P : PtK 𝕂) :
    ptsK (p := p) C f v P = if OverPl (p := p) C f v P then 1 else 0 := by
  rw [ptsK, dif_pos hfin, Finsupp.finsetSum_apply]
  by_cases hP : OverPl (p := p) C f v P
  · rw [if_pos hP, Finset.sum_eq_single P]
    · simp
    · intro Q _ hQ; simp [hQ]
    · intro h; exact absurd (hfin.mem_toFinset.2 hP) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    have hQP : Q ≠ P := fun h => hP (h ▸ hfin.mem_toFinset.1 hQ)
    simp [hQP]

open Classical in
lemma liftDiv_apply (hfin : ∀ v : Place C, {P : PtK 𝕂 | OverPl (p := p) C f v P}.Finite)
    (D : Divisor C) (P : PtK 𝕂) :
    liftDiv (p := p) C f D P = ∑ v ∈ D.support, D v * (if OverPl (p := p) C f v P then 1 else 0) := by
  rw [liftDiv, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ptsK_apply C f v (hfin v)]

lemma liftDiv_add (D E : Divisor C) : liftDiv (p := p) C f (D + E) = liftDiv C f D + liftDiv C f E :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma liftDiv_zsmul (r : ℤ) (D : Divisor C) : liftDiv (p := p) C f (r • D) = r • liftDiv C f D := by
  unfold liftDiv
  rw [Finsupp.sum_of_support_subset (r • D) Finsupp.support_smul
    (fun v m => m • ptsK (p := p) C f v) (fun _ _ => zero_smul _ _), Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

lemma liftDiv_single (v : Place C) : liftDiv (p := p) C f (Finsupp.single v 1) = ptsK C f v := by
  simp [liftDiv]

end Lift

section LiftProps

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

/-- The coordinates' expression commutes with `ℚ`-algebra maps. -/
lemma evK_algHom {A : Type*} [Field A] [Algebra ℚ A] (σ : A →ₐ[ℚ] 𝕂) {n : ℕ} (b : Fin n → ℚ[X])
    (x y : A) : evK (p := p) b (σ x) (σ y) =
      σ (∑ k : Fin n, ((b k).map (algebraMap ℚ A)).eval x * y ^ (k : ℕ)) := by
  rw [evK, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, algHom_eval_map σ (b k) x]
  rfl

/-- **`OverPl` is invariant under `ℚ`-embeddings of `ℚ(ξ, η)`.** -/
lemma overPl_conj_iff (v : Place C) (ξ η : 𝕂)
    (σ : IntermediateField.adjoin ℚ ({ξ, η} : Set 𝕂) →ₐ[ℚ] 𝕂) :
    OverPl (p := p) C f v (some (σ ⟨ξ, mem_adj_left ℚ ξ η⟩, σ ⟨η, mem_adj_right ℚ ξ η⟩)) ↔
      OverPl (p := p) C f v (some (ξ, η)) := by
  let A := IntermediateField.adjoin ℚ ({ξ, η} : Set 𝕂)
  let ξ' : A := ⟨ξ, mem_adj_left ℚ ξ η⟩
  let η' : A := ⟨η, mem_adj_right ℚ ξ η⟩
  let ι : A →ₐ[ℚ] 𝕂 := IsScalarTower.toAlgHom ℚ A 𝕂
  rcases v with v | w
  · -- both conditions are `σ(e) = 0` resp. `ι(e) = 0` for the same `e ∈ A`
    have hz : ∀ b : Fin C.n → ℚ[X], evK (p := p) b (σ ξ') (σ η') = 0 ↔ evK (p := p) b ξ η = 0 := by
      intro b
      rw [evK_algHom σ b ξ' η', show evK (p := p) b ξ η = evK (p := p) b (ι ξ') (ι η') from rfl,
        evK_algHom ι b ξ' η', map_eq_zero_iff σ σ.injective, map_eq_zero_iff ι ι.injective]
    have hc : (σ η') ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval (σ ξ') ↔
        η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ := by
      have e1 : (σ η') ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval (σ ξ') ↔
          η' ^ C.n = ((CPolynomial.toPoly f).map (algebraMap ℚ A)).eval ξ' := by
        rw [toKK, ← algHom_eval_map σ, ← map_pow]; exact σ.injective.eq_iff
      have e2 : η ^ C.n = (toKK (p := p) (CPolynomial.toPoly f)).eval ξ ↔
          η' ^ C.n = ((CPolynomial.toPoly f).map (algebraMap ℚ A)).eval ξ' := by
        rw [show η = ι η' from rfl, show ξ = ι ξ' from rfl, toKK, ← algHom_eval_map ι, ← map_pow]
        exact ι.injective.eq_iff
      exact e1.trans e2.symm
    simp only [OverPl]
    exact and_congr hc (forall_congr' fun z => forall_congr' fun b => imp_congr_right fun _ =>
      imp_congr_right fun _ => hz b)
  · simp [OverPl]

include hf gw hgw in
lemma liftDiv_over (hgcd : Nat.gcd C.n f.natDegree = 1) (D : Divisor C) (v : Place C) (P : PtK 𝕂)
    (hP : OverPl (p := p) C f v P) : liftDiv (p := p) C f D P = D v := by
  classical
  rw [liftDiv_apply C f (overPl_finite (p := p) C hf gw hgw) D P]
  have huniq : ∀ w, OverPl (p := p) C f w P ↔ w = v := fun w =>
    ⟨fun h => overPl_atMostOne C hf gw hgw hgcd w v P h hP, fun h => h ▸ hP⟩
  simp only [huniq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; exact h.symm

include hf gw hgw in
lemma liftDiv_not_over (D : Divisor C) (P : PtK 𝕂) (h : ∀ v, ¬ OverPl (p := p) C f v P) :
    liftDiv (p := p) C f D P = 0 := by
  classical
  rw [liftDiv_apply C f (overPl_finite (p := p) C hf gw hgw) D P]
  exact Finset.sum_eq_zero fun v _ => by rw [if_neg (h v), mul_zero]

include hf gw hgw in
lemma exists_over_of_liftDiv (D : Divisor C) (P : PtK 𝕂) (h : liftDiv (p := p) C f D P ≠ 0) :
    ∃ v, OverPl (p := p) C f v P := by
  by_contra hno
  push Not at hno
  exact h (liftDiv_not_over C hf gw hgw D P hno)

include hf gw hgw in
/-- **The pullback is defined over `ℚ`.** -/
lemma liftDiv_ratK (D : Divisor C) : RatK ℚ (liftDiv (p := p) C f D) := by
  classical
  intro ξ η σ
  rw [liftDiv_apply C f (overPl_finite (p := p) C hf gw hgw) D,
    liftDiv_apply C f (overPl_finite (p := p) C hf gw hgw) D]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [if_congr (overPl_conj_iff C v ξ η σ) rfl rfl]

include hf gw hgw in
/-- **The pullback's affine support is algebraic over `ℚ`.** -/
lemma liftDiv_alg (D : Divisor C) (ξ η : 𝕂) (h : liftDiv (p := p) C f D (some (ξ, η)) ≠ 0) :
    IsIntegral ℚ ξ ∧ IsIntegral ℚ η := by
  obtain ⟨v, hv⟩ := exists_over_of_liftDiv C hf gw hgw D _ h
  rcases v with v | w
  · obtain ⟨hon, hvan⟩ := hv
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hint : IsIntegral ℚ[X] a := Algebra.IsIntegral.isIntegral a
    obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.under_ne_bot_of_integral_mem ha0 ha hint)
    have hπv : algebraMap ℚ[X] (OC C) π ∈ v.asIdeal := hπ
    have hval : Place.val C (.inl v) (algebraMap ℚ[X] (FF C) π) < 1 := by
      show v.valuation (FF C) (algebraMap ℚ[X] (FF C) π) < 1
      rw [IsScalarTower.algebraMap_apply ℚ[X] (OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hπv
    have h0 := hvan _ _ (inR_polyB C π) hval
    have hn : 0 < C.n := by have := two_le_n_of_superF hf; omega
    rw [show (∑ k : Fin C.n, (toKK (p := p) (polyB C.n π k)).eval ξ * η ^ (k : ℕ)) =
        evK (p := p) (polyB C.n π) ξ η from rfl, evK_polyB hn] at h0
    have hξ : IsIntegral ℚ ξ := IsAlgebraic.isIntegral ⟨π, hπ0, by rw [aeval_def, ← eval_map]; exact h0⟩
    refine ⟨hξ, IsIntegral.of_pow hn ?_⟩
    rw [hon, toKK, eval_map, ← aeval_def]
    have := (aeval (⟨ξ, hξ⟩ : integralClosure ℚ 𝕂) (CPolynomial.toPoly f)).2
    rw [Polynomial.aeval_subalgebra_coe] at this
    exact (mem_integralClosure_iff ℚ 𝕂).1 this
  · exact absurd hv (by simp [OverPl])

include hf gw hgw in
/-- The pullback lies on the curve. -/
lemma liftDiv_onCurve (D : Divisor C) (P : PtK 𝕂) (h : liftDiv (p := p) C f D P ≠ 0) :
    onCurveK C.n (toKK (p := p) (CPolynomial.toPoly f)) P := by
  obtain ⟨v, hv⟩ := exists_over_of_liftDiv C hf gw hgw D P h
  exact overPl_onCurve C v P hv

include hf gw hgw in
/-- **A place pulls back to at least one point.** -/
lemma one_le_degK_ptsK (v : Place C) : 1 ≤ degK (ptsK (p := p) C f v) := by
  classical
  have hfin := overPl_finite (p := p) C hf gw hgw v
  obtain ⟨P, hP⟩ := exists_overPl (p := p) C hf gw hgw v
  rw [ptsK, dif_pos hfin, degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  simp only [Finsupp.sum_single_index, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.2 ⟨P, hfin.mem_toFinset.2 hP⟩

end LiftProps

end Risch.G5
