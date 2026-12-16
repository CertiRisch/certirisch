import Risch.GC.C5c.RedL4a

/-!
# ADR 0065 C5c-4, L4 (part b): coordinates over any perfect field

On an accepted curve `D` over a perfect field `F`: `LamG c = Σ cᵢ·wᵢ`; every integral element has coordinates
(`exists_LamG`), they are unique (`LamG_inj`), the product is the table product (`LamG_mul`), and a place `wA` with
`x − ξ`, `wᵢ − aᵢ ∈ wA` has `LamG c − Σ cᵢ(ξ)·aᵢ ∈ wA` (`LamG_sub_value_mem`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {D : Curve F} [Fact (Irreducible D.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF D)] {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

variable (D B) in
/-- `Σ cᵢ·wᵢ`. -/
noncomputable def LamG (c : Fin D.n → F[X]) : FF D := ∑ i, algebraMap F[X] (FF D) (c i) * B.elemR D i

variable (D mc) in
/-- The table product of coordinate vectors. -/
noncomputable def tabG (c e : Fin D.n → F[X]) : Fin D.n → F[X] := fun k => ∑ i, ∑ j, c i * e j * tp (m3 mc i j k)

lemma LamG_add (c e : Fin D.n → F[X]) : LamG D B (c + e) = LamG D B c + LamG D B e := by
  simp only [LamG, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma LamG_sub (c e : Fin D.n → F[X]) : LamG D B (c - e) = LamG D B c - LamG D B e := by
  simp only [LamG, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma LamG_smul (r : F[X]) (c : Fin D.n → F[X]) :
    LamG D B (fun i => r * c i) = algebraMap F[X] (FF D) r * LamG D B c := by
  simp only [LamG, map_mul, Finset.mul_sum, mul_assoc]

lemma LamG_mul (hf : KR.BasisFacts D B mc) (c e : Fin D.n → F[X]) :
    LamG D B c * LamG D B e = LamG D B (tabG D mc c e) := by
  have hmul : ∀ i j : Fin D.n, B.elemR D i * B.elemR D j =
      ∑ k : Fin D.n, algebraMap F[X] (FF D) (tp (m3 mc i j k)) * B.elemR D k := fun i j => by
    have := KR.bv_mul hf i j
    rw [KR.bv_eq_elem hf] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _
  set g : Fin D.n → Fin D.n → Fin D.n → FF D := fun i j k =>
    algebraMap F[X] (FF D) (c i * e j * tp (m3 mc i j k)) * B.elemR D k
  have h1 : LamG D B c * LamG D B e = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [LamG, LamG, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap F[X] (FF D) (c i) * B.elemR D i * (algebraMap F[X] (FF D) (e j) * B.elemR D j) =
      algebraMap F[X] (FF D) (c i * e j) * (B.elemR D i * B.elemR D j) by rw [map_mul]; ring, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g, map_mul]; ring
  have h2 : LamG D B (tabG D mc c e) = ∑ k, ∑ i, ∑ j, g i j k := by
    rw [LamG]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tabG, map_sum, Finset.sum_mul, g]
  rw [h1, h2, sum_comm3]

lemma exists_LamG (hA : AC.checkAccept D B mc Bi mci δ = true) {z : FF D}
    (hz : z ∈ integralClosure F[X] (FF D)) : ∃ c : Fin D.n → F[X], LamG D B c = z := by
  have hz' : z ∈ B.spanR D := by
    rw [KR.span_eq_integralClosure_red' D B mc (accept_checkMax hA)]; exact hz
  rw [OrderBasis.spanR, Submodule.mem_span_range_iff_exists_fun] at hz'
  obtain ⟨β, hβ⟩ := hz'
  exact ⟨β, by rw [← hβ, LamG]; exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm⟩

lemma LamG_inj (hf : KR.BasisFacts D B mc) {c e : Fin D.n → F[X]} (h : LamG D B c = LamG D B e) : c = e := by
  have hli := KR.bv_indepA hf
  rw [KR.bv_eq_elem hf] at hli
  have h0 : ∑ i, (c i - e i) • B.elemR D i = 0 := by
    rw [← sub_eq_zero.2 h, LamG, LamG, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, sub_mul]
  funext i
  exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ h0 i)

lemma LamG_isIntegral (hA : AC.checkAccept D B mc Bi mci δ = true) (c : Fin D.n → F[X]) :
    IsIntegral F[X] (LamG D B c) := by
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  exact IsIntegral.sum _ fun i _ => isIntegral_algebraMap.mul (isIntegral_of_checkMaxAt hmax.1.1 i)

set_option synthInstance.maxHeartbeats 200000 in
/-- **Values at a rational place.** -/
lemma LamG_sub_value_mem (hA : AC.checkAccept D B mc Bi mci δ = true) (wA : HeightOneSpectrum (K.OC D)) (ξ : F)
    (a : Fin D.n → F) (hx : algebraMap F[X] (K.OC D) (X - C ξ) ∈ wA.asIdeal)
    (hw : ∀ (i : Fin D.n) (z : K.OC D), (z : FF D) = B.elemR D i - algebraMap F (FF D) (a i) → z ∈ wA.asIdeal)
    (c : Fin D.n → F[X]) (z : K.OC D)
    (hz : (z : FF D) = LamG D B c - algebraMap F[X] (FF D) (C (∑ i, (c i).eval ξ * a i))) : z ∈ wA.asIdeal := by
  classical
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  set wO : Fin D.n → K.OC D := fun i => ⟨B.elemR D i, isIntegral_of_checkMaxAt hmax.1.1 i⟩
  set aO : Fin D.n → K.OC D := fun i => algebraMap F[X] (K.OC D) (C (a i))
  have hwi : ∀ i, wO i - aO i ∈ wA.asIdeal := fun i => hw i _ (by
    simp only [wO, aO, AddSubgroupClass.coe_sub]
    congr 1)
  have hxi : ∀ r : F[X], algebraMap F[X] (K.OC D) r - algebraMap F[X] (K.OC D) (C (r.eval ξ)) ∈ wA.asIdeal :=
    fun r => by
      obtain ⟨t, ht⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := ξ) (p := r)
      rw [← map_sub, ht, map_mul]
      exact wA.asIdeal.mul_mem_right _ hx
  have hzO : z = ∑ i, algebraMap F[X] (K.OC D) (c i) * wO i -
      algebraMap F[X] (K.OC D) (C (∑ i, (c i).eval ξ * a i)) := by
    apply Subtype.ext; rw [hz]; simp [LamG, wO]
  rw [← Ideal.Quotient.eq_zero_iff_mem, hzO, map_sub, map_sum, sub_eq_zero]
  have hterm : ∀ i, Ideal.Quotient.mk wA.asIdeal (algebraMap F[X] (K.OC D) (c i) * wO i) =
      Ideal.Quotient.mk wA.asIdeal (algebraMap F[X] (K.OC D) (C ((c i).eval ξ * a i))) := fun i => by
    rw [map_mul, Ideal.Quotient.eq.2 (hxi (c i)), Ideal.Quotient.eq.2 (hwi i), ← map_mul, ← map_mul, ← C_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← map_sum, ← map_sum]

end Risch.GC.C5c
