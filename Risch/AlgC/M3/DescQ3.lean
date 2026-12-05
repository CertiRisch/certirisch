import Risch.AlgC.M3.PrinDesc3
import Risch.AlgC.M3.DescFin3
import Risch.AlgC.M3.Coord3
import Risch.AlgC.M3.ResInf3
import Risch.AlgC.M1.DescentCoord
import Risch.AlgC.M1.DPlaceOver

/-!
# ADR 0060 stage S4: the ℚ-level descent texts on K1 (lead, 2026-12-04)

`dplace_over3`, `cl_fin3`, `cl_inf3`, `powB_integral_Ck3`, `integral_of_orders3`, `dplace_of_emb3`.
- `cl_fin3`, `cl_inf3`, `dplace_of_emb3`: S3's `K` versions at `K = ℚ` (`τ = algebraMap ℚ Ck`), transported
  along `inp.C.baseChange ℚ = inp.C` by `curve_transport` (a statement about a curve and a ring hom out of
  its function field passes to an equal curve and a hom agreeing on `x` and `y`), and K0's `placeVal_eq`.
- `dplace_over3`: M1's `dplace_over_of` (no `kumSqf` read).
- `powB_integral_Ck3`, `integral_of_orders3`: M1's proofs with S3's `coord_poly3` and `deg3`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3
open Risch.GC

/-- **Transport along an equality of curves**: a statement about a curve and a ring hom out of its function
field passes to an equal curve and a ring hom agreeing on `x` and `y`. -/
theorem curve_transport {L : Type*} [Semiring L] {C₁ C₂ : Curve} (h : C₁ = C₂)
    [Fact (Irreducible C₂.toPolyK)] (φ₁ : FF C₁ →+* L) (φ₂ : FF C₂ →+* L)
    (hx : φ₁ (xF C₁) = φ₂ (xF C₂)) (hy : φ₁ (yF C₁) = φ₂ (yF C₂))
    (M : (C : Curve) → (FF C →+* L) → Prop) (H : M C₁ φ₁) : M C₂ φ₂ := by
  subst h
  obtain rfl : φ₁ = φ₂ := Risch.AlgC.M2.ffHom_ext_Q _ φ₁ φ₂ hx hy
  exact H

end Risch.AlgC.M3

section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
/-- **M3-K1-dplace_over (`dplace_over`; source: M1-S18 [bridge 2, amendment C]).** Generated K1 text (ADR 0060 part 2). -/
theorem dplace_over3 {inp : AlgInput} (hS : kumSqf inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0) :
    ∃ (P : Place inp.C) (k : ℕ), DOver R p P k := by
  exact dplace_over_of Ck L R p hp
end Risch.AlgC.M1
end


section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent
open scoped Differential
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
/-- **M3-K1-powB_integral_Ck (`powB_integral_Ck`; source: M1-S25c ['powB' is integral over 'Ck[x]'; review M-1 item 1]).** Generated K1 text (ADR 0060 part 2). -/
theorem powB_integral_Ck3 {inp : AlgInput} (hS : kumSqf inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (z : L)
    (hz : IsIntegral (Algebra.adjoin Ck {R.x}) z) :
    ∃ b : Fin inp.C.n → Polynomial Ck, z = ∑ k : Fin inp.C.n, Polynomial.aeval R.x (b k) * R.y ^ (k : ℕ) := by
  exact coord_poly3 hS R z fun q hx => order_nonneg_of_integral R z hz q hx
end Risch.AlgC.M1
end


section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent
open scoped Differential
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
/-- **M3-K1-integral_of_orders (`integral_of_orders`; source: M1-S25d [completeness of the 'DPlace' family for the finite places of 'L/Ck[x]'; confirmation
review M-1]).** Generated K1 text (ADR 0060 part 2). -/
theorem integral_of_orders3 {inp : AlgInput} (hS : kumSqf inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (z : L)
    (hz : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order) :
    IsIntegral (Algebra.adjoin Ck {R.x}) z := by
  classical
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨b, hb⟩ := coord_poly3 hS R z hz
  set A := Algebra.adjoin Ck {R.x}
  have hpoly : ∀ f : Ck[X], IsIntegral A (aeval R.x f) := fun f =>
    isIntegral_algebraMap (x := (⟨aeval R.x f, Polynomial.aeval_mem_adjoin_singleton Ck R.x⟩ : A))
  have hn2 : 2 ≤ inp.C.n := (Risch.AlgC.M2.kumSqf_shape hS hT).1
  have hy : IsIntegral A R.y := by
    have hyn : R.y ^ inp.C.n = aeval R.x (tCk (Ck := Ck) T) := by
      have := (R.toGd (R.deg3 hS)).y_pow hT
      rw [← R.ψ_algebraMap]; exact this
    refine ⟨X ^ inp.C.n - Polynomial.C ⟨aeval R.x (tCk (Ck := Ck) T), Polynomial.aeval_mem_adjoin_singleton Ck R.x⟩,
      monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hyn, sub_eq_zero]
    rfl
  rw [hb]
  refine Finset.sum_induction _ (IsIntegral A) (fun _ _ h1 h2 => h1.add h2) isIntegral_zero ?_
  intro k _
  exact (hpoly (b k)).mul (hy.pow _)
end Risch.AlgC.M1
end




section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
/-- **M3-K1-cl_fin (`cl_fin`; source: M1-S25-3 [CL at a finite place]).** Generated K1 text (ADR 0060 part 2). -/
theorem cl_fin3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (v : HeightOneSpectrum (OC inp.C))
    {r : ℕ} (β : Fin r → Ck) (hβ : LinearIndependent ℚ β) (a : Fin r → FF inp.C) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embR R (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOver R q (.inl v) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (a j))).order) :
    ∀ j, Place.val inp.C (.inl v) (a j) ≤ WithZero.exp (-k) := by
  classical
  have hC := Risch.AlgC.M3.baseChange_rat inp.C
  have : Fact (Irreducible (inp.C.baseChange ℚ).toPolyK) := ⟨by rw [hC]; exact Fact.out⟩
  have hx : Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck) (xF (inp.C.baseChange ℚ)) = embR R (xF inp.C) := by
    rw [Risch.GC.K.xF_eq_algebraMap, Risch.AlgC.M2.embRK_poly, embR_x, Polynomial.eval₂_X]
  have hy : Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck) (yF (inp.C.baseChange ℚ)) = embR R (yF inp.C) := by
    rw [Risch.AlgC.M2.embRK_y, embR_y]
  have hβ' : ∀ c : Fin r → ℚ, ∑ j, (algebraMap ℚ Ck) (c j) * β j = 0 → ∀ j, c j = 0 := by
    intro c hc
    refine (Fintype.linearIndependent_iff.1 hβ) c ?_
    simpa [Algebra.smul_def] using hc
  have H := Risch.AlgC.M3.curve_transport hC (Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck)) (embR R) hx hy
    (fun C φ => ∀ [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (Risch.GC.K.OC C)) (a : Fin r → FF C)
      (k : ℤ), ∑ j, algebraMap Ck L (β j) * φ (a j) ≠ 0 →
      (∀ (q : DPlace Ck L) (e : ℕ), (1 ≤ e ∧ ∀ (a' : FF C) (j : ℤ), a' ≠ 0 →
        Risch.GC.K.Place.val C (.inl v) a' = WithZero.exp (-j) → (q.φ (φ a')).order = (e : ℤ) * j) →
        (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * φ (a j))).order) →
      ∀ j, Risch.GC.K.Place.val C (.inl v) (a j) ≤ WithZero.exp (-k))
    (fun v a k hu h => Risch.AlgC.M2.cl_finK3 ℚ hS R (algebraMap ℚ Ck) v β hβ' a k hu h)
  intro j
  have := H v a k hu (fun q e hD => h q e (by unfold DOver; rw [← Risch.K0.Wrap.placeVal_eq]; exact hD)) j
  rwa [Risch.K0.Wrap.placeVal_eq] at this
end Risch.AlgC.M1
end


section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Laurent IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
/-- **M3-K1-cl_inf (`cl_inf`; source: M1-S25-4 [CL at the infinite place]).** Generated K1 text (ADR 0060 part 2). -/
theorem cl_inf3 (hS : kumSqf inp.C = true) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L)
    (w : InfPlace inp.C) {r : ℕ} (β : Fin r → Ck) (hβ : LinearIndependent ℚ β)
    (c : Fin r → Fin inp.C.n → ℚ[X]) (κ : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ)) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOver R q (.inr w) e →
      (e : ℤ) * κ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
        (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ)))).order) :
    ∀ j, Place.val inp.C (.inr w) (∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ)) ≤ WithZero.exp (-κ) := by
  classical
  have hC := Risch.AlgC.M3.baseChange_rat inp.C
  have : Fact (Irreducible (inp.C.baseChange ℚ).toPolyK) := ⟨by rw [hC]; exact Fact.out⟩
  have hx : Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck) (xF (inp.C.baseChange ℚ)) = embR R (xF inp.C) := by
    rw [Risch.GC.K.xF_eq_algebraMap, Risch.AlgC.M2.embRK_poly, embR_x, Polynomial.eval₂_X]
  have hy : Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck) (yF (inp.C.baseChange ℚ)) = embR R (yF inp.C) := by
    rw [Risch.AlgC.M2.embRK_y, embR_y]
  have hβ' : ∀ c : Fin r → ℚ, ∑ j, (algebraMap ℚ Ck) (c j) * β j = 0 → ∀ j, c j = 0 := by
    intro c hc
    refine (Fintype.linearIndependent_iff.1 hβ) c ?_
    simpa [Algebra.smul_def] using hc
  have H := Risch.AlgC.M3.curve_transport hC (Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck)) (embR R) hx hy
    (fun C φ => ∀ [Fact (Irreducible C.toPolyK)] (w : Risch.GC.K.InfPlace C) (c : Fin r → Fin C.n → ℚ[X])
      (κ : ℤ), ∑ j, algebraMap Ck L (β j) * φ (∑ k, algebraMap (RatFunc ℚ) (FF C)
        (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF C ^ (k : ℕ)) ≠ 0 →
      (∀ (q : DPlace Ck L) (e : ℕ), (1 ≤ e ∧ ∀ (a' : FF C) (j : ℤ), a' ≠ 0 →
        Risch.GC.K.Place.val C (.inr w) a' = WithZero.exp (-j) → (q.φ (φ a')).order = (e : ℤ) * j) →
        (e : ℤ) * κ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * φ (∑ k, algebraMap (RatFunc ℚ) (FF C)
          (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF C ^ (k : ℕ)))).order) →
      ∀ j, Risch.GC.K.Place.val C (.inr w) (∑ k, algebraMap (RatFunc ℚ) (FF C)
        (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF C ^ (k : ℕ)) ≤ WithZero.exp (-κ))
    (fun w c κ hu h => Risch.AlgC.M2.cl_infK3 ℚ hS R (algebraMap ℚ Ck) w β hβ' c κ hu h)
  intro j
  have := H w c κ hu (fun q e hD => h q e (by unfold DOver; rw [← Risch.K0.Wrap.placeVal_eq]; exact hD)) j
  rwa [Risch.K0.Wrap.placeVal_eq] at this
end Risch.AlgC.M1
end


section
namespace Risch.AlgC.M1
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]
set_option quotPrecheck false in
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
/-- **M3-K1-dplace_of_emb (`dplace_of_emb`; source: M1-S25-2 [a place of 'L' over 'P' for every embedding of 'P''s residue field]).** Generated K1 text (ADR 0060 part 2). -/
theorem dplace_of_emb3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L)
    (v : HeightOneSpectrum (OC inp.C)) (σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q (.inl v) e ∧ (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
      ∀ c : OC inp.C, (0 : WithTop ℤ) ≤ (q.φ (embR R c)).orderTop ∧
        (q.φ (embR R c)).coeff 0 = σ (Ideal.Quotient.mk _ c) := by
  classical
  have hC := Risch.AlgC.M3.baseChange_rat inp.C
  have : Fact (Irreducible (inp.C.baseChange ℚ).toPolyK) := ⟨by rw [hC]; exact Fact.out⟩
  have hx : Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck) (xF (inp.C.baseChange ℚ)) = embR R (xF inp.C) := by
    rw [Risch.GC.K.xF_eq_algebraMap, Risch.AlgC.M2.embRK_poly, embR_x, Polynomial.eval₂_X]
  have hy : Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck) (yF (inp.C.baseChange ℚ)) = embR R (yF inp.C) := by
    rw [Risch.AlgC.M2.embRK_y, embR_y]
  have H := Risch.AlgC.M3.curve_transport hC (Risch.AlgC.M2.embRK ℚ R (algebraMap ℚ Ck)) (embR R) hx hy
    (fun C φ => ∀ [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (Risch.GC.K.OC C))
      (σ : (Risch.GC.K.OC C ⧸ v.asIdeal) →+* Ck),
      ∃ (q : DPlace Ck L) (e : ℕ), (1 ≤ e ∧ ∀ (a' : FF C) (j : ℤ), a' ≠ 0 →
        Risch.GC.K.Place.val C (.inl v) a' = WithZero.exp (-j) → (q.φ (φ a')).order = (e : ℤ) * j) ∧
        (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
        ∀ c : Risch.GC.K.OC C, (0 : WithTop ℤ) ≤ (q.φ (φ c)).orderTop ∧
          (q.φ (φ c)).coeff 0 = σ (Ideal.Quotient.mk _ c))
    (fun v σ => Risch.AlgC.M2.dplace_of_embK3 ℚ hS R (algebraMap ℚ Ck) v σ (fun c =>
      RingHom.congr_fun (Subsingleton.elim (σ.comp ((Ideal.Quotient.mk _).comp
        ((algebraMap _ _).comp Polynomial.C))) (algebraMap ℚ Ck)) c))
  obtain ⟨q, e, hD, h1, h2⟩ := H v σ.toRingHom
  exact ⟨q, e, by unfold DOver; rw [← Risch.K0.Wrap.placeVal_eq]; exact hD, h1, h2⟩
end Risch.AlgC.M1
end

