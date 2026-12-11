import Risch.AlgC.M4.P7.LiftRiemP

/-!
# ADR 0062 P7 (A2, step 8): transport of points and orders along a field map `ι : T₁ → T₂`

`overPlσP_map_iff`: `ι(P)` is over `v` (through `ι ∘ τ`) iff `P` is (through `τ`). `ordP_map`: orders at smooth points
of the curve, affine (`ordAff_mapP`) and at infinity (through `ordInf_eq` and the branch's image), are unchanged.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 ordInfDatum)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
variable {T₁ T₂ : Type} [Field T₁] [Field T₂] (τ : K →+* T₁) (ι : T₁ →+* T₂)

theorem evKσ_map {n : ℕ} (b : Fin n → K[X]) (ξ η : T₁) :
    evKσ (ι.comp τ) b (ι ξ) (ι η) = ι (evKσ τ b ξ η) := by
  simp only [evKσ, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.hom_eval₂]

theorem overPlσP_map_iff (v : Place C) (P : PtK3 T₁) :
    OverPlσP (ι.comp τ) C v (mapPt ι P) ↔ OverPlσP τ C v P := by
  have hinj : Function.Injective ι := ι.injective
  have hF : ∀ a : K[X][X], a.map (mapRingHom (ι.comp τ)) = (a.map (mapRingHom τ)).map (mapRingHom ι) := fun a => by
    rw [Polynomial.map_map, mapRingHom_comp]
  rcases v with v | w <;> rcases P with ⟨ξ, η⟩ | u
  · show (evalAt _ (ι ξ) (ι η) = 0 ∧ _) ↔ (evalAt _ ξ η = 0 ∧ _)
    rw [hF, evalAt_map, map_eq_zero_iff _ hinj]
    refine and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun b => forall_congr' fun _ =>
      forall_congr' fun _ => ?_)
    rw [evKσ_map, map_eq_zero_iff _ hinj]
  · exact Iff.rfl
  · exact Iff.rfl
  · show ((topF C.n _).IsRoot (ι u) ∧ _) ↔ ((topF C.n _).IsRoot u ∧ _)
    rw [hF, topF_mapP, IsRoot, IsRoot, eval_map, eval₂_at_apply, map_eq_zero_iff _ hinj]
    refine and_congr Iff.rfl (forall_congr' fun P => forall_congr' fun _ => ?_)
    rw [← Polynomial.hom_eval₂, map_eq_zero_iff _ hinj]

theorem order_map_inj (f : PowerSeries T₁) : (PowerSeries.map ι f).order = f.order := by
  refine le_antisymm ?_ (PowerSeries.le_order_map ι)
  induction h : f.order using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, PowerSeries.order_zero] at h; exact ENat.top_ne_coe n h
    have hc := PowerSeries.coeff_order hf0
    rw [h, ENat.toNat_coe] at hc
    refine PowerSeries.order_le n ?_
    rw [PowerSeries.coeff_map]
    exact (map_ne_zero_iff _ ι.injective).2 hc

theorem bivOfVec_mapG {n : ℕ} (b : Fin n → T₁[X]) :
    (bivOfVec b).map (mapRingHom ι) = bivOfVec fun k => (b k).map ι := by
  simp only [bivOfVec, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem vStar_map {n : ℕ} (M : ℕ) (b : Fin n → T₁[X]) (U : PowerSeries T₁) :
    vStar M (fun k => (b k).map ι) (PowerSeries.map ι U) = PowerSeries.map ι (vStar M b U) := by
  simp only [vStar, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [reflect_map, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  · ext c; simp
  · simp

/-- **Orders are unchanged by a field map** (at a point of the curve, smooth over `T₁`). -/
theorem ordP_map (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsmT : SmoothProjP C.n (C.toPoly.map (mapRingHom τ))) (b : Fin C.n → K[X]) (P : PtK3 T₁)
    (hon : onCurveP C.n (C.toPoly.map (mapRingHom τ)) P) :
    ordP C.n (C.toPoly.map (mapRingHom (ι.comp τ))) (fun k => (b k).map (ι.comp τ)) (mapPt ι P) =
      ordP C.n (C.toPoly.map (mapRingHom τ)) (fun k => (b k).map τ) P := by
  set G := C.toPoly.map (mapRingHom τ) with hG
  have hGι : C.toPoly.map (mapRingHom (ι.comp τ)) = G.map (mapRingHom ι) := by
    rw [hG, Polynomial.map_map, mapRingHom_comp]
  have hbι : (fun k => (b k).map (ι.comp τ)) = fun k => ((b k).map τ).map ι := by
    funext k; rw [Polynomial.map_map]
  rw [hGι, hbι]
  rcases P with ⟨ξ, η⟩ | u
  · show Risch.G5.ofENat (ordAff _ (bivOfVec _) (ι ξ) (ι η)) = Risch.G5.ofENat (ordAff _ (bivOfVec _) ξ η)
    rw [← bivOfVec_mapG ι, ordAff_mapP ι G _ ξ η hon (hsmT.1 ξ η hon)]
  · show ordInfDatum (infDatumP C.n (G.map (mapRingHom ι))) (fun k => ((b k).map τ).map ι) (ι u) =
      ordInfDatum (infDatumP C.n G) (fun k => (b k).map τ) u
    set M := Finset.univ.sup fun k : Fin C.n => ((b k).map τ).natDegree + k
    have hM : ∀ k : Fin C.n, ((b k).map τ).natDegree + k ≤ M := fun k =>
      Finset.le_sup (f := fun k : Fin C.n => ((b k).map τ).natDegree + k) (Finset.mem_univ k)
    have hMι : ∀ k : Fin C.n, (((b k).map τ).map ι).natDegree + k ≤ M := fun k =>
      (Nat.add_le_add_right natDegree_map_le _).trans (hM k)
    have hsepG : (topF C.n G).Separable := by rw [hG, topF_mapP]; exact hsq.map
    have h0 : evalAt (Fst C.n G) 0 u = 0 := by rw [evalAt, Fst_map_eval_zero]; exact hon
    have hy : evalAt (derivative (Fst C.n G)) 0 u ≠ 0 := by
      rw [evalAt, ← derivative_map, Fst_map_eval_zero]
      exact Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsepG hon
    have hbr : brInf C.n (G.map (mapRingHom ι)) (ι u) = PowerSeries.map ι (brInf C.n G u) := by
      rw [brInf, brInf, ← Fst_map, show (0 : T₂) = ι 0 from (map_zero ι).symm, brY_mapP ι (Fst C.n G) 0 u h0 hy]
    rw [ordInf_eq C.n _ (ι u) M _ hMι, ordInf_eq C.n _ u M _ hM, hbr, vStar_map, order_map_inj]

end Risch.AlgC.M4.P7
