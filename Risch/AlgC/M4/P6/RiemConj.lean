import Risch.AlgC.M4.P6.RiemHelp

/-!
# ADR 0062 P6: Riemann's inequality on P, conjugation

For `σ : L →ₐ[k] K` (`L = k(ξ', η')`, a class representative's field):
- `ordAff_transfer`: the affine order over `L` at `(ξ', η')` equals the order over `K` at `(σ ξ', σ η')`;
- `oqP_conj`: `oqP` is invariant under `ConjK` (root multiplicities under injective maps);
- `vStar_order_transfer`: the order of `vStar` at the branch at infinity transfers the same way.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial IntermediateField Risch.GC Risch.AlgC.M3 Risch.G5

variable {K L k : Type} [Field K] [Field L] [Field k] [Algebra k K] [Algebra k L]


/-- **Affine orders transfer** along `σ : L →ₐ[k] K` at a point of the curve over `K` where it is smooth. -/
theorem ordAff_transfer (σ : L →ₐ[k] K) (F b : k[X][X]) (x y : L)
    (h0 : evalAt (F.map (mapRingHom (algebraMap k K))) (σ x) (σ y) = 0)
    (hsm : evalAt (dXL (F.map (mapRingHom (algebraMap k K)))) (σ x) (σ y) ≠ 0 ∨ evalAt (derivative (F.map (mapRingHom (algebraMap k K)))) (σ x) (σ y) ≠ 0) :
    ordAff (F.map (mapRingHom (algebraMap k L))) (b.map (mapRingHom (algebraMap k L))) x y = ordAff (F.map (mapRingHom (algebraMap k K))) (b.map (mapRingHom (algebraMap k K))) (σ x) (σ y) := by
  have hF := map_algHom_biv σ F
  rw [← hF] at h0 hsm
  have h0L : evalAt (F.map (mapRingHom (algebraMap k L))) x y = 0 := by
    have e : evalAt ((F.map (mapRingHom (algebraMap k L))).map (mapRingHom (σ : L →+* K))) (σ x) (σ y) =
        σ (evalAt (F.map (mapRingHom (algebraMap k L))) x y) := evalAt_mapP (σ : L →+* K) _ x y
    rw [e] at h0; exact (map_eq_zero_iff _ σ.toRingHom.injective).1 h0
  exact (ordAff_algHom σ F b x y h0L (smooth_of_map (σ : L →+* K) _ x y hsm)).symm

/-- **`oqP` is invariant under conjugation.** -/
theorem oqP_conj [DecidableEq K] (F : k[X][X]) (q : k[X]) {ξ η ξ' η' : K} (h : ConjK k ξ η ξ' η') :
    oqP (F.map (mapRingHom (algebraMap k K))) (q.map (algebraMap k K)) ξ' η' =
      oqP (F.map (mapRingHom (algebraMap k K))) (q.map (algebraMap k K)) ξ η := by
  have key : ∀ τ : k⟮ξ, η⟯ →ₐ[k] K,
      oqP (F.map (mapRingHom (algebraMap k K))) (q.map (algebraMap k K))
        (τ ⟨ξ, mem_adj_left k ξ η⟩) (τ ⟨η, mem_adj_right k ξ η⟩) =
      ((q.map (algebraMap k k⟮ξ, η⟯)).rootMultiplicity ⟨ξ, mem_adj_left k ξ η⟩ *
        ((F.map (mapRingHom (algebraMap k k⟮ξ, η⟯))).map (evalRingHom ⟨ξ, mem_adj_left k ξ η⟩)).rootMultiplicity
          ⟨η, mem_adj_right k ξ η⟩ : ℕ) := by
    intro τ
    rw [oqP, ← map_algHom_poly τ q, ← map_algHom_biv τ F]
    congr 2
    · exact (eq_rootMultiplicity_map τ.toRingHom.injective _).symm
    · have : ((F.map (mapRingHom (algebraMap k k⟮ξ, η⟯))).map (mapRingHom (τ : k⟮ξ, η⟯ →+* K))).map
            (evalRingHom (τ ⟨ξ, mem_adj_left k ξ η⟩)) =
          ((F.map (mapRingHom (algebraMap k k⟮ξ, η⟯))).map (evalRingHom ⟨ξ, mem_adj_left k ξ η⟩)).map
            (τ : k⟮ξ, η⟯ →+* K) := by
        ext i : 1
        simp only [coeff_map, coe_evalRingHom, coe_mapRingHom, Polynomial.eval_map]
        exact (Polynomial.eval₂_at_apply (τ : k⟮ξ, η⟯ →+* K) _).trans (by rw [Polynomial.eval_map])
      rw [this]
      exact (eq_rootMultiplicity_map τ.toRingHom.injective _).symm
  obtain ⟨σ, hξ, hη⟩ := h
  have h1 := key σ
  have h2 := key (k⟮ξ, η⟯).val
  rw [hξ, hη] at h1
  rw [h1, ← h2]
  rfl

/-- **The order of `vStar` at the branch at infinity transfers** along `σ : L →ₐ[k] K`. -/
theorem vStar_order_transfer (σ : L →ₐ[k] K) (N : ℕ) (F : k[X][X]) (u : L)
    (hu : (topF N (F.map (mapRingHom (algebraMap k K)))).IsRoot (σ u)) (hs : (topF N (F.map (mapRingHom (algebraMap k K)))).Separable) {n : ℕ} (M : ℕ) (b : Fin n → k[X]) :
    (vStar M (fun i => (b i).map (algebraMap k L)) (brInf N (F.map (mapRingHom (algebraMap k L))) u)).order =
      (vStar M (fun i => (b i).map (algebraMap k K)) (brInf N (F.map (mapRingHom (algebraMap k K))) (σ u))).order := by
  have hF := map_algHom_biv σ F
  rw [← hF, topF_mapP] at hu hs
  have huL : (topF N (F.map (mapRingHom (algebraMap k L)))).IsRoot u := by
    have e : ((topF N (F.map (mapRingHom (algebraMap k L)))).map (σ : L →+* K)).eval (σ u) =
        σ ((topF N (F.map (mapRingHom (algebraMap k L)))).eval u) := by
      rw [eval_map]; exact Polynomial.eval₂_at_apply (σ : L →+* K) _
    rw [IsRoot, e] at hu
    exact (map_eq_zero_iff _ σ.toRingHom.injective).1 hu
  have hsL : (derivative (topF N (F.map (mapRingHom (algebraMap k L))))).eval u ≠ 0 :=
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id L) ((Polynomial.separable_map (σ : L →+* K)).1 hs) huL
  have e : brInf N ((F.map (mapRingHom (algebraMap k L))).map (mapRingHom (σ : L →+* K))) (σ u) =
      PowerSeries.map (σ : L →+* K) (brInf N (F.map (mapRingHom (algebraMap k L))) u) :=
    brInf_mapP (σ : L →+* K) N _ u huL hsL
  rw [← hF, e]
  have hb : (fun i => (b i).map (algebraMap k K)) = fun i => ((b i).map (algebraMap k L)).map (σ : L →+* K) := by
    funext i; rw [map_algHom_poly]
  rw [hb, vStar_map, order_map_field]

end Risch.AlgC.M4.P6
