import Risch.AlgC.M4.P6.PrinSub
import Risch.AlgC.M4.P6.RiemHelp
import Risch.AlgC.M3.OrdBound3

/-!
# ADR 0062 P6 (C, item (e)): Frobenius on P's model

For `F̄` and `b` with coefficients in `𝔽_p`, Frobenius (`frobPt3`) preserves the curve (`onCurveP_frob`) and the orders
(`ordP_frob`, through `ordAff_mapP` and `ordInf_mapP` with `φ = frobenius`, which fixes `F̄` and `b`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [ExpChar K p]

lemma frob_comp_algebraMap : (frobenius K p).comp (algebraMap (ZMod p) K) = algebraMap (ZMod p) K :=
  RingHom.ext fun a => by simp [frobenius_def, ← map_pow, ZMod.pow_card]

lemma map_frob_fixed (q : (ZMod p)[X]) : (q.map (algebraMap (ZMod p) K)).map (frobenius K p) =
    q.map (algebraMap (ZMod p) K) := by
  rw [Polynomial.map_map, frob_comp_algebraMap]

lemma mapB_frob_fixed (F : (ZMod p)[X][X]) :
    (F.map (mapRingHom (algebraMap (ZMod p) K))).map (mapRingHom (frobenius K p)) =
      F.map (mapRingHom (algebraMap (ZMod p) K)) := by
  rw [Polynomial.map_map, mapRingHom_comp, frob_comp_algebraMap]

variable (n : ℕ) (F : (ZMod p)[X][X])

local notation "FK" => F.map (mapRingHom (algebraMap (ZMod p) K))

lemma onCurveP_frob (P : PtK3 K) : onCurveP n FK (frobPt3 p P) ↔ onCurveP n FK P := by
  rcases P with ⟨ξ, η⟩ | u
  · show evalAt FK (frobenius K p ξ) (frobenius K p η) = 0 ↔ evalAt FK ξ η = 0
    have h := evalAt_mapP (frobenius K p) FK ξ η
    rw [mapB_frob_fixed] at h
    rw [h, map_eq_zero_iff _ (frobenius_inj K p)]
  · show (topF n FK).IsRoot (frobenius K p u) ↔ (topF n FK).IsRoot u
    have h := topF_mapP (frobenius K p) n FK
    rw [mapB_frob_fixed] at h
    have e : (topF n FK).eval (frobenius K p u) = frobenius K p ((topF n FK).eval u) := by
      conv_lhs => rw [h]
      rw [eval_map, eval₂_at_apply]
    rw [IsRoot, IsRoot, e, map_eq_zero_iff _ (frobenius_inj K p)]

/-- **Frobenius preserves the orders.** -/
theorem ordP_frob (hsm : SmoothProjP n FK) (hsep : (topF n FK).Separable) (b : Fin n → (ZMod p)[X])
    (P : PtK3 K) (hP : onCurveP n FK P) :
    ordP n FK (fun i => (b i).map (algebraMap (ZMod p) K)) (frobPt3 p P) =
      ordP n FK (fun i => (b i).map (algebraMap (ZMod p) K)) P := by
  rcases P with ⟨ξ, η⟩ | u
  · show Risch.G5.ofENat (ordAff _ _ (frobenius K p ξ) (frobenius K p η)) = Risch.G5.ofENat (ordAff _ _ ξ η)
    have h := ordAff_mapP (frobenius K p) FK (bivOfVec fun i => (b i).map (algebraMap (ZMod p) K)) ξ η hP
      (hsm.1 ξ η hP)
    rw [mapB_frob_fixed, bivOfVec_map, mapB_frob_fixed] at h
    rw [bivOfVec_map, h]
  · show ordInfDatum _ _ (frobenius K p u) = ordInfDatum _ _ u
    have hs : (derivative (topF n FK)).eval u ≠ 0 := Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id K) hsep hP
    set M := ∑ k : Fin n, ((b k).map (algebraMap (ZMod p) K)).natDegree + n
    have hM : ∀ k : Fin n, ((b k).map (algebraMap (ZMod p) K)).natDegree + k ≤ M := fun k => by
      have h1 := Finset.single_le_sum (f := fun k : Fin n => ((b k).map (algebraMap (ZMod p) K)).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have := k.2
      omega
    have h := ordInf_mapP (frobenius K p) n FK u hP hs M _ hM
    rw [mapB_frob_fixed] at h
    simp only [map_frob_fixed] at h
    exact h

end Risch.AlgC.M4.P6
