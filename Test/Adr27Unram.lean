import Risch.JacK.Unram

/-!
# ADR 0027 K6 (F7): sanity test of the unramified model on `iQ2` at `p = 3`

`iQ2`'s residue divisor `D = (x² − 32x + 56, …)` has `ū_D = x² + x + 2`, irreducible over `F_3`:
its points have `x̄ ∈ F_9 \ F_3`, a degree-2 disc (the K6 review's H-1 example). The model
`𝒪₂ = ℤ_3[θ]`, `θ` a root of `u_D` in `ℚ̄_3` (so the disc centre is `D`'s point), is built by
`Gen.ofIrreducible`, and is a complete local ring. From the `iQ2` spike (2026-11-15).
-/

namespace Risch.JacK.Unram.IQ2

open Polynomial

local notation "𝕂3" => PadicAlgCl 3
local notation "ψ3" => algebraMap ℤ_[3] (PadicAlgCl 3)

/-- `u_D = x² − 32x + 56` over `ℤ_3` (the residue divisor of `iQ2`; `ū_D = x² + x + 2`). -/
noncomputable def uD : ℤ_[3][X] := X ^ 2 - C 32 * X + C 56

lemma uD_monic : uD.Monic := by unfold uD; monicity!

lemma uD_natDegree : uD.natDegree = 2 := by unfold uD; compute_degree!

lemma uD_irred : Irreducible (uD.map (PadicInt.toZMod : ℤ_[3] →+* ZMod 3)) := by
  have he : uD.map (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) = X ^ 2 - C 32 * X + C 56 := by
    simp [uD, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_ofNat]
  rw [he]
  have hd : (X ^ 2 - C (32 : ZMod 3) * X + C 56).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x => ?_
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  fin_cases x <;> decide

/-- `θ`: a root of `u_D` in `ℚ̄_3` (a point of `D`). -/
lemma exists_theta : ∃ θ : 𝕂3, (uD.map ψ3).eval θ = 0 := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (uD.map ψ3) (by
    rw [degree_map_eq_of_injective psi_injective, degree_eq_natDegree
      uD_monic.ne_zero, uD_natDegree]; decide)
  exact ⟨θ, hθ⟩

/-- **The model `𝒪₂ = ℤ_3[θ]` at `D`'s degree-2 point** (`x̄ ∈ F_9 \ F_3`). -/
noncomputable def G : Gen 3 uD.natDegree :=
  Gen.ofIrreducible uD_monic uD_irred (Classical.choose_spec exists_theta)

example : IsLocalRing G.R := inferInstance
example : IsAdicComplete (IsLocalRing.maximalIdeal G.R) G.R := inferInstance

/-- The model has degree 2 (`x̄ ∈ F_9 \ F_3`). -/
example : uD.natDegree = 2 := uD_natDegree

end Risch.JacK.Unram.IQ2
