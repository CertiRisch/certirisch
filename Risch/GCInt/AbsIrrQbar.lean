import Risch.GCInt.AbsIrr

/-!
# ADR 0032 stage GI2: GI-S1 over `ℚ̄` (amendment A1)

A checked curve's `f` stays irreducible over `ℚ̄(x)`. Suppose `f = g·h` over `ℚ̄(x)`, `g` irreducible
monic with `0 < deg g < n`. In `E = ℚ̄(x)[Y]/(g)` with `y′ = root g`, take a number field `ℚ(θ)`
containing every constant of `g`, and count the degree of `K⟮y′, θ′⟯` over `K = ℚ(x)` twice:
* through `K⟮y′⟯ ≅ FF C`: `n · deg m` (`irreducible_map_FF` keeps `m = minpoly θ` irreducible);
* through `K⟮θ′⟯`: at most `deg m · deg g`, since `y′` is a root of `g`, whose coefficients lie in
  `K⟮θ′⟯`.
So `n ≤ deg g`, a contradiction.
-/

set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace Risch.GCInt

open Risch.GC

/-! ## The function-field tower: an irreducible `m` over `ℚ` stays irreducible over `K⟮y⟯` -/

section Tower

variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E] [Algebra ℚ E]

/-- If `K⟮y⟯ ≃ₐ FF` and `m` stays irreducible over `FF`, then `θ` (a root of `m`) has degree
`deg m` over `K⟮y⟯`, so `K⟮y, θ⟯` has degree `[K⟮y⟯ : K] · deg m` over `K`. -/
lemma finrank_adjoin_pair_eq {y θ : E} (hy : IsIntegral K y) {m : ℚ[X]} (hmon : m.Monic)
    (hirr : Irreducible (m.map (algebraMap ℚ K⟮y⟯))) (hθ : aeval θ m = 0) :
    Module.finrank K (K⟮y⟯⟮θ⟯.restrictScalars K) = Module.finrank K K⟮y⟯ * m.natDegree := by
  have hrat : ∀ a : ℚ, algebraMap K⟮y⟯ E (algebraMap ℚ K⟮y⟯ a) = algebraMap ℚ E a := fun a => by
    simp only [eq_ratCast, map_ratCast]
  have hroot : aeval θ (m.map (algebraMap ℚ K⟮y⟯)) = 0 := by
    rw [aeval_def, eval₂_map, ← hθ, aeval_def]
    congr 1
    exact RingHom.ext hrat
  have hint : IsIntegral K⟮y⟯ θ := ⟨_, hmon.map _, hroot⟩
  have hmin : minpoly K⟮y⟯ θ = m.map (algebraMap ℚ K⟮y⟯) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (hmon.map _)).symm
  have h1 : Module.finrank K⟮y⟯ K⟮y⟯⟮θ⟯ = m.natDegree := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_map]
  change Module.finrank K K⟮y⟯⟮θ⟯ = _
  rw [← Module.finrank_mul_finrank K K⟮y⟯ K⟮y⟯⟮θ⟯, h1]

/-- Through `K⟮θ⟯`: `θ` a root of `m ∈ ℚ[Z]`, and `y` a root of a monic `G` with coefficients in
`K⟮θ⟯` give `[K⟮θ, y⟯ : K] ≤ deg m · deg G`. -/
lemma finrank_adjoin_pair_le {θ y : E} {m : ℚ[X]} (hmon : m.Monic) (hθ : aeval θ m = 0) {G : E[X]}
    (hG : G.Monic) (hcoef : ∀ i, G.coeff i ∈ K⟮θ⟯) (hy : G.eval y = 0) :
    Module.finrank K (K⟮θ⟯⟮y⟯.restrictScalars K) ≤ m.natDegree * G.natDegree := by
  have hrat : ∀ a : ℚ, algebraMap K E (algebraMap ℚ K a) = algebraMap ℚ E a := fun a => by
    simp only [eq_ratCast, map_ratCast]
  have hroot : aeval θ (m.map (algebraMap ℚ K)) = 0 := by
    rw [aeval_def, eval₂_map, ← hθ, aeval_def]
    congr 1
    exact RingHom.ext hrat
  have hθi : IsIntegral K θ := ⟨_, hmon.map _, hroot⟩
  have h1 : Module.finrank K K⟮θ⟯ ≤ m.natDegree := by
    rw [IntermediateField.adjoin.finrank hθi]
    have := natDegree_le_natDegree (minpoly.min K θ (hmon.map (algebraMap ℚ K)) hroot)
    rwa [natDegree_map] at this
  have hl : G ∈ Polynomial.lifts (algebraMap K⟮θ⟯ E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨G.coeff i, hcoef i⟩, rfl⟩
  obtain ⟨G₀, hG₀, hdeg, hG₀m⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hG
  have hy0 : aeval y G₀ = 0 := by rw [aeval_def, ← eval_map, hG₀, hy]
  have hyi : IsIntegral K⟮θ⟯ y := ⟨G₀, hG₀m, hy0⟩
  have h2 : Module.finrank K⟮θ⟯ K⟮θ⟯⟮y⟯ ≤ G.natDegree := by
    rw [IntermediateField.adjoin.finrank hyi]
    have hn : G₀.natDegree = G.natDegree := by
      rw [← hG₀]; exact (natDegree_map_eq_of_injective (algebraMap K⟮θ⟯ E).injective _).symm
    rw [← hn]
    exact natDegree_le_natDegree (minpoly.min K⟮θ⟯ y hG₀m hy0)
  change Module.finrank K K⟮θ⟯⟮y⟯ ≤ _
  rw [← Module.finrank_mul_finrank K K⟮θ⟯ K⟮θ⟯⟮y⟯]
  exact Nat.mul_le_mul h1 h2

end Tower

end Risch.GCInt
