import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# ADR 0065 C5b-2, amendment B1.1: the reduced characteristic polynomial splits off A's tube

Over a field `F`, in a finite-dimensional commutative `F`-algebra `A`: let `ε` be a nonzero idempotent whose ideal
`εA` is `F·ε` (rank one), `θ` act on it as `λ` (`θε = λε`), and `θ − λ` be invertible on `(1 − ε)A`
(`(θ − λ)η = 1 − ε`). Then `χ_θ = (X − λ)·G` with `G(λ) ≠ 0`: `A = εA ⊕ (1 − ε)A` is `θ`-stable, `θ = λ` on the
first summand (dimension 1), and `θ − λ` is invertible on the second.
-/

open Polynomial

namespace Risch.GC.C5b

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A] [FiniteDimensional F A]

/-- **B1.1.** -/
theorem charpoly_tube_split (ε θ η : A) (lam : F) (hε : ε * ε = ε) (hε0 : ε ≠ 0)
    (hrk : ∀ u : A, ∃ c : F, u * ε = c • ε) (hθ : θ * ε = lam • ε)
    (hsep : (θ - algebraMap F A lam) * η = 1 - ε) :
    ∃ G : F[X], (Algebra.lmul F A θ).charpoly = (X - C lam) * G ∧ G.eval lam ≠ 0 := by
  classical
  set P := Algebra.lmul F A ε
  set V₁ := LinearMap.range P
  set V₂ := LinearMap.ker P
  -- the decomposition `A = εA ⊕ (1 − ε)A`
  have hcompl : IsCompl V₁ V₂ := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro w ⟨u, rfl⟩ hw
      change ε * (ε * u) = 0 at hw
      change ε * u = 0
      rwa [← mul_assoc, hε] at hw
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have : v = ε * v + (1 - ε) * v := by ring
      rw [this]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      change ε * ((1 - ε) * v) = 0
      rw [← mul_assoc, mul_sub, mul_one, hε, sub_self, zero_mul]
  -- `θ` preserves both summands
  have h₁ : ∀ x ∈ V₁, θ * x ∈ V₁ := by
    rintro _ ⟨u, rfl⟩; exact ⟨θ * u, by change ε * (θ * u) = θ * (ε * u); ring⟩
  have h₂ : ∀ x ∈ V₂, θ * x ∈ V₂ := by
    intro x hx
    change ε * x = 0 at hx
    change ε * (θ * x) = 0
    rw [mul_left_comm, hx, mul_zero]
  set L := Algebra.lmul F A θ
  set L₁ : V₁ →ₗ[F] V₁ := L.restrict h₁
  set L₂ : V₂ →ₗ[F] V₂ := L.restrict h₂
  set e := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
  have hconj : e.conj (L₁.prodMap L₂) = L := by
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply]
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply]
    change θ * x + θ * y = θ * (x + y)
    ring
  have hsplit : L.charpoly = L₁.charpoly * L₂.charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
  -- `V₁ = F·ε` has dimension 1, and `θ = λ` there
  have hV₁ : Module.finrank F V₁ = 1 := by
    have : V₁ = Submodule.span F {ε} := by
      apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        obtain ⟨c, hc⟩ := hrk u
        change ε * u ∈ _
        rw [mul_comm, hc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨ε, by change ε * ε = ε; exact hε⟩
    rw [this, finrank_span_singleton hε0]
  have hL₁ : L₁ - lam • 1 = 0 := by
    refine LinearMap.ext fun ⟨_, u, rfl⟩ => Subtype.ext ?_
    change θ * (ε * u) - lam • (ε * u) = 0
    rw [← mul_assoc, hθ, smul_mul_assoc, sub_self]
  have hch₁ : L₁.charpoly = X - C lam := by
    have h := LinearMap.charpoly_sub_smul L₁ lam
    rw [hL₁, LinearMap.charpoly_zero, hV₁, pow_one] at h
    have := congrArg (fun q : F[X] => q.comp (X - C lam)) h
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] at this
    exact this.symm
  refine ⟨L₂.charpoly, by rw [hsplit, hch₁], ?_⟩
  -- `θ − λ` is invertible on `V₂`, with inverse multiplication by `η`
  have hη : ∀ x ∈ V₂, η * x ∈ V₂ := by
    intro x hx
    change ε * x = 0 at hx
    change ε * (η * x) = 0
    rw [mul_left_comm, hx, mul_zero]
  set H : V₂ →ₗ[F] V₂ := (Algebra.lmul F A η).restrict hη
  have hinv : (algebraMap F (Module.End F V₂) lam - L₂) * (-H) = 1 := by
    refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    change ε * x = 0 at hx
    change lam • (-(η * x)) - θ * (-(η * x)) = x
    have : lam • (-(η * x)) - θ * (-(η * x)) = ((θ - algebraMap F A lam) * η) * x := by
      rw [Algebra.smul_def]; ring
    rw [this, hsep, sub_mul, one_mul, hx, sub_zero]
  rw [LinearMap.eval_charpoly]
  intro h0
  have h1 := congrArg LinearMap.det hinv
  rw [map_mul, map_one, h0, zero_mul] at h1
  exact zero_ne_one h1

end Risch.GC.C5b
