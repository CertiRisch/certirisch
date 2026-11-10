import Risch.Structure.CC.Step
import Risch.DifferentialAlgebra.Restrict

/-!
# CC_9_3_1: the bridge from a level of `L` to the model `K(t)`

The closure and the model equivalence for one step, carried to CC's primitive and exp steps
stated in `L` (`bridge_prim`, `bridge_exp`). `B` is a `D`-stable intermediate field of `L` over `C` (a
level `below x θ i`), `θ` a log over it, transcendental, and `L`'s constants are `C`. Then
`E = B⟮θ⟯` is the model `B(t)` (`exists_monomialExt_equiv`), with no new constants, and CC-1
(log) transfers.
-/

namespace Risch.CC

open Polynomial
open scoped Differential

section Bridge

variable {C L : Type*} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **Stage 1: the level `E = B⟮θ⟯` is the model** (any monomial `θ′ = η(θ)`: log `η = Daᵢ/aᵢ`, exp
`η = Daᵢ·X`). -/
theorem bridge_model (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (B : IntermediateField C L) (hB : ∀ y ∈ B, y′ ∈ B) (θ : L) (η : B[X])
    (hθ : θ′ = aeval θ η) (htr : Transcendental B θ) :
    letI := restrictDifferential B hB
    letI := differentialAlgebra_restrict_top B hB
    ∃ (hE : ∀ y ∈ IntermediateField.adjoin B {θ}, y′ ∈ IntermediateField.adjoin B {θ}),
      letI := restrictDifferential (IntermediateField.adjoin B {θ}) hE
      ∃ e : MonomialExt B η ≃ₐ[B] IntermediateField.adjoin B {θ},
        ((e MonomialExt.t : L) = θ) ∧ (∀ y, e y′ = (e y)′) ∧
        ModelNoNewConstants η := by
  letI := restrictDifferential B hB
  letI := differentialAlgebra_restrict_top B hB
  set E := IntermediateField.adjoin B {θ}
  have hθE : θ ∈ E := IntermediateField.subset_adjoin B {θ} rfl
  have hE : ∀ y ∈ E, y′ ∈ E := adjoin_deriv_mem {θ} (fun s hs => by
    rw [Set.mem_singleton_iff.mp hs, hθ, show θ = E.val ⟨θ, hθE⟩ from rfl, aeval_algHom_apply]
    exact (aeval (⟨θ, hθE⟩ : E) η).2)
  refine ⟨hE, ?_⟩
  letI := restrictDifferential E hE
  letI := differentialAlgebra_restrict E hE
  let θE : E := ⟨θ, hθE⟩
  have htrE : Transcendental B θE :=
    (transcendental_algebraMap_iff (A := L) (Subtype.val_injective)).mp htr
  have hgen : IntermediateField.adjoin B {θE} = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have ht : θE′ = aeval θE η := by
    apply Subtype.ext
    rw [show ((aeval θE η : E) : L) = E.val (aeval θE η) from rfl, ← aeval_algHom_apply]
    exact hθ
  obtain ⟨e, het, hed⟩ := exists_monomialExt_equiv θE htrE hgen ht
  refine ⟨e, by rw [het], hed, ?_⟩
  refine (noNewConstants_iff_model θE htrE ht).mp fun y _ hy => ?_
  obtain ⟨c, hc⟩ := hC (y : L) (by simpa using congrArg Subtype.val hy)
  refine ⟨⟨algebraMap C L c, hc ▸ y.2 |> fun _ => IntermediateField.algebraMap_mem B c⟩, ?_⟩
  apply Subtype.ext
  exact hc

/-- `(logDeriv x : L) = logDeriv (x : L)` on a `D`-stable `B`. -/
lemma coe_logDeriv (B : IntermediateField C L) (hB : ∀ y ∈ B, y′ ∈ B) (x : B) :
    letI := restrictDifferential B hB
    ((Differential.logDeriv x : B) : L) = Differential.logDeriv (x : L) := by
  letI := restrictDifferential B hB
  simp only [Differential.logDeriv, IntermediateField.coe_div, coe_restrictDifferential_deriv]

/-- **Stage 2: CC's primitive step, stated in `L`** (`θ′ = η ∈ B`; CC-1 (log) through
`bridge_model`). The log step (`η = Da/a`) and the base (`η = 1`) are its cases. -/
theorem bridge_prim [CharZero C] (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (B : IntermediateField C L) (hB : ∀ y ∈ B, y′ ∈ B) (θ η : L) (hη : η ∈ B)
    (hθ : θ′ = η) (htr : Transcendental B θ)
    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L)
    (hUm : ∀ k, U k ∈ IntermediateField.adjoin B {θ}) (hU : ∀ k, U k ≠ 0)
    (v : L) (hvm : v ∈ IntermediateField.adjoin B {θ})
    (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :
    (∀ k, U k ∈ B) ∧ ∃ (c₁ : C) (v₀ : L), v₀ ∈ B ∧ v = algebraMap C L c₁ * θ + v₀ ∧
      v₀′ + algebraMap C L c₁ * η =
        ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k) := by
  have hcB : CharZero B := charZero_of_injective_algebraMap (algebraMap C B).injective
  letI := restrictDifferential B hB
  letI := differentialAlgebra_restrict_top B hB
  set η₀ : B := ⟨η, hη⟩
  have hθ' : θ′ = aeval θ (Polynomial.C η₀) := by rw [aeval_C]; exact hθ
  obtain ⟨hE, e, het, hed, hnc⟩ := bridge_model hC B hB θ (Polynomial.C η₀) hθ' htr
  letI := restrictDifferential (IntermediateField.adjoin B {θ}) hE
  -- the model's data
  set M := MonomialExt B (Polynomial.C η₀)
  let u : Fin s → M := fun k => e.symm ⟨U k, hUm k⟩
  let w : M := e.symm ⟨v, hvm⟩
  let γB : Fin s → B := fun k => algebraMap C B (γ k)
  have heu : ∀ k, ((e (u k) : IntermediateField.adjoin B {θ}) : L) = U k := fun k => by simp [u]
  have hew : ((e w : IntermediateField.adjoin B {θ}) : L) = v := by simp [w]
  have hu0 : ∀ k, u k ≠ 0 := fun k h => hU k (by rw [← heu k, h, map_zero]; rfl)
  have hγB : LinearIndependent ℚ γB := by
    rw [Fintype.linearIndependent_iff] at hγ ⊢
    intro q hq
    apply hγ q
    apply (algebraMap C B).injective
    rw [map_sum, map_zero, ← hq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [γB, Rat.smul_def, map_mul, map_ratCast]
  -- the equation, pulled back to the model
  have heq : w′ = ∑ k, algebraMap B M (γB k) * ((u k)′ / u k) := by
    apply e.injective
    apply Subtype.ext
    rw [hed, coe_restrictDifferential_deriv, hew]
    simp only [map_sum, map_mul, map_div₀, hed, hv]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_restrictDifferential_deriv, heu k, AlgEquiv.commutes]
    rfl
  obtain ⟨lam, c₁, v₀, hU', hc1, hv', hD⟩ := cc_step_log hnc γB hγB u hu0 w heq
  -- pushed forward to `L`
  have hUL : ∀ k, U k = (lam k : L) := fun k => by
    rw [← heu k, (hU' k).2]
    change ((e (algebraMap B M (lam k)) : IntermediateField.adjoin B {θ}) : L) = _
    rw [AlgEquiv.commutes]; rfl
  obtain ⟨c, hc⟩ := hC (c₁ : L) (by
    rw [← coe_restrictDifferential_deriv B hB c₁, hc1]; rfl)
  refine ⟨fun k => hUL k ▸ (lam k).2, c, v₀, v₀.2, ?_, ?_⟩
  · have hw' : w = algebraMap B M c₁ * MonomialExt.t + algebraMap B M v₀ := hv'
    rw [← hew, hw', map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
    push_cast
    rw [het, hc]
    rfl
  · have := congrArg (fun z : B => (z : L)) hD
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_sum,
      coe_restrictDifferential_deriv, coe_logDeriv B hB] at this
    rw [hc]
    convert this using 2 with k _
    rw [hUL k]
    rfl

/-- **Stage 3: CC's exp step, stated in `L`** (CC-1 (exp) through `bridge_model`). -/
theorem bridge_exp [CharZero C] (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (B : IntermediateField C L) (hB : ∀ y ∈ B, y′ ∈ B) (θ b : L) (hb : b ∈ B)
    (hθ : θ′ = b′ * θ) (htr : Transcendental B θ)
    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L)
    (hUm : ∀ k, U k ∈ IntermediateField.adjoin B {θ}) (hU : ∀ k, U k ≠ 0)
    (v : L) (hvm : v ∈ IntermediateField.adjoin B {θ})
    (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :
    ∃ (lam : Fin s → L) (m : Fin s → ℤ), (∀ k, lam k ∈ B ∧ lam k ≠ 0 ∧ U k = lam k * θ ^ m k) ∧
      v ∈ B ∧ v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (lam k) +
        (∑ k, algebraMap C L (γ k) * (m k : L)) * b′ := by
  have hcB : CharZero B := charZero_of_injective_algebraMap (algebraMap C B).injective
  letI := restrictDifferential B hB
  letI := differentialAlgebra_restrict_top B hB
  have hβ : b′ ∈ B := hB b hb
  set β : B := ⟨b′, hβ⟩
  have hθ' : θ′ = aeval θ (Polynomial.C β * X) := by
    rw [map_mul, aeval_C, aeval_X, hθ]; rfl
  obtain ⟨hE, e, het, hed, hnc⟩ := bridge_model hC B hB θ (Polynomial.C β * X) hθ' htr
  letI := restrictDifferential (IntermediateField.adjoin B {θ}) hE
  set M := MonomialExt B (Polynomial.C β * X)
  let u : Fin s → M := fun k => e.symm ⟨U k, hUm k⟩
  let w : M := e.symm ⟨v, hvm⟩
  let γB : Fin s → B := fun k => algebraMap C B (γ k)
  have heu : ∀ k, ((e (u k) : IntermediateField.adjoin B {θ}) : L) = U k := fun k => by simp [u]
  have hew : ((e w : IntermediateField.adjoin B {θ}) : L) = v := by simp [w]
  have hu0 : ∀ k, u k ≠ 0 := fun k h => hU k (by rw [← heu k, h, map_zero]; rfl)
  have hγB : LinearIndependent ℚ γB := by
    rw [Fintype.linearIndependent_iff] at hγ ⊢
    intro q hq
    apply hγ q
    apply (algebraMap C B).injective
    rw [map_sum, map_zero, ← hq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [γB, Rat.smul_def, map_mul, map_ratCast]
  have heq : w′ = ∑ k, algebraMap B M (γB k) * ((u k)′ / u k) := by
    apply e.injective
    apply Subtype.ext
    rw [hed, coe_restrictDifferential_deriv, hew]
    simp only [map_sum, map_mul, map_div₀, hed, hv]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_restrictDifferential_deriv, heu k, AlgEquiv.commutes]
    rfl
  obtain ⟨lam, m, v₀, hU', hv', hD⟩ := cc_step_exp hnc γB hγB u hu0 w heq
  have hθE : (e (MonomialExt.t : M) : L) = θ := het
  have hθ0 : θ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hUL : ∀ k, U k = (lam k : L) * θ ^ m k := fun k => by
    rw [← heu k, (hU' k).2]
    change ((e (algebraMap B M (lam k) * (MonomialExt.t : M) ^ m k) :
      IntermediateField.adjoin B {θ}) : L) = _
    rw [map_mul, map_zpow₀, AlgEquiv.commutes]
    push_cast
    rw [show ∀ (z : IntermediateField.adjoin B {θ}) (n : ℤ), ((z ^ n : _) : L) = (z : L) ^ n from
      fun z n => map_zpow₀ (IntermediateField.adjoin B {θ}).val z n, hθE]; rfl
  refine ⟨fun k => lam k, m, fun k => ⟨(lam k).2, show ((lam k : B) : L) ≠ 0 by exact_mod_cast (hU' k).1, hUL k⟩, ?_, ?_⟩
  · have hw' : w = algebraMap B M v₀ := hv'
    rw [← hew, hw', AlgEquiv.commutes]
    exact v₀.2
  · have hw' : w = algebraMap B M v₀ := hv'
    have hvv : v = (v₀ : L) := by rw [← hew, hw', AlgEquiv.commutes]; rfl
    have := congrArg (fun z : B => (z : L)) hD
    simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_sum,
      coe_restrictDifferential_deriv, coe_logDeriv B hB] at this
    rw [hvv, this]
    push_cast
    rfl

end Bridge

end Risch.CC
