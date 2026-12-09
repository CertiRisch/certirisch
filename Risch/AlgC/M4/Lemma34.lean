import Risch.AlgC.M4.TopDefs

/-!
# ADR 0062 PK′: Lemmas 3 (Euler's formula) and 4 (the trace through embeddings)

Moved here from `PKSteps.lean` so that steps 5–6 can use them; `PKSteps.lean` states them again (`lemma3_euler`,
`lemma4_trace`) with these proofs.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-I3 (Lemma 3, Euler).** `Tr_{K/k(x)}(yⁱ/F_y) = 0` for `i ≤ n − 2`, and `= 1` for `i = n − 1`. -/
theorem lemma3_main (C : Curve K) [Fact (Irreducible C.toPolyK)] (hlen : C.low.length = C.n) (i : ℕ) (hi : i < C.n) :
    Algebra.trace (RatFunc K) (FF C) (yF C ^ i / (Polynomial.aeval (yF C) (derivative C.toPolyK))) =
      if i = C.n - 1 then 1 else 0 := by
  classical
  set L₀ := RatFunc K
  set Ω := AlgebraicClosure L₀
  set f := C.toPolyK
  have : Algebra.IsSeparable L₀ (FF C) := Algebra.IsSeparable.of_integral _ _
  have hf0 : f ≠ 0 := Risch.GC.K.toPolyK_ne_zero C
  have hfdeg : f.natDegree = C.n := Risch.GC.K.natDegree_toPolyK C hlen
  have hfm : f.Monic := (Risch.GC.K.toPoly_monic C).map _
  -- the embeddings and their values at `y`
  set v : (FF C →ₐ[L₀] Ω) → Ω := fun s => s (yF C)
  have hvinj : Function.Injective v := fun s t h => by
    apply AdjoinRoot.algHom_ext; exact h
  have hroot : ∀ s, (f.map (algebraMap L₀ Ω)).IsRoot (v s) := fun s => by
    show eval (s (yF C)) (f.map (algebraMap L₀ Ω)) = 0
    rw [eval_map, ← aeval_def, Polynomial.aeval_algHom_apply, yF, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hcard : Fintype.card (FF C →ₐ[L₀] Ω) = C.n := by
    rw [AlgHom.card, (AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hfdeg]
  -- `f = Π (X − v s)` over `Ω`
  have hnodal : Lagrange.nodal Finset.univ v = f.map (algebraMap L₀ Ω) := by
    have hdvd : Lagrange.nodal Finset.univ v ∣ f.map (algebraMap L₀ Ω) := by
      rw [Lagrange.nodal_eq]
      refine Finset.prod_dvd_of_coprime (fun s _ t _ hst => ?_) fun s _ => dvd_iff_isRoot.2 (hroot s)
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h => hst (hvinj h)))
    exact (eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic (hfm.map _) hdvd
      (by rw [Lagrange.natDegree_nodal, Finset.card_univ, hcard, natDegree_map, hfdeg])).symm
  apply (algebraMap L₀ Ω).injective
  rw [trace_eq_sum_embeddings Ω]
  have hterm : ∀ s : FF C →ₐ[L₀] Ω, s (yF C ^ i / Polynomial.aeval (yF C) (derivative f)) =
      v s ^ i / ∏ t ∈ Finset.univ.erase s, (v s - v t) := by
    intro s
    rw [map_div₀, map_pow, ← Polynomial.aeval_algHom_apply, aeval_def, ← eval_map, ← derivative_map, ← hnodal]
    change v s ^ i / eval (v s) (derivative (Lagrange.nodal Finset.univ v)) = _
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ s), Lagrange.eval_nodal]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  have hdeg : (X ^ i : Polynomial Ω).degree < (Finset.univ : Finset (FF C →ₐ[L₀] Ω)).card := by
    rw [degree_X_pow, Finset.card_univ, hcard]; exact_mod_cast hi
  have := Lagrange.coeff_eq_sum (Set.injOn_of_injective hvinj) hdeg
  simp only [eval_X, eval_pow] at this
  rw [← this, Finset.card_univ, hcard, coeff_X_pow]
  by_cases h : i = C.n - 1
  · rw [ite_eq_left h, ite_eq_left h.symm, map_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

/-- **M4-I4 (Lemma 4, the trace over an unramified fibre).** If `ι_1, …, ι_n` are ring homomorphisms `FF C → Ω` that
agree with `ι₀` on `k(x)` and send `y` to the `n` distinct roots of `F` over `ι₀(k(x))`, then
`ι₀(Tr ρ) = Σ_i ι_i(ρ)`. (With `Ω` the Laurent series in `x − x_A` and the branches of H6, the residues follow.) -/
theorem lemma4_main (C : Curve K) [Fact (Irreducible C.toPolyK)] (hlen : C.low.length = C.n) {Ω : Type*} [Field Ω]
    (ι₀ : RatFunc K →+* Ω) (ι : Fin C.n → (FF C →+* Ω))
    (hι₀ : ∀ i r, ι i (algebraMap (RatFunc K) (FF C) r) = ι₀ r)
    (hinj : Function.Injective fun i => ι i (yF C)) (ρ : FF C) :
    ι₀ (Algebra.trace (RatFunc K) (FF C) ρ) = ∑ i, ι i ρ := by
  classical
  set L₀ := RatFunc K
  set Ω' := AlgebraicClosure Ω
  let : Algebra L₀ Ω' := ((algebraMap Ω Ω').comp ι₀).toAlgebra
  have : Algebra.IsSeparable L₀ (FF C) := Algebra.IsSeparable.of_integral _ _
  -- the given embeddings, as `L₀`-algebra maps into `Ω̄`
  let φ : Fin C.n → (FF C →ₐ[L₀] Ω') := fun i =>
    { toRingHom := (algebraMap Ω Ω').comp (ι i)
      commutes' := fun r => by
        show algebraMap Ω Ω' (ι i (algebraMap L₀ (FF C) r)) = algebraMap Ω Ω' (ι₀ r)
        rw [hι₀] }
  have hφinj : Function.Injective φ := fun i j h => hinj (by
    have := congrArg (fun f : FF C →ₐ[L₀] Ω' => f (yF C)) h
    exact (algebraMap Ω Ω').injective this)
  have hcard : Fintype.card (Fin C.n) = Fintype.card (FF C →ₐ[L₀] Ω') := by
    rw [AlgHom.card, Fintype.card_fin]
    have := (AdjoinRoot.powerBasis (Risch.GC.K.toPolyK_ne_zero C)).finrank
    rw [AdjoinRoot.powerBasis_dim] at this
    rw [this, Risch.GC.K.natDegree_toPolyK C hlen]
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφinj, hcard⟩
  apply (algebraMap Ω Ω').injective
  have h1 := trace_eq_sum_embeddings Ω' (K := L₀) (L := FF C) (x := ρ)
  calc algebraMap Ω Ω' (ι₀ (Algebra.trace L₀ (FF C) ρ))
      = algebraMap L₀ Ω' (Algebra.trace L₀ (FF C) ρ) := rfl
    _ = ∑ f : FF C →ₐ[L₀] Ω', f ρ := h1
    _ = ∑ i, φ i ρ := (Equiv.sum_comp (Equiv.ofBijective φ hbij) (fun f => f ρ)).symm
    _ = algebraMap Ω Ω' (∑ i, ι i ρ) := by rw [map_sum]; rfl

end Risch.AlgC.M4
