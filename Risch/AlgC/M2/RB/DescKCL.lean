import Risch.AlgC.M2.RB.DescKEmb

/-!
# ADR 0058 part B, B3: M2-S25K, 3: CL at a finite `K`-place

Milestone 1's `cl_fin` (M1-S25-3) over `K`: if `u = Σ βⱼ·aⱼ` (`βⱼ ∈ Ck` linearly independent over
`K` through `τ`, `aⱼ ∈ FF(C_K)`) has order `≥ e·k` at every place of `L` over the finite `K`-place
`v` (index `e`), every `aⱼ` has order `≥ k` at `v`. Divide by the `aⱼ` of least order; at the
place of `L` that `dplace_of_embK` gives for each `K`-embedding of `v`'s residue field `κ` the
residues cancel, and summing over the embeddings gives `Σⱼ τ(Tr_{κ/K} γⱼ)·βⱼ = 0`
(`trace_eq_sum_embeddings`), against `Tr(1) = [κ : K] ≠ 0`.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M2

section CL

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **M1-S25-3 over `K` (CL at a finite place).** -/
theorem cl_finK (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K)))
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF (inp.C.baseChange K)) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inl v) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (a j))).order) :
    ∀ j, Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) (a j) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
    (fun j => Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) (a j)) hne
  have hlt0 : WithZero.exp (-k) < Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) (a j0) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0] at hlt0; simp only [Risch.GC.K.Place.val, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) (a j0) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ha0
  set m : ℤ := -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) (a j0)) with hm
  have hvm : Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v) (a j0) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF (inp.C.baseChange K) := fun j => a j / a j0 with hb
  have hbv : ∀ j, v.valuation (FF (inp.C.baseChange K)) (b j) ≤ 1 := fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    simp only [Risch.GC.K.Place.val] at h1 hv0
    rw [hb, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => v.exists_primeCompl_mul_eq_of_integer (K := FF (inp.C.baseChange K)) (b j) (hbv j)
  have := v.isMaximal
  let _ : Field (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K)) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC (inp.C.baseChange K)) inferInstance inferInstance
  have : Module.Finite K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal)
  let _ : Algebra K Ck := τ.toAlgebra
  set mk := Ideal.Quotient.mk v.asIdeal
  have hd0 : ∀ j, mk (d j : Risch.GC.K.OC (inp.C.baseChange K)) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →+* Ck)
        (mk (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (Polynomial.C c))) = τ c := by
      intro c
      have e1 : mk (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (Polynomial.C c)) =
          algebraMap K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X]
          (Risch.GC.K.OC (inp.C.baseChange K)), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, -, hval⟩ := dplace_of_embK K hS R τ v σ hστ
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ (b j))).orderTop ∧
        (q.φ (embRK K R τ (b j))).coeff 0 = σ (γ j) := fun j => by
      have hm' : q.φ (embRK K R τ (b j)) * q.φ (embRK K R τ (d j : Risch.GC.K.OC (inp.C.baseChange K))) =
          q.φ (embRK K R τ (n j : Risch.GC.K.OC (inp.C.baseChange K))) := by
        rw [← map_mul, ← map_mul]; exact congrArg (fun z => q.φ (embRK K R τ z)) (hnd j)
      obtain ⟨h1, h2⟩ := hval (d j)
      obtain ⟨h3, h4⟩ := hval (n j)
      have hσd : σ (mk (d j)) ≠ 0 := fun h0 => hd0 j (σ.toRingHom.injective (by
        rw [map_zero]; exact h0))
      obtain ⟨h5, h6⟩ := nn_div_of_mul hm' h1 (by rw [h2]; exact hσd) h3
      exact ⟨h5, by rw [h6, h2, h4, hγ, map_div₀]; rfl⟩
    have hU : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) =
        embRK K R τ (a j0) * ∑ j, algebraMap Ck L (β j) * embRK K R τ (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hea : embRK K R τ (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
      rw [hb, map_div₀]; field_simp
    have hU0 : ∑ j, algebraMap Ck L (β j) * embRK K R τ (b j) ≠ 0 := by
      intro h0; rw [hU, h0, mul_zero] at hu; exact hu rfl
    have hφa : q.φ (embRK K R τ (a j0)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
    have hφU : q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j)) ≠ 0 := (_root_.map_ne_zero _).2 hU0
    have hord := h q e hD
    rw [hU, map_mul, HahnSeries.order_mul hφa hφU, hD.2 (a j0) m ha0 hvm] at hord
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
    have hpos : 1 ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j))).order := by nlinarith
    have hφsum : q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j)) =
        ∑ j, HahnSeries.C (β j) * q.φ (embRK K R τ (b j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, q.φ_C]
    have hterm : ∀ j, (0 : WithTop ℤ) ≤ (HahnSeries.C (β j) * q.φ (embRK K R τ (b j))).orderTop ∧
        (HahnSeries.C (β j) * q.φ (embRK K R τ (b j))).coeff 0 = β j * σ (γ j) := fun j => by
      have hC := nn_C (β j)
      exact ⟨nonneg_mul hC.1 (hbj j).1, by rw [coeff_zero_mul hC.1 (hbj j).1, hC.2, (hbj j).2]⟩
    have hs := nn_sum Finset.univ _ fun j _ => (hterm j).1
    have hc0 : (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (b j))).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hφsum, hs.2] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2.symm
  -- sum over the embeddings: traces
  have htr : ∑ j, τ (Algebra.trace K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) (γ j)) * β j = 0 := by
    have h1 : ∑ σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := K), mul_comm]
    rfl
  have hz := hβ _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, one_mul] at h1
    have h2 : (d j0 : Risch.GC.K.OC (inp.C.baseChange K)) = n j0 :=
      (IsFractionRing.injective (Risch.GC.K.OC (inp.C.baseChange K)) (FF (inp.C.baseChange K))) h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) = algebraMap K _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz

end CL

end Risch.AlgC.M2
