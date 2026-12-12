import Risch.AlgC.M4.P8.DescEmbKP
import Risch.AlgC.M4.P8.ConstP
import Risch.AlgC.M3.DescMain3
import Risch.AlgC.M4.P7.DescCoreP

/-!
# ADR 0062 P8 (§2.29.2 step 7): the descent over `Kᵢ` on class P (`principal_descent_PK`)

Milestone 3's descent over `K` (`cl_finK3`, `cl_infK3_gen`, `dplace_surjK3`, `principal_descentK_core3`), verbatim but
for its Kummer inputs, replaced by class P's: `dplace_of_embK_P`, `dplace_of_embK_inf_P` (`DescEmbKP`), P7's
`coord_poly_P` and `const_of_noPoles_P` (`ConstP`). `u` with `ord_q u = e·D(Q)` over every `Kᵢ`-place `Q` (and `0` at
unseen places) makes `D` principal over `Kᵢ`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M3
  Risch.AlgC.M4 Risch.AlgC.M4.P7 IsDedekindDomain
open scoped Differential

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **CL at a finite `Kᵢ`-place** (`cl_finK3` on P). -/
theorem cl_finK_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (τ : K →+* Ck)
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
    obtain ⟨q, e, hD, -, hval⟩ := dplace_of_embK_P K hC R τ v σ hστ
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

section Inf

variable [Fact (Irreducible (inp.C.baseChange K).atInf.toPolyK)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **CL at an infinite `Kᵢ`-place** (`cl_infK3_gen` on P). -/
theorem cl_infK_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K))
    {r : ℕ} (β : Fin r → Ck) (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (a : Fin r → FF (inp.C.baseChange K)) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inr w) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (a j))).order) :
    ∀ j, Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
    (fun j => Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j)) hne
  have hlt0 : WithZero.exp (-k) < Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0] at hlt0; simp only [Risch.GC.K.Place.val, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0) ≠ 0 := by
    simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
  set m : ℤ := -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0)) with hm
  have hvm : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (a j0) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF (inp.C.baseChange K) := fun j => a j / a j0 with hb
  have hbv : ∀ j, w.1.valuation (FF (inp.C.baseChange K).atInf) (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) ≤ 1 :=
    fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    simp only [Risch.GC.K.Place.val] at h1 hv0
    rw [hb, map_div₀, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => w.1.exists_primeCompl_mul_eq_of_integer (K := FF (inp.C.baseChange K).atInf)
    (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) (hbv j)
  have := w.1.isMaximal
  let _ : Field (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
  have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K).atInf) :=
    Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
    Algebra.FiniteType.trans (S := Risch.GC.K.OC (inp.C.baseChange K).atInf) inferInstance inferInstance
  have : Module.Finite K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal)
  let _ : Algebra K Ck := τ.toAlgebra
  set mk := Ideal.Quotient.mk w.1.asIdeal
  have hd0 : ∀ j, mk (d j : Risch.GC.K.OC (inp.C.baseChange K).atInf) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →+* Ck)
        (mk (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) (Polynomial.C c))) = τ c := by
      intro c
      have e1 : mk (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf) (Polynomial.C c)) =
          algebraMap K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X]
          (Risch.GC.K.OC (inp.C.baseChange K).atInf), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, hval⟩ := dplace_of_embK_inf_P K hC R τ w σ hστ
    have hrd : ∀ j, q.φ (embRK K R τ (b j)) = readInf K R τ q (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) :=
      fun j => by rw [readInf_apply, RingEquiv.symm_apply_apply]
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ (b j))).orderTop ∧
        (q.φ (embRK K R τ (b j))).coeff 0 = σ (γ j) := fun j => by
      rw [hrd j]
      have hm' : readInf K R τ q (Risch.GC.K.phiInf (inp.C.baseChange K) (b j)) *
          readInf K R τ q ((d j : Risch.GC.K.OC (inp.C.baseChange K).atInf) : FF (inp.C.baseChange K).atInf) =
          readInf K R τ q ((n j : Risch.GC.K.OC (inp.C.baseChange K).atInf) : FF (inp.C.baseChange K).atInf) := by
        rw [← map_mul]; exact congrArg (readInf K R τ q) (hnd j)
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
  have htr : ∑ j, τ (Algebra.trace K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) (γ j)) * β j = 0 := by
    have h1 : ∑ σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →ₐ[K] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := K), mul_comm]
    rfl
  have hz := hβ _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, map_one, one_mul] at h1
    have h2 : (d j0 : Risch.GC.K.OC (inp.C.baseChange K).atInf) = n j0 := Subtype.ext h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) = algebraMap K _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz


end Inf

set_option synthInstance.maxHeartbeats 200000 in
/-- **A `DPlace` over every `Kᵢ`-place** (`dplace_surjK3` on P). -/
theorem dplace_surjK_P (hC : ClassP inp.C) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (P : Risch.GC.K.Place (inp.C.baseChange K)) : ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q P e := by
  rcases P with v | w
  · have := v.isMaximal
    let _ : Field (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K)) :=
      Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
    have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
      Algebra.FiniteType.trans (S := Risch.GC.K.OC (inp.C.baseChange K)) inferInstance inferInstance
    have : Module.Finite K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal)
    have : Algebra.IsAlgebraic K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) :=
      Algebra.IsAlgebraic.of_finite K _
    let _ : Algebra K Ck := τ.toAlgebra
    let σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →ₐ[K] Ck := IsAlgClosed.lift
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →+* Ck)
        (Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))
          (Polynomial.C c))) = τ c := by
      intro c
      have e1 : Ideal.Quotient.mk v.asIdeal (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))
          (Polynomial.C c)) = algebraMap K (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X]
          (Risch.GC.K.OC (inp.C.baseChange K)), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, -⟩ := dplace_of_embK_P K hC R τ v σ hστ
    exact ⟨q, e, hD⟩
  · haveI : Fact (Irreducible (inp.C.baseChange K).atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf _⟩
    have := w.1.isMaximal
    let _ : Field (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) := Ideal.Quotient.field w.1.asIdeal
    have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K).atInf) :=
      Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
    have : Algebra.FiniteType K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
      Algebra.FiniteType.trans (S := Risch.GC.K.OC (inp.C.baseChange K).atInf) inferInstance inferInstance
    have : Module.Finite K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal)
    have : Algebra.IsAlgebraic K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) :=
      Algebra.IsAlgebraic.of_finite K _
    let _ : Algebra K Ck := τ.toAlgebra
    let σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →ₐ[K] Ck := IsAlgClosed.lift
    have hστ : ∀ c : K, (σ : (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) →+* Ck)
        (Ideal.Quotient.mk w.1.asIdeal (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf)
          (Polynomial.C c))) = τ c := by
      intro c
      have e1 : Ideal.Quotient.mk w.1.asIdeal (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K).atInf)
          (Polynomial.C c)) = algebraMap K (Risch.GC.K.OC (inp.C.baseChange K).atInf ⧸ w.1.asIdeal) c := by
        rw [← Ideal.Quotient.mk_algebraMap, IsScalarTower.algebraMap_apply K K[X]
          (Risch.GC.K.OC (inp.C.baseChange K).atInf), Polynomial.algebraMap_eq]
      rw [e1]
      exact σ.commutes c
    obtain ⟨q, e, hD, -⟩ := dplace_of_embK_inf_P K hC R τ w σ hστ
    exact ⟨q, e, hD⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- **The descent over `Kᵢ` on class P** (`principal_descentK_core3` on P). -/
theorem principal_descent_PK (hC : ClassP inp.C)
    (K : Type) [Field K] [DecidableEq K] [CharZero K]
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (D : Risch.GC.K.Divisor (inp.C.baseChange K))
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ),
      DOverK K R τ q Q e → (q.φ u).order = (e : ℤ) * D Q)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange K), a ≠ 0 →
      (q.φ (embRK K R τ a)).order = 0) → (q.φ u).order = 0) :
    ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange K) D 0 a := by
  classical
  haveI : Fact (Irreducible (inp.C.baseChange K).atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf _⟩
  obtain ⟨δ, hδ0, hδ⟩ := exists_deltaK D
  set δF := algebraMap K[X] (FF (inp.C.baseChange K)) δ with hδF
  have hδF0 : δF ≠ 0 := fun h0 => hδ0 (Risch.GC.K.algebraMap_injective _ (h0.trans (map_zero _).symm))
  have hEδ : embRK K R τ δF ≠ 0 := (_root_.map_ne_zero _).2 hδF0
  have hvne : ∀ (P : Risch.GC.K.Place (inp.C.baseChange K)) (a : FF (inp.C.baseChange K)), a ≠ 0 →
      Risch.GC.K.Place.val (inp.C.baseChange K) P a ≠ 0 := fun P a ha => by
    rcases P with v | w
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ha
    · simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha)
  have hDO : ∀ (q : DPlace Ck L) (P : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ),
      DOverK K R τ q P e → ∀ a : FF (inp.C.baseChange K), a ≠ 0 →
      (q.φ (embRK K R τ a)).order = (e : ℤ) * (-WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) P a)) :=
    fun q P e hD a ha => hD.2 a _ ha (by rw [neg_neg, WithZero.exp_log (hvne P a ha)])
  have hφu : ∀ q : DPlace Ck L, q.φ u ≠ 0 := fun q => (_root_.map_ne_zero _).2 hu
  -- `z = δ·u` has order `≥ 0` wherever `x` has
  set z := embRK K R τ δF * u with hz
  have hzo : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order := by
    intro q hx
    have hφδ : q.φ (embRK K R τ δF) ≠ 0 := (_root_.map_ne_zero _).2 hEδ
    rw [hz, map_mul, HahnSeries.order_mul hφδ (hφu q)]
    by_cases hseen : ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (q.φ (embRK K R τ a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dplace_overK K R τ q hseen
      rcases P with v | w
      · rw [hDO q _ e hD δF hδF0, hord q _ e hD]
        have h1 := hδ v
        rw [← WithZero.exp_log (hvne _ δF hδF0), WithZero.exp_le_exp] at h1
        have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
        nlinarith
      · exfalso
        obtain ⟨e', he', hxo⟩ := neg_order_of_DOverK_inf K R τ q w hD
        have hx0 : q.φ R.x ≠ 0 := by
          intro h0; rw [h0, HahnSeries.orderTop_zero] at hxo; exact WithTop.top_ne_coe hxo
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, WithTop.coe_inj] at hxo
        omega
    · push Not at hseen
      rw [hseen δF hδF0, hunseen q hseen, add_zero]
  obtain ⟨b', hb'⟩ := coord_poly_P hC R z fun q α e _ hpx => by
    have h := hzo q (by rw [hpx]; exact order_shift_pow_nonneg α e)
    by_cases h0 : q.φ z = 0
    · rw [h0, HahnSeries.orderTop_zero]; exact le_top
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]; exact_mod_cast h
  obtain ⟨b, hb⟩ : ∃ b : Fin inp.C.n → Ck[X], z = ∑ k : Fin inp.C.n, aeval R.x (b k) * R.y ^ (k : ℕ) :=
    ⟨fun k => b' k, by rw [hb', ← Fin.sum_univ_eq_sum_range (fun k => aeval R.x (b' k) * R.y ^ k)]⟩
  obtain ⟨r, β, hβ, c, hdec⟩ := exists_decompK K R τ b
  set w : Fin r → FF (inp.C.baseChange K) := fun j => ∑ k : Fin inp.C.n, algebraMap (RatFunc K)
      (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (c j k)) * yF (inp.C.baseChange K) ^ (k : ℕ) with hw
  set a : Fin r → FF (inp.C.baseChange K) := fun j => w j / δF with ha
  have hzw : z = ∑ j, algebraMap Ck L (β j) * embRK K R τ (w j) := by rw [hb, hdec]
  have hua : u = ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) := by
    have : u = z / embRK K R τ δF := by rw [hz]; field_simp
    rw [this, hzw, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; simp only; rw [map_div₀]; ring
  have hsum0 : ∑ j, algebraMap Ck L (β j) * embRK K R τ (a j) ≠ 0 := hua ▸ hu
  have hz0 : ∑ j, algebraMap Ck L (β j) * embRK K R τ (w j) ≠ 0 := by
    rw [← hzw, hz]; exact mul_ne_zero hEδ hu
  -- CL at every place
  have hCL : ∀ P j, Risch.GC.K.Place.val (inp.C.baseChange K) P (a j) ≤ WithZero.exp (-D P) := by
    intro P
    rcases P with v | w'
    · exact cl_finK_P K hC R τ v β hβ a (D (.inl v)) hsum0 fun q e hD => by
        rw [← hua, hord q _ e hD]
    · intro j
      set jδ := -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF) with hjδ
      have h := cl_infK_P K hC R τ w' β hβ w (D (.inr w') + jδ) hz0 (fun q e hD => by
        show (e : ℤ) * _ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (w j))).order
        rw [← hzw, hz, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 hEδ) (hφu q),
          hDO q _ e hD δF hδF0, hord q _ e hD]
        rw [← hjδ]; ring_nf; exact le_refl _) j
      replace h : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j) ≤
          WithZero.exp (-(D (.inr w') + jδ)) := h
      show Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j / δF) ≤ _
      have hvd : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j / δF) =
          Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') (w j) /
            Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF := by
        simp only [Risch.GC.K.Place.val]; rw [map_div₀, map_div₀]
      rw [hvd, div_le_iff₀ (zero_lt_iff.2 (hvne _ δF hδF0))]
      have hδv : Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF = WithZero.exp (-jδ) := by
        rw [hjδ, neg_neg, WithZero.exp_log (hvne _ δF hδF0)]
      rw [hδv, ← WithZero.exp_add]
      convert h using 2; ring
  -- some `a j` is nonzero
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hsum0 (Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  obtain ⟨j0, ha0⟩ := hex
  -- `a/u` has no poles, so it is a constant
  have hEa : embRK K R τ (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
  set t := embRK K R τ (a j0) / u with ht
  have ht0 : t ≠ 0 := div_ne_zero hEa hu
  have htu : ∀ q : DPlace Ck L, (q.φ (embRK K R τ (a j0))).order = (q.φ t).order + (q.φ u).order := by
    intro q
    have : embRK K R τ (a j0) = t * u := by rw [ht]; field_simp
    rw [this, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 ht0) (hφu q)]
  have hnn : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order := by
    intro q
    have h1 := htu q
    by_cases hseen : ∃ a : FF (inp.C.baseChange K), a ≠ 0 ∧ (q.φ (embRK K R τ a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dplace_overK K R τ q hseen
      rw [hDO q P e hD _ ha0, hord q P e hD] at h1
      have h2 := hCL P j0
      rw [← WithZero.exp_log (hvne _ _ ha0), WithZero.exp_le_exp] at h2
      have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
      nlinarith
    · push Not at hseen
      rw [hseen _ ha0, hunseen q hseen] at h1
      omega
  obtain ⟨cst, hcst⟩ := const_of_noPoles_P hC R t hnn
  have ht_ord : ∀ q : DPlace Ck L, (q.φ t).order = 0 := by
    intro q; rw [hcst, q.φ_C, HahnSeries.order_C]
  refine ⟨a j0, ha0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  obtain ⟨q, e, hD⟩ := dplace_surjK_P K hC R τ P
  have h1 := htu q
  rw [hDO q P e hD _ ha0, hord q P e hD, ht_ord q, zero_add] at h1
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  have h2 : -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) P (a j0)) = D P := by
    have := mul_left_cancel₀ (show (e : ℤ) ≠ 0 by omega) h1
    exact this
  rw [← WithZero.exp_log (hvne _ _ ha0), ← h2, neg_neg]



end Risch.AlgC.M4.P8
