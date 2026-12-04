import Risch.AlgC.M3.DescInfPl3
import Risch.AlgC.M3.NonWeier3
import Risch.AlgC.M2.RB.DescKConst

/-!
# ADR 0060 stage S3: M3-K1 `dplace_of_embK3`, `cl_finK3`, `dplace_surjK3`, `cl_infK3` (M2-S25K's pieces on K1)

At finite places milestone 2's proofs, with milestone 1's `exists_dplace_of` (a realization of degree `n`
with `fK` irreducible: `R.deg3`, `fK_irreducible3`) in place of `superM1`. At infinite places
`dplace_of_embK_inf3` and `cl_infK3_gen` (cyclic-specific through `dplace_of_embK_inf3`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.AlgC.M1 Risch.AlgC.M2

/-- The base change's `superF` and its Bézout pair, from `kumSqf` (`bcCurve_facts` without `gcd = 1`). -/
lemma bcCurve_facts3 (K : Type) [Field K] [DecidableEq K] [CharZero K] {C₀ : Curve} (hS : kumSqf C₀ = true) :
    ∃ f : Poly K, Risch.GC.K.superF (C₀.baseChange K) = some f ∧
      ∃ gw : Risch.GC.K.GoodWK K, gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  exact ⟨mapP T, cb_superF_bc K C₀ hT, gwK, hgwK⟩

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
set_option quotPrecheck false in
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
set_option quotPrecheck false in
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
set_option synthInstance.maxHeartbeats 200000 in
/-- **M3-K1-dplace_of_embK (`dplace_of_embK`; source: M1-S25-2 over 'K').** Generated K1 text (ADR 0060 part 2). -/
theorem dplace_of_embK3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K)))
    (σ : (Risch.GC.K.OC (inp.C.baseChange K) ⧸ v.asIdeal) →+* Ck)
    (hστ : ∀ c : K, σ (Ideal.Quotient.mk v.asIdeal
      (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (Polynomial.C c))) = τ c) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inl v) e ∧ (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
      ∀ c : Risch.GC.K.OC (inp.C.baseChange K), (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ c)).orderTop ∧
        (q.φ (embRK K R τ c)).coeff 0 = σ (Ideal.Quotient.mk v.asIdeal c) := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS
  have hd1 : 1 ≤ T.natDegree := by have := (Risch.AlgC.M2.kumSqf_shape hS hT).2.2; omega
  have hfK := cb_superF_bc K inp.C hT
  obtain ⟨f, hf, gw, hgw⟩ := bcCurve_facts3 K hS
  have hfe : f = mapP (K := K) T := Option.some.inj (hf.symm.trans hfK)
  let mk := Ideal.Quotient.mk v.asIdeal
  let ρ : Risch.GC.K.OC (inp.C.baseChange K) →+* Ck := σ.comp mk
  let ξ := ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) X)
  let η := ρ (Risch.GC.K.yOC (inp.C.baseChange K))
  have hρq : ∀ b : K[X], ρ (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) b) = b.eval₂ τ ξ := by
    intro b
    have : ρ.comp (algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))) = Polynomial.eval₂RingHom τ ξ := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]; exact hστ c
      · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]; rfl
    exact congrArg (fun g : K[X] →+* Ck => g b) this
  have hρc : ∀ c : Risch.GC.K.OC (inp.C.baseChange K), ρ c = ∑ k : Fin (inp.C.baseChange K).n,
      (Risch.G5.K.coOCK (inp.C.baseChange K) hf gw hgw c k).eval₂ τ ξ * η ^ (k : ℕ) := by
    intro c
    have hA : c = ∑ k : Fin (inp.C.baseChange K).n, algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K))
        (Risch.G5.K.coOCK (inp.C.baseChange K) hf gw hgw c k) * Risch.GC.K.yOC (inp.C.baseChange K) ^ (k : ℕ) := by
      apply Subtype.ext
      rw [Risch.G5.K.coOC_specK (inp.C.baseChange K) hf gw hgw c]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    conv_lhs => rw [hA]
    simp only [map_sum, map_mul, map_pow, hρq]
    rfl
  have hon : η ^ inp.C.n = (tCk (Ck := Ck) T).eval ξ := by
    have hy : Risch.GC.K.yOC (inp.C.baseChange K) ^ (inp.C.baseChange K).n =
        algebraMap K[X] (Risch.GC.K.OC (inp.C.baseChange K)) (CPolynomial.toPoly f) := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      exact Risch.G5.K.yF_pow_nK (inp.C.baseChange K) hf
    have h1 : η ^ inp.C.n = ρ (Risch.GC.K.yOC (inp.C.baseChange K) ^ (inp.C.baseChange K).n) := by
      rw [map_pow]; rfl
    rw [h1, hy, hρq, hfe, ebc_toPoly_mapP, eval₂_map, tCk, eval_map]
    congr 1
    exact RingHom.ext_rat _ _
  obtain ⟨q, D, hφ, hφy, -⟩ := exists_dplace_of R (fK_irreducible3 R hS) (R.deg3 hS) hT hsq hd1 ξ η hon
  have hsx : q.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
  have hs0 : (0 : WithTop ℤ) ≤ D.s.orderTop ∧ D.s.coeff 0 = ξ := by
    have h1 : D.s = (HahnSeries.C (Γ := ℤ) (R := Ck)) ξ + (D.s - (HahnSeries.C (Γ := ℤ) (R := Ck)) ξ) := by ring
    have h2 : (0 : WithTop ℤ) ≤ (D.s - (HahnSeries.C (Γ := ℤ) (R := Ck)) ξ).orderTop := by
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    refine ⟨?_, ?_⟩
    · rw [h1]; exact le_trans (le_min (orderTop_C ξ) h2) HahnSeries.min_orderTop_le_orderTop_add
    · have h3 : (D.s - (HahnSeries.C (Γ := ℤ) (R := Ck)) ξ).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, (nn_C ξ).2] at h3
      exact sub_eq_zero.1 h3
  have hval : ∀ c : Risch.GC.K.OC (inp.C.baseChange K), (0 : WithTop ℤ) ≤ (q.φ (embRK K R τ c)).orderTop ∧
      (q.φ (embRK K R τ c)).coeff 0 = σ (mk c) := by
    intro c
    have hc := Risch.G5.K.coOC_specK (inp.C.baseChange K) hf gw hgw c
    rw [Risch.G5.K.InRK] at hc
    rw [hc, phi_embRK_sum, hsx, hφy]
    have := coeff0_sum_eval₂K τ hs0.1 D.hY0 (Risch.G5.K.coOCK (inp.C.baseChange K) hf gw hgw c)
    refine ⟨this.1, ?_⟩
    rw [this.2, hs0.2, D.hYc]
    exact (hρc c).symm
  -- the place is seen
  obtain ⟨c0, hc0v, hc00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hc0F : (c0 : FF (inp.C.baseChange K)) ≠ 0 := fun h => hc00 (Subtype.ext h)
  have hφ0 : q.φ (embRK K R τ c0) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc0F)
  have hpos : 1 ≤ (q.φ (embRK K R τ c0)).order := by
    obtain ⟨h1, h2⟩ := hval c0
    rw [show mk c0 = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc0v, map_zero] at h2
    exact order_pos_of hφ0 h1 h2
  obtain ⟨P, e, hPe⟩ := dplace_overK K R τ q ⟨c0, hc0F, by omega⟩
  rcases P with v' | w
  · have hvv : v = v' := by
      have hle : v.asIdeal ≤ v'.asIdeal := by
        intro c hc
        by_cases hc0 : c = 0
        · rw [hc0]; exact v'.asIdeal.zero_mem
        have hcF : (c : FF (inp.C.baseChange K)) ≠ 0 := fun h => hc0 (Subtype.ext h)
        refine mem_of_order_posK K R τ q v' e hPe c hcF ?_
        have hφc : q.φ (embRK K R τ c) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hcF)
        obtain ⟨h1, h2⟩ := hval c
        rw [show mk c = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero] at h2
        exact order_pos_of hφc h1 h2
      have := v.isMaximal.eq_of_le v'.isPrime.ne_top hle
      cases v; cases v'; simp only at this; subst this; rfl
    subst hvv
    exact ⟨q, e, hPe, by rw [hsx]; exact hs0.1, hval⟩
  · exfalso
    obtain ⟨e', he', hxo⟩ := neg_order_of_DOverK_inf K R τ q w hPe
    have := hs0.1
    rw [← hsx, hxo] at this
    have := WithTop.coe_le_coe.1 this
    omega
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
set_option synthInstance.maxHeartbeats 200000 in
/-- **M3-K1-cl_finK (`cl_finK`; source: M1-S25-3 over 'K' [CL at a finite place]).** Generated K1 text (ADR 0060 part 2). -/
theorem cl_finK3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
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
    obtain ⟨q, e, hD, -, hval⟩ := dplace_of_embK3 K hS R τ v σ hστ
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
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
set_option synthInstance.maxHeartbeats 200000 in
/-- **M3-K1-dplace_surjK (`dplace_surjK`; source: M1-S25b over 'K').** Generated K1 text (ADR 0060 part 2). -/
theorem dplace_surjK3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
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
    obtain ⟨q, e, hD, -⟩ := dplace_of_embK3 K hS R τ v σ hστ
    exact ⟨q, e, hD⟩
  · have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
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
    obtain ⟨q, e, hD, -⟩ := dplace_of_embK_inf3 K hS R τ w σ hστ
    exact ⟨q, e, hD⟩
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential
open Risch.AlgC.M3
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
set_option quotPrecheck false in
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
/-- **M3-K1-cl_infK (`cl_infK`; source: M1-S25-4 over 'K' [CL at the infinite place]).** Generated K1 text (ADR 0060 part 2). -/
theorem cl_infK3 (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (w : Risch.GC.K.InfPlace (inp.C.baseChange K)) {r : ℕ} (β : Fin r → Ck)
    (hβ : ∀ c : Fin r → K, ∑ j, τ (c j) * β j = 0 → ∀ j, c j = 0)
    (c : Fin r → Fin (inp.C.baseChange K).n → K[X]) (κ : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embRK K R τ (∑ k, algebraMap (RatFunc K) (FF (inp.C.baseChange K))
      (algebraMap K[X] (RatFunc K) (c j k)) * yF (inp.C.baseChange K) ^ (k : ℕ)) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOverK K R τ q (.inr w) e →
      (e : ℤ) * κ ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embRK K R τ (∑ k, algebraMap (RatFunc K)
        (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (c j k)) *
          yF (inp.C.baseChange K) ^ (k : ℕ)))).order) :
    ∀ j, Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w) (∑ k, algebraMap (RatFunc K)
      (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (c j k)) *
        yF (inp.C.baseChange K) ^ (k : ℕ)) ≤ WithZero.exp (-κ) := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  exact cl_infK3_gen K hS R τ w β hβ _ κ hu h
end Risch.AlgC.M2
end
