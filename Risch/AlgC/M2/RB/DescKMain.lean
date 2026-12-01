import Risch.AlgC.M2.RB.DescKConst
import Risch.AlgC.M1.Descent

/-!
# ADR 0058 part B, B3: M2-S25K `principal_descentK` (descent of principality from `Ck` to `K`)

Milestone 1's M1-S25 over `K`, through `τ : K →+* Ck`:

* `exists_deltaK` (M1-S25-5): a polynomial `δ(x)` over `K` clearing `D`'s finite poles;
* `exists_decompK` (M1-S25-6): `Σ bₖ(x) yᵏ` (`bₖ ∈ Ck[x]`) is `Σⱼ βⱼ·wⱼ` with the `βⱼ` linearly
  independent over `K` (through `τ`) and `wⱼ ∈ K[x][y]`;
* **M2-S25K**: `z = δ·u` has order `≥ 0` wherever `x` has, so `z = Σ bₖ(x) yᵏ` (`coord_poly`);
  decompose `u = Σ βⱼ·(wⱼ/δ)`; CL over `K` (`cl_finK`, `cl_infK`) gives `ord_P(wⱼ/δ) ≥ D(P)` at every
  `K`-place `P`. For a nonzero `a = wⱼ/δ`, `a/u` has no poles at any place of `L`, so it is a constant
  (`const_of_noPoles`), and since every `K`-place has a place of `L` over it (`dplace_surjK`),
  `div a = D`. (Milestone 1 closes with the lifted degree at a prime instead; a general algebraic
  `K` has no degree-one prime, and `degWK s m = 0` is not needed on this route.)
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M2

section DeltaK
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- Every finite place contains a nonzero polynomial in `x`. -/
lemma exists_pi_memK (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∃ π : K[X], π ≠ 0 ∧ algebraMap K[X] (Risch.GC.K.OC C) π ∈ v.asIdeal := by
  have h : v.asIdeal.under K[X] ≠ ⊥ := fun h0 => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h0)
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨π, hπ0, hπ⟩

/-- **M1-S25-5. A polynomial `δ(x)` clearing `D`'s finite poles.** -/
lemma exists_deltaK (D : Risch.GC.K.Divisor C) :
    ∃ δ : K[X], δ ≠ 0 ∧ ∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
      Risch.GC.K.Place.val C (.inl v) (algebraMap K[X] (FF C) δ) ≤ WithZero.exp (D (.inl v)) := by
  classical
  choose π hπ0 hπv using exists_pi_memK (C := C)
  set S : Finset (HeightOneSpectrum (Risch.GC.K.OC C)) := D.support.preimage Sum.inl Sum.inl_injective.injOn with hS
  set N : ℕ := ∑ P ∈ D.support, (D P).natAbs with hN
  refine ⟨∏ v ∈ S, π v ^ N, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hπ0 v), fun v => ?_⟩
  have hval : ∀ q : K[X], Risch.GC.K.Place.val C (.inl v) (algebraMap K[X] (FF C) q) =
      v.valuation (FF C) (algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap K[X] (Risch.GC.K.OC C) q)) := fun q => by
    simp only [Risch.GC.K.Place.val]; rw [← IsScalarTower.algebraMap_apply]
  have hle1 : ∀ q : K[X], Risch.GC.K.Place.val C (.inl v) (algebraMap K[X] (FF C) q) ≤ 1 := fun q => by
    rw [hval]; exact v.valuation_le_one _
  have hlt1 : ∀ x : WithZero (Multiplicative ℤ), x < 1 → x ≤ WithZero.exp (-1) := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_le
    · rw [← WithZero.exp_log hx0] at hx ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
      rw [WithZero.exp_le_exp]; omega
  show v.valuation (FF C) _ ≤ _
  rw [map_prod, map_prod]
  simp only [map_pow]
  have hle1' : ∀ w, v.valuation (FF C) (algebraMap K[X] (FF C) (π w)) ^ N ≤ 1 := fun w =>
    pow_le_one' (by have := hle1 (π w); simpa [Risch.GC.K.Place.val] using this) N
  by_cases hv : v ∈ S
  · rw [← Finset.mul_prod_erase S _ hv]
    have hD : (D (.inl v)).natAbs ≤ N := by
      have hmem : (Sum.inl v : Risch.GC.K.Place C) ∈ D.support := Finset.mem_preimage.1 hv
      exact Finset.single_le_sum (f := fun P => (D P).natAbs) (fun _ _ => Nat.zero_le _) hmem
    have hπ : v.valuation (FF C) (algebraMap K[X] (FF C) (π v)) ≤ WithZero.exp (-1) := by
      apply hlt1
      have := (v.valuation_lt_one_iff_mem (K := FF C) _).2 (hπv v)
      rw [IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C)]; exact this
    calc v.valuation (FF C) (algebraMap K[X] (FF C) (π v)) ^ N *
          ∏ w ∈ S.erase v, v.valuation (FF C) (algebraMap K[X] (FF C) (π w)) ^ N
        ≤ WithZero.exp (-1) ^ N * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hπ N) (Finset.prod_le_one fun w _ => hle1' w)
      _ = WithZero.exp (-(N : ℤ)) := by rw [mul_one, ← WithZero.exp_nsmul]; congr 1; simp
      _ ≤ WithZero.exp (D (.inl v)) := by
          rw [WithZero.exp_le_exp]; omega
  · have hD0 : D (.inl v) = 0 := by
      by_contra h
      exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    rw [hD0, WithZero.exp_zero]
    exact Finset.prod_le_one fun w _ => hle1' w
end DeltaK
section DecompK

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]
  [Fact (Irreducible (inp.C.baseChange K).toPolyK)]

/-- `embRK` of an element of `K[x][y]` in coordinates. -/
lemma embRK_sum (R : AlgReal inp Ck L) (τ : K →+* Ck) (c : Fin inp.C.n → K[X]) :
    embRK K R τ (∑ k : Fin inp.C.n, algebraMap (RatFunc K) (FF (inp.C.baseChange K))
      (algebraMap K[X] (RatFunc K) (c k)) * yF (inp.C.baseChange K) ^ (k : ℕ)) =
      ∑ k : Fin inp.C.n, (c k).eval₂ ((algebraMap Ck L).comp τ) R.x * R.y ^ (k : ℕ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, embRK_y, ← IsScalarTower.algebraMap_apply, embRK_poly]

/-- **M1-S25-6 over `K`. The decomposition**: `Σ bₖ(x) yᵏ` with `bₖ ∈ Ck[x]` is `Σⱼ βⱼ·wⱼ` with the
`βⱼ` linearly independent over `K` (through `τ`) and `wⱼ ∈ K[x][y]`. -/
lemma exists_decompK (R : AlgReal inp Ck L) (τ : K →+* Ck) (b : Fin inp.C.n → Ck[X]) :
    ∃ (r : ℕ) (β : Fin r → Ck) (_ : ∀ g : Fin r → K, ∑ j, τ (g j) * β j = 0 → ∀ j, g j = 0)
      (c : Fin r → Fin inp.C.n → K[X]),
      ∑ k, aeval R.x (b k) * R.y ^ (k : ℕ) = ∑ j, algebraMap Ck L (β j) *
        embRK K R τ (∑ k : Fin inp.C.n, algebraMap (RatFunc K) (FF (inp.C.baseChange K))
          (algebraMap K[X] (RatFunc K) (c j k)) * yF (inp.C.baseChange K) ^ (k : ℕ)) := by
  classical
  let _ : Algebra K Ck := τ.toAlgebra
  set hb := Module.Basis.ofVectorSpace K Ck
  set supp : Finset (Module.Basis.ofVectorSpaceIndex K Ck) := Finset.univ.biUnion fun k =>
    (b k).support.biUnion fun i => (hb.repr ((b k).coeff i)).support with hsupp
  set e : Fin supp.card ≃ supp := supp.equivFin.symm
  set β : Fin supp.card → Ck := fun j => hb (e j)
  have hβ : LinearIndependent K β :=
    hb.linearIndependent.comp (fun j => ((e j : supp) : Module.Basis.ofVectorSpaceIndex K Ck))
      (fun j₁ j₂ h => e.injective (Subtype.ext h))
  set c : Fin supp.card → Fin inp.C.n → K[X] := fun j k =>
    ∑ i ∈ (b k).support, Polynomial.C (hb.repr ((b k).coeff i) (e j)) * X ^ i
  have hexp : ∀ k i, (b k).coeff i = ∑ j, (hb.repr ((b k).coeff i) (e j)) • β j := by
    intro k i
    by_cases hi : i ∈ (b k).support
    · conv_lhs => rw [← hb.linearCombination_repr ((b k).coeff i), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _ (s := supp) ?_ (fun a r => r • hb a) (fun _ _ => zero_smul _ _)]
      · rw [← Finset.sum_coe_sort supp]
        exact (Equiv.sum_comp e (fun a : supp => (hb.repr ((b k).coeff i) a) • hb a)).symm
      · intro a ha
        exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, hi, ha⟩⟩
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]; simp
  have hcc : ∀ j k m, (c j k).coeff m =
      if m ∈ (b k).support then hb.repr ((b k).coeff m) (e j) else 0 := by
    intro j k m
    simp only [c, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_ite_eq (b k).support m _
  have hbk : ∀ k, b k = ∑ j, Polynomial.C (β j) * (c j k).map τ := by
    intro k
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, hcc]
    by_cases hm : m ∈ (b k).support
    · conv_lhs => rw [hexp k m]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos hm, Algebra.smul_def]; rw [mul_comm]; rfl
    · rw [Polynomial.notMem_support_iff.1 hm]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg hm, map_zero, mul_zero]
  refine ⟨supp.card, β, fun g hg j => ?_, c, ?_⟩
  · have hg' : ∑ j, g j • β j = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]; rfl
    exact (Fintype.linearIndependent_iff.1 hβ) g hg' j
  simp_rw [embRK_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hbk k, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, aeval_def, eval₂_map]
  ring

end DecompK

section Main

/-- **The core of M2-S25K**, with only the hypotheses its proof reads (`superM1`, `τ`, the orders
of `u`). -/
theorem principal_descentK_core {inp : AlgInput} (hS : superM1 inp.C = true)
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
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, hn2, hd2, hgcd, -⟩ := infData_facts hS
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
  obtain ⟨b, hb⟩ := coord_poly hS R z hzo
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
    · exact cl_finK K hS R τ v β hβ a (D (.inl v)) hsum0 fun q e hD => by
        rw [← hua, hord q _ e hD]
    · intro j
      set jδ := -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) (.inr w') δF) with hjδ
      have h := cl_infK K hS R τ w' β hβ c (D (.inr w') + jδ) hz0 (fun q e hD => by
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
  obtain ⟨cst, hcst⟩ := const_of_noPoles hS R t hnn
  have ht_ord : ∀ q : DPlace Ck L, (q.φ t).order = 0 := by
    intro q; rw [hcst, q.φ_C, HahnSeries.order_C]
  refine ⟨a j0, ha0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  obtain ⟨q, e, hD⟩ := dplace_surjK K hS R τ P
  have h1 := htu q
  rw [hDO q P e hD _ ha0, hord q P e hD, ht_ord q, zero_add] at h1
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
  have h2 : -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange K) P (a j0)) = D P := by
    have := mul_left_cancel₀ (show (e : ℤ) ≠ 0 by omega) h1
    exact this
  rw [← WithZero.exp_log (hvne _ _ ha0), ← h2, neg_neg]

/-- **M2-S25K (new; H-2 link 1: descent of principality from `Ck` to `K`; M1-S25 over `K`).**
On G5's curves, with `K` algebraic over ℚ (A1's `hK`) and an embedding `τ : K →+* Ck`: if `u ≠ 0`
has order `e·D(Q)` at every `DPlace` over a `K`-place `Q` (via `τ`, index `e`) and order `0` where
it sees no element of `FF(C_K)`, and `D` has degree `0`, then `D` is principal over `K`. -/
theorem principal_descentK {inp : AlgInput} (hS : superM1 inp.C = true)
    (K : Type) [Field K] [DecidableEq K] [CharZero K] (hK : Algebra.IsAlgebraic ℚ K)
    [Fact (Irreducible (inp.C.baseChange K).toPolyK)] {W : Type} [Inhabited W]
    (S : IrrCertSystem K W) (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K)
    (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S (inp.C.baseChange K) B mc Bi mci s) (m : Mults)
    (hm : Risch.GC.K.checkMults s m = true) (hdeg : degWK s m = 0)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : K →+* Ck)
    (D : Risch.GC.K.Divisor (inp.C.baseChange K))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange K) s m)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange K)) (e : ℕ),
      DOverK K R τ q Q e → (q.φ u).order = (e : ℤ) * D Q)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange K), a ≠ 0 →
      (q.φ (embRK K R τ a)).order = 0) → (q.φ u).order = 0) :
    ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange K) D 0 a := by
  exact principal_descentK_core hS K Ck L R τ D u hu hord hunseen

end Main

end Risch.AlgC.M2
