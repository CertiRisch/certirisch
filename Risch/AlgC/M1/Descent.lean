import Risch.AlgC.M1.DescentInf

/-!
# ADR 0054 stage M1g-b: M1-S25 `principal_descent`

* `exists_delta` (M1-S25-5): a polynomial `δ(x)` with `ord_P δ ≥ −D(P)` at every finite place.
* `exists_decomp` (M1-S25-6): `Σ bₖ(x) yᵏ` (`bₖ ∈ Ck[x]`) is `Σⱼ βⱼ·wⱼ`, the `βⱼ` a finite piece of a
  basis of `Ck` over `ℚ`, `wⱼ ∈ ℚ[x][y]`.
* **M1-S25 `principal_descent`**: `z = δ·u` has order `≥ 0` wherever `x` has (`hord` at places over
  finite `P`, `hunseen` elsewhere), so M1-S25d and M1-S25c give it polynomial coordinates; decompose
  `u = Σ βⱼ·(wⱼ/δ)`. CL (`cl_fin`, `cl_inf`) gives `ord_P(wⱼ/δ) ≥ D(P)` at every `P` for every `j`.
  A nonzero `a = wⱼ/δ` then has `div a ≥ D`, and if `div a > D` at some `P₀` then
  `a ∈ L(−D − P₀)`, of lifted degree `−1·deg(P₀) < 0` (`hdeg`), against `degK_liftDiv_nonneg`.
-/

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M1

section Delta
variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- Every finite place contains a nonzero polynomial in `x`. -/
lemma exists_pi_mem (v : HeightOneSpectrum (OC C)) :
    ∃ π : ℚ[X], π ≠ 0 ∧ algebraMap ℚ[X] (OC C) π ∈ v.asIdeal := by
  have h : v.asIdeal.under ℚ[X] ≠ ⊥ := fun h0 => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h0)
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨π, hπ0, hπ⟩

/-- **M1-S25-5. A polynomial `δ(x)` clearing `D`'s finite poles.** -/
lemma exists_delta (D : Divisor C) :
    ∃ δ : ℚ[X], δ ≠ 0 ∧ ∀ v : HeightOneSpectrum (OC C),
      Place.val C (.inl v) (algebraMap ℚ[X] (FF C) δ) ≤ WithZero.exp (D (.inl v)) := by
  classical
  choose π hπ0 hπv using exists_pi_mem (C := C)
  set S : Finset (HeightOneSpectrum (OC C)) := D.support.preimage Sum.inl Sum.inl_injective.injOn with hS
  set N : ℕ := ∑ P ∈ D.support, (D P).natAbs with hN
  refine ⟨∏ v ∈ S, π v ^ N, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hπ0 v), fun v => ?_⟩
  have hval : ∀ q : ℚ[X], Place.val C (.inl v) (algebraMap ℚ[X] (FF C) q) =
      v.valuation (FF C) (algebraMap (OC C) (FF C) (algebraMap ℚ[X] (OC C) q)) := fun q => by
    simp only [Place.val]; rw [← IsScalarTower.algebraMap_apply]
  have hle1 : ∀ q : ℚ[X], Place.val C (.inl v) (algebraMap ℚ[X] (FF C) q) ≤ 1 := fun q => by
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
  have hle1' : ∀ w, v.valuation (FF C) (algebraMap ℚ[X] (FF C) (π w)) ^ N ≤ 1 := fun w =>
    pow_le_one' (by have := hle1 (π w); simpa [Place.val] using this) N
  by_cases hv : v ∈ S
  · rw [← Finset.mul_prod_erase S _ hv]
    have hD : (D (.inl v)).natAbs ≤ N := by
      have hmem : (Sum.inl v : Place C) ∈ D.support := Finset.mem_preimage.1 hv
      exact Finset.single_le_sum (f := fun P => (D P).natAbs) (fun _ _ => Nat.zero_le _) hmem
    have hπ : v.valuation (FF C) (algebraMap ℚ[X] (FF C) (π v)) ≤ WithZero.exp (-1) := by
      apply hlt1
      have := (v.valuation_lt_one_iff_mem (K := FF C) _).2 (hπv v)
      rw [IsScalarTower.algebraMap_apply ℚ[X] (OC C) (FF C)]; exact this
    calc v.valuation (FF C) (algebraMap ℚ[X] (FF C) (π v)) ^ N *
          ∏ w ∈ S.erase v, v.valuation (FF C) (algebraMap ℚ[X] (FF C) (π w)) ^ N
        ≤ WithZero.exp (-1) ^ N * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le hπ N) (Finset.prod_le_one' fun w _ => hle1' w)
      _ = WithZero.exp (-(N : ℤ)) := by rw [mul_one, ← WithZero.exp_nsmul]; congr 1; simp
      _ ≤ WithZero.exp (D (.inl v)) := by
          rw [WithZero.exp_le_exp]; omega
  · have hD0 : D (.inl v) = 0 := by
      by_contra h
      exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    rw [hD0, WithZero.exp_zero]
    exact Finset.prod_le_one' fun w _ => hle1' w
end Delta

section Decomp
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- `embR` of an element of `ℚ[x][y]` in coordinates. -/
lemma embR_sum (R : AlgReal inp Ck L) (c : Fin inp.C.n → ℚ[X]) :
    embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (c k)) *
      yF inp.C ^ (k : ℕ)) = ∑ k, aeval R.x (c k) * R.y ^ (k : ℕ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, embR_y, ← IsScalarTower.algebraMap_apply, embR_ιA]

/-- **M1-S25-6. The `ℚ`-basis decomposition**: `Σ bₖ(x) yᵏ` with `bₖ ∈ Ck[x]` is `Σⱼ βⱼ·wⱼ` with the
`βⱼ` linearly independent over `ℚ` and `wⱼ ∈ ℚ[x][y]` (a finite piece of a basis of `Ck` over `ℚ`). -/
lemma exists_decomp (R : AlgReal inp Ck L) (b : Fin inp.C.n → Ck[X]) :
    ∃ (r : ℕ) (β : Fin r → Ck) (_ : LinearIndependent ℚ β) (c : Fin r → Fin inp.C.n → ℚ[X]),
      ∑ k, aeval R.x (b k) * R.y ^ (k : ℕ) = ∑ j, algebraMap Ck L (β j) *
        embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) *
          yF inp.C ^ (k : ℕ)) := by
  classical
  set hb := Module.Basis.ofVectorSpace ℚ Ck
  set supp : Finset (Module.Basis.ofVectorSpaceIndex ℚ Ck) := Finset.univ.biUnion fun k =>
    (b k).support.biUnion fun i => (hb.repr ((b k).coeff i)).support with hsupp
  set e : Fin supp.card ≃ supp := supp.equivFin.symm
  set β : Fin supp.card → Ck := fun j => hb (e j)
  have hβ : LinearIndependent ℚ β :=
    hb.linearIndependent.comp (fun j => ((e j : supp) : Module.Basis.ofVectorSpaceIndex ℚ Ck))
      (fun j₁ j₂ h => e.injective (Subtype.ext h))
  set c : Fin supp.card → Fin inp.C.n → ℚ[X] := fun j k =>
    ∑ i ∈ (b k).support, Polynomial.C (hb.repr ((b k).coeff i) (e j)) * X ^ i
  -- each coefficient expands over `supp`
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
    simp only [c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_ite_eq (b k).support m _
  have hbk : ∀ k, b k = ∑ j, Polynomial.C (β j) * (c j k).map (algebraMap ℚ Ck) := by
    intro k
    ext m
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, hcc]
    by_cases hm : m ∈ (b k).support
    · conv_lhs => rw [hexp k m]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos hm, Algebra.smul_def]; ring
    · rw [Polynomial.notMem_support_iff.1 hm]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg hm, map_zero, mul_zero]
  refine ⟨supp.card, β, hβ, c, ?_⟩
  simp_rw [embR_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hbk k, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, aeval_def, aeval_def, eval₂_map]
  have : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  rw [this]; ring
end Decomp

open Risch.GCInt in
/-- **M1-S25 v2 (descent of principality; the link M1-S9 → M1-S12ᵇ, M1-S11).** On G5's curves, let
`u ≠ 0` in a realization `L` have, at every place of `L` over a place `P` of `FF C` (index `e`),
order `e·D(P)` (`hord`), and order `0` at every place of `L` that sees no nonzero element of
`FF C` (`hunseen`; review H-1: places through points with transcendental coordinates lie over no
`P`). If `D` has degree `0` (`hdeg`, G5's lifted degree at any prime), then `D` is the divisor of a
function over `ℚ`. Proof route: `hunseen` and `powB_integral_Ck` put `u·δ(x)` in bounded power-basis
coordinates over `Ck[x]`; `dplace_surj` turns `hord` into `ℚ`-linear conditions, solvable over `Ck`,
hence over `ℚ` (rank invariance); a solution `a` has `div a ≥ D`, and `hdeg` gives equality. -/
theorem principal_descent {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C)
    (f : PQ) (hf : superF inp.C = some f) (p : ℕ) [Fact p.Prime]
    (hdeg : degK (liftDiv (p := p) inp.C f D) = 0)
    (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →
      (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ u).order = 0) :
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a := by
  classical
  obtain ⟨T, hT, hn2, hd2, hgcd, -⟩ := infData_facts hS
  have hTf : T = f := Option.some.inj (hT.symm.trans hf)
  subst hTf
  obtain ⟨δ, hδ0, hδ⟩ := exists_delta D
  set δF := algebraMap ℚ[X] (FF inp.C) δ with hδF
  have hδF0 : δF ≠ 0 := fun h0 => hδ0 (algebraMap_injective inp.C (h0.trans (map_zero _).symm))
  have hEδ : embR R δF ≠ 0 := (_root_.map_ne_zero _).2 hδF0
  -- `log` of a nonzero valuation
  have hvne : ∀ (P : Place inp.C) (a : FF inp.C), a ≠ 0 → Place.val inp.C P a ≠ 0 := fun P a ha => by
    rcases P with v | w
    · simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ha
    · simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha)
  have hDO : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e → ∀ a : FF inp.C, a ≠ 0 →
      (q.φ (embR R a)).order = (e : ℤ) * (-WithZero.log (Place.val inp.C P a)) := fun q P e hD a ha =>
    hD.2 a _ ha (by rw [neg_neg, WithZero.exp_log (hvne P a ha)])
  -- `z = δ·u` has order `≥ 0` wherever `x` has
  set z := embR R δF * u with hz
  have hzo : ∀ q : DPlace Ck L, 0 ≤ (q.φ R.x).order → 0 ≤ (q.φ z).order := by
    intro q hx
    have hφu : q.φ u ≠ 0 := (_root_.map_ne_zero _).2 hu
    have hφδ : q.φ (embR R δF) ≠ 0 := (_root_.map_ne_zero _).2 hEδ
    rw [hz, map_mul, HahnSeries.order_mul hφδ hφu]
    by_cases hseen : ∃ a : FF inp.C, a ≠ 0 ∧ (q.φ (embR R a)).order ≠ 0
    · obtain ⟨P, e, hD⟩ := dplace_over hS Ck L R q hseen
      rcases P with v | w
      · rw [hDO q _ e hD δF hδF0, hord q _ e hD]
        have h1 := hδ v
        rw [← WithZero.exp_log (hvne _ δF hδF0), WithZero.exp_le_exp] at h1
        have he : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
        nlinarith
      · exfalso
        have := x_order_neg_inr R q w e hD.1 hD.2
        omega
    · push Not at hseen
      rw [hseen δF hδF0, hunseen q hseen, add_zero]
  obtain ⟨b, hb⟩ := powB_integral_Ck hS Ck L R z (integral_of_orders hS Ck L R z hzo)
  obtain ⟨r, β, hβ, c, hdec⟩ := exists_decomp R b
  set w : Fin r → FF inp.C := fun j => ∑ k, algebraMap (RatFunc ℚ) (FF inp.C)
      (algebraMap ℚ[X] (RatFunc ℚ) (c j k)) * yF inp.C ^ (k : ℕ) with hw
  set a : Fin r → FF inp.C := fun j => w j / δF with ha
  have hzw : z = ∑ j, algebraMap Ck L (β j) * embR R (w j) := by rw [hb, hdec]
  have hua : u = ∑ j, algebraMap Ck L (β j) * embR R (a j) := by
    have : u = z / embR R δF := by rw [hz]; field_simp
    rw [this, hzw, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]; simp only; rw [map_div₀]; ring
  have hsum0 : ∑ j, algebraMap Ck L (β j) * embR R (a j) ≠ 0 := hua ▸ hu
  have hz0 : ∑ j, algebraMap Ck L (β j) * embR R (w j) ≠ 0 := by
    rw [← hzw, hz]; exact mul_ne_zero hEδ hu
  -- CL at every place
  have hCL : ∀ P j, Place.val inp.C P (a j) ≤ WithZero.exp (-D P) := by
    intro P
    rcases P with v | w'
    · exact cl_fin hS R v β hβ a (D (.inl v)) hsum0 fun q e hD => by rw [← hua, hord q _ e hD]
    · intro j
      set jδ := -WithZero.log (Place.val inp.C (.inr w') δF) with hjδ
      have h := cl_inf hS R w' β hβ c (D (.inr w') + jδ) hz0 (fun q e hD => by
        rw [← hzw, hz, map_mul, HahnSeries.order_mul ((_root_.map_ne_zero _).2 hEδ)
          ((_root_.map_ne_zero _).2 hu), hDO q _ e hD δF hδF0, hord q _ e hD]
        rw [← hjδ]; ring_nf; exact le_refl _) j
      show Place.val inp.C (.inr w') (w j / δF) ≤ _
      have hvd : Place.val inp.C (.inr w') (w j / δF) =
          Place.val inp.C (.inr w') (w j) / Place.val inp.C (.inr w') δF := by
        simp only [Place.val]; rw [map_div₀, map_div₀]
      rw [hvd, div_le_iff₀ (zero_lt_iff.2 (hvne _ δF hδF0))]
      have hδv : Place.val inp.C (.inr w') δF = WithZero.exp (-jδ) := by
        rw [hjδ, neg_neg, WithZero.exp_log (hvne _ δF hδF0)]
      rw [hδv, ← WithZero.exp_add]
      convert h using 2; ring
  -- some `a j` is nonzero
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hsum0 (Finset.sum_eq_zero fun j _ => by rw [hno j, map_zero, mul_zero])
  obtain ⟨j0, ha0⟩ := hex
  refine ⟨a j0, ha0, fun P => ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  refine le_antisymm (hCL P j0) ?_
  by_contra hlt
  push Not at hlt
  -- then `a ∈ L(−D − P)`, of negative degree
  have hlt' : Place.val inp.C P (a j0) ≤ WithZero.exp (-D P - 1) := by
    rw [← WithZero.exp_log (hvne P _ ha0)] at hlt ⊢
    rw [WithZero.exp_lt_exp] at hlt
    rw [WithZero.exp_le_exp]; omega
  have hmem : a j0 ∈ LSpace inp.C (-D - Finsupp.single P 1) := by
    intro P'
    by_cases hP : P' = P
    · subst hP; simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
        Finsupp.single_eq_same]; exact hlt'
    · simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply]
      rw [Finsupp.single_apply, if_neg (Ne.symm hP), sub_zero]
      exact hCL P' j0
  have hnn := degK_liftDiv_nonneg (p := p) inp.C hT (gwOf T) (gwOf_bezout hS hT) hgcd _ (a j0) hmem ha0
  rw [liftDiv_sub, degK_sub', show -D = (-1 : ℤ) • D by simp, liftDiv_zsmul, degK_zsmul, hdeg,
    liftDiv_single] at hnn
  have h1 := one_le_degK_ptsK (p := p) inp.C hT (gwOf T) (gwOf_bezout hS hT) P
  omega
end Risch.AlgC.M1

