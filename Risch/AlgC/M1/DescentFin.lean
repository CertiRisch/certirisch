import Risch.AlgC.M1.RunNERem

/-!
# ADR 0054 stage M1g-b: M1-S25's descent at a finite place

* `coeff0_sum_aeval`: the constant coefficient of a polynomial expression in power series.
* `dplace_of_emb` (M1-S25-2): for every `ℚ`-embedding `σ` of the residue field of a finite place
  `P = v` into `Ck`, a place of `L` over `P` through the point `(σ x̄, σ ȳ)` (`exists_dplace`), on
  which the constant coefficient of an element of `OC C` is `σ` of its residue.
* `cl_fin` (M1-S25-3): if `u = Σ βⱼ·aⱼ` (`βⱼ` linearly independent over `ℚ`, `aⱼ ∈ FF C`) has order
  `≥ e·k` at every place of `L` over `P`, every `aⱼ` has order `≥ k` at `P`. Divide by the `aⱼ` of
  least order. The residues at the places `dplace_of_emb` gives then sum, over the embeddings, to
  `Σ βⱼ·Tr(γⱼ)` (`trace_eq_sum_embeddings`), and `Tr(1) = [κ(P) : ℚ] ≠ 0`.
-/

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.G5 IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M1

section Coeff0
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

lemma algebraMapQ_laurent (a : ℚ) :
    algebraMap ℚ (LaurentSeries Ck) a = HahnSeries.C (algebraMap ℚ Ck a) := by
  rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ Ck)]
  exact (map_ratCast (HahnSeries.C : Ck →+* LaurentSeries Ck) a).symm

lemma nn_C (c : Ck) : (0 : WithTop ℤ) ≤ (HahnSeries.C c : LaurentSeries Ck).orderTop ∧
    (HahnSeries.C c : LaurentSeries Ck).coeff 0 = c :=
  ⟨orderTop_C _, by rw [HahnSeries.C_apply, HahnSeries.coeff_single]; simp⟩

lemma nn_sum {ι : Type*} (t : Finset ι) (g : ι → LaurentSeries Ck)
    (hg : ∀ i ∈ t, (0 : WithTop ℤ) ≤ (g i).orderTop) :
    (0 : WithTop ℤ) ≤ (∑ i ∈ t, g i).orderTop ∧ (∑ i ∈ t, g i).coeff 0 = ∑ i ∈ t, (g i).coeff 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    exact ⟨le_trans (le_min h1 h2.1) HahnSeries.min_orderTop_le_orderTop_add,
      by rw [HahnSeries.coeff_add, h2.2]⟩

lemma coeff0_aevalQ {s : LaurentSeries Ck} (hs : (0 : WithTop ℤ) ≤ s.orderTop) (q : ℚ[X]) :
    (0 : WithTop ℤ) ≤ (aeval s q).orderTop ∧ (aeval s q).coeff 0 = q.eval₂ (algebraMap ℚ Ck) (s.coeff 0) := by
  classical
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, algebraMapQ_laurent]
    exact nn_C _
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨le_trans (le_min hp.1 hq.1) HahnSeries.min_orderTop_le_orderTop_add,
      by rw [HahnSeries.coeff_add, hp.2, hq.2]⟩
  | monomial k a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, eval₂_mul, eval₂_C, eval₂_X_pow, algebraMapQ_laurent]
    have hC := nn_C (algebraMap ℚ Ck a)
    have hp := coeff_zero_pow hs (k + 1)
    exact ⟨nonneg_mul hC.1 hp.1, by rw [coeff_zero_mul hC.1 hp.1, hC.2, hp.2]⟩

lemma coeff0_sum_aeval {s Y : LaurentSeries Ck} (hs : (0 : WithTop ℤ) ≤ s.orderTop)
    (hY : (0 : WithTop ℤ) ≤ Y.orderTop) {n : ℕ} (b : Fin n → ℚ[X]) :
    (0 : WithTop ℤ) ≤ (∑ k : Fin n, aeval s (b k) * Y ^ (k : ℕ)).orderTop ∧
      (∑ k : Fin n, aeval s (b k) * Y ^ (k : ℕ)).coeff 0 =
        ∑ k : Fin n, (b k).eval₂ (algebraMap ℚ Ck) (s.coeff 0) * Y.coeff 0 ^ (k : ℕ) := by
  classical
  have hterm : ∀ k : Fin n, (0 : WithTop ℤ) ≤ (aeval s (b k) * Y ^ (k : ℕ)).orderTop ∧
      (aeval s (b k) * Y ^ (k : ℕ)).coeff 0 = (b k).eval₂ (algebraMap ℚ Ck) (s.coeff 0) * Y.coeff 0 ^ (k : ℕ) :=
    fun k => by
      have h1 := coeff0_aevalQ hs (b k)
      have h2 := coeff_zero_pow hY k
      exact ⟨nonneg_mul h1.1 h2.1, by rw [coeff_zero_mul h1.1 h2.1, h1.2, h2.2]⟩
  have := nn_sum Finset.univ _ fun k _ => (hterm k).1
  exact ⟨this.1, by rw [this.2]; exact Finset.sum_congr rfl fun k _ => (hterm k).2⟩
end Coeff0

lemma order_pos_of {Ck : Type} [Field Ck] {f : LaurentSeries Ck} (hf : f ≠ 0)
    (h0 : (0 : WithTop ℤ) ≤ f.orderTop) (hc : f.coeff 0 = 0) : 1 ≤ f.order := by
  have h1 : 0 ≤ f.order := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h0; exact_mod_cast h0
  by_contra h
  have h2 : f.order = 0 := by omega
  exact hf (HahnSeries.coeff_order_eq_zero.1 (by rw [h2]; exact hc))

section Emb
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- `φ` of `embR` of a polynomial in `x` and `y` over `ℚ`. -/
lemma phi_embR_sum (R : AlgReal inp Ck L) (q : DPlace Ck L) (b : Fin inp.C.n → ℚ[X]) :
    q.φ (embR R (∑ k, algebraMap (RatFunc ℚ) (FF inp.C) (algebraMap ℚ[X] (RatFunc ℚ) (b k)) *
      yF inp.C ^ (k : ℕ))) = ∑ k, aeval (q.φ R.x) (b k) * (q.φ R.y) ^ (k : ℕ) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, embR_y, ← IsScalarTower.algebraMap_apply, embR_ιA, map_mul, map_pow]
  congr 1
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- **M1-S25-2 (a place of `L` over `P` for every embedding of `P`'s residue field).** -/
theorem dplace_of_emb (hS : superM1 inp.C = true) (R : AlgReal inp Ck L)
    (v : HeightOneSpectrum (OC inp.C)) (σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck) :
    ∃ (q : DPlace Ck L) (e : ℕ), DOver R q (.inl v) e ∧ (0 : WithTop ℤ) ≤ (q.φ R.x).orderTop ∧
      ∀ c : OC inp.C, (0 : WithTop ℤ) ≤ (q.φ (embR R c)).orderTop ∧
        (q.φ (embR R c)).coeff 0 = σ (Ideal.Quotient.mk _ c) := by
  classical
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have hgw := gwOf_bezout hS hT
  set mk := Ideal.Quotient.mk v.asIdeal
  set ρ : OC inp.C →+* Ck := (σ : (OC inp.C ⧸ v.asIdeal) →+* Ck).comp mk with hρ
  set ξ := ρ (algebraMap ℚ[X] (OC inp.C) X) with hξ
  set η := ρ (yOC inp.C) with hη
  have hρq : ∀ b : ℚ[X], ρ (algebraMap ℚ[X] (OC inp.C) b) = b.eval₂ (algebraMap ℚ Ck) ξ := by
    intro b
    have : ρ.comp (algebraMap ℚ[X] (OC inp.C)) = Polynomial.eval₂RingHom (algebraMap ℚ Ck) ξ := by
      refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
      show ρ (algebraMap ℚ[X] (OC inp.C) X) = Polynomial.eval₂ (algebraMap ℚ Ck) ξ X
      rw [eval₂_X]
    exact congrArg (fun g : ℚ[X] →+* Ck => g b) this
  -- `ρ c` from `c`'s coordinates
  have hρc : ∀ c : OC inp.C, ρ c = ∑ k : Fin inp.C.n,
      (coOC inp.C hT (gwOf T) hgw c k).eval₂ (algebraMap ℚ Ck) ξ * η ^ (k : ℕ) := by
    intro c
    have hA : c = ∑ k : Fin inp.C.n, algebraMap ℚ[X] (OC inp.C) (coOC inp.C hT (gwOf T) hgw c k) *
        yOC inp.C ^ (k : ℕ) := by
      apply Subtype.ext
      rw [coOC_spec inp.C hT (gwOf T) hgw c]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    conv_lhs => rw [hA]
    simp only [map_sum, map_mul, map_pow, hρq]
    rfl
  -- the point is on the curve
  have hon : η ^ inp.C.n = (tCk (Ck := Ck) T).eval ξ := by
    have hy : yOC inp.C ^ inp.C.n = algebraMap ℚ[X] (OC inp.C) (CPolynomial.toPoly T) := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      exact yF_pow_n hT
    rw [← map_pow, hy, hρq, tCk, eval_map]
  obtain ⟨q, D, hφ, hφy, -⟩ := exists_dplace hS R hT ξ η hon
  have hsx : q.φ R.x = D.s := by rw [← R.ψ_X, hφ, Hyp.expand_X]
  have hs0 : (0 : WithTop ℤ) ≤ D.s.orderTop ∧ D.s.coeff 0 = ξ := by
    have h1 : D.s = Cc ξ + (D.s - Cc ξ) := by ring
    have h2 : (0 : WithTop ℤ) ≤ (D.s - Cc ξ).orderTop := by
      rw [D.hse]; exact WithTop.coe_le_coe.2 (by have := D.he; omega)
    refine ⟨?_, ?_⟩
    · rw [h1]; exact le_trans (le_min (orderTop_C ξ) h2) HahnSeries.min_orderTop_le_orderTop_add
    · have h3 : (D.s - Cc ξ).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        rw [D.hse]; exact WithTop.coe_lt_coe.2 (by have := D.he; omega))
      rw [HahnSeries.coeff_sub, (nn_C ξ).2] at h3
      exact sub_eq_zero.1 h3
  have hval : ∀ c : OC inp.C, (0 : WithTop ℤ) ≤ (q.φ (embR R c)).orderTop ∧
      (q.φ (embR R c)).coeff 0 = σ (mk c) := by
    intro c
    have hc := coOC_spec inp.C hT (gwOf T) hgw c
    rw [hc, phi_embR_sum, hsx, hφy]
    have := coeff0_sum_aeval hs0.1 D.hY0 (coOC inp.C hT (gwOf T) hgw c)
    refine ⟨this.1, ?_⟩
    rw [this.2, hs0.2, D.hYc]
    exact (hρc c).symm
  -- the place is seen: a nonzero element of `v` has positive order
  obtain ⟨c0, hc0v, hc00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hc0F : (c0 : FF inp.C) ≠ 0 := fun h => hc00 (Subtype.ext h)
  have hφ0 : q.φ (embR R c0) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc0F)
  have hpos : 1 ≤ (q.φ (embR R c0)).order := by
    obtain ⟨h1, h2⟩ := hval c0
    rw [show mk c0 = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc0v, map_zero] at h2
    exact order_pos_of hφ0 h1 h2
  obtain ⟨P, e, hPe⟩ := dplace_over hS Ck L R q ⟨c0, hc0F, by omega⟩
  rcases P with v' | w
  · have hvv : v = v' := by
      have hle : v.asIdeal ≤ v'.asIdeal := by
        intro c hc
        by_cases hc0 : c = 0
        · rw [hc0]; exact v'.asIdeal.zero_mem
        have hcF : (c : FF inp.C) ≠ 0 := fun h => hc0 (Subtype.ext h)
        refine mem_of_order_pos R q v' e hPe.2 c hcF ?_
        have hφc : q.φ (embR R c) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hcF)
        obtain ⟨h1, h2⟩ := hval c
        rw [show mk c = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero] at h2
        exact order_pos_of hφc h1 h2
      have := v.isMaximal.eq_of_le v'.isPrime.ne_top hle
      cases v; cases v'; simp only at this; subst this; rfl
    subst hvv
    exact ⟨q, e, hPe, by rw [hsx]; exact hs0.1, hval⟩
  · exfalso
    have hneg := x_order_neg_inr R q w e hPe.1 hPe.2
    have hx0 : q.φ R.x ≠ 0 := by
      rw [← embR_x]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 (by
        rw [xF_eq_algebraMap]; intro h0
        exact X_ne_zero (algebraMap_injective inp.C (h0.trans (map_zero _).symm))))
    have := hs0.1
    rw [← hsx, ← HahnSeries.order_eq_orderTop_of_ne_zero hx0] at this
    have := WithTop.coe_le_coe.1 this
    omega
end Emb

lemma nn_div_of_mul {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {f g h : LaurentSeries Ck}
    (hfg : f * g = h) (hg : (0 : WithTop ℤ) ≤ g.orderTop) (hg0 : g.coeff 0 ≠ 0)
    (hh : (0 : WithTop ℤ) ≤ h.orderTop) :
    (0 : WithTop ℤ) ≤ f.orderTop ∧ f.coeff 0 = h.coeff 0 / g.coeff 0 := by
  classical
  have hgne : g ≠ 0 := fun h0 => hg0 (by rw [h0]; rfl)
  have hgo : g.orderTop = 0 := by
    refine le_antisymm ?_ hg
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hgne]
    exact WithTop.coe_le_coe.2 (HahnSeries.order_le_of_coeff_ne_zero hg0)
  have hf : (0 : WithTop ℤ) ≤ f.orderTop := by
    have := HahnSeries.orderTop_mul (x := f) (y := g)
    rw [hfg, hgo, add_zero] at this
    rw [← this]; exact hh
  refine ⟨hf, ?_⟩
  rw [← hfg, coeff_zero_mul hf hg, mul_div_cancel_right₀ _ hg0]

section CL
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck]
  [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- **M1-S25-3 (CL at a finite place).** If `u = Σ βⱼ·aⱼ` (`βⱼ` linearly independent over `ℚ`,
`aⱼ ∈ FF C`) has order `≥ e·k` at every place of `L` over `P` (index `e`), then every `aⱼ` has
order `≥ k` at `P`. The residues at the places of `L` over `P`, one per embedding of `P`'s residue
field, sum to traces over `ℚ`. -/
theorem cl_fin (hS : superM1 inp.C = true) (R : AlgReal inp Ck L) (v : HeightOneSpectrum (OC inp.C))
    {r : ℕ} (β : Fin r → Ck) (hβ : LinearIndependent ℚ β) (a : Fin r → FF inp.C) (k : ℤ)
    (hu : ∑ j, algebraMap Ck L (β j) * embR R (a j) ≠ 0)
    (h : ∀ (q : DPlace Ck L) (e : ℕ), DOver R q (.inl v) e →
      (e : ℤ) * k ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (a j))).order) :
    ∀ j, Place.val inp.C (.inl v) (a j) ≤ WithZero.exp (-k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j1, hj1⟩ := hcon
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => Place.val inp.C (.inl v) (a j)) hne
  have hlt0 : WithZero.exp (-k) < Place.val inp.C (.inl v) (a j0) :=
    lt_of_lt_of_le hj1 (hj0 j1 (Finset.mem_univ _))
  have ha0 : a j0 ≠ 0 := by
    intro h0; rw [h0] at hlt0; simp only [Place.val, map_zero] at hlt0
    exact absurd hlt0 (not_lt.2 zero_le)
  have hv0 : Place.val inp.C (.inl v) (a j0) ≠ 0 := by
    simp only [Place.val]; exact (Valuation.ne_zero_iff _).2 ha0
  set m : ℤ := -WithZero.log (Place.val inp.C (.inl v) (a j0)) with hm
  have hvm : Place.val inp.C (.inl v) (a j0) = WithZero.exp (-m) := by
    rw [hm, neg_neg, WithZero.exp_log hv0]
  have hmk : m < k := by
    rw [hvm, WithZero.exp_lt_exp] at hlt0; omega
  set b : Fin r → FF inp.C := fun j => a j / a j0 with hb
  have hbv : ∀ j, v.valuation (FF inp.C) (b j) ≤ 1 := fun j => by
    have h1 := hj0 j (Finset.mem_univ _)
    simp only [Place.val] at h1 hv0
    rw [hb, map_div₀]
    exact div_le_one_of_le₀ h1 zero_le
  choose n d hnd using fun j => v.exists_primeCompl_mul_eq_of_integer (K := FF inp.C) (b j) (hbv j)
  haveI := v.isMaximal
  letI : Field (OC inp.C ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Algebra.FiniteType ℚ (OC inp.C) :=
    Algebra.FiniteType.trans (S := ℚ[X]) inferInstance inferInstance
  have : Algebra.FiniteType ℚ (OC inp.C ⧸ v.asIdeal) :=
    Algebra.FiniteType.trans (S := OC inp.C) inferInstance inferInstance
  have : Module.Finite ℚ (OC inp.C ⧸ v.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing ℚ (OC inp.C ⧸ v.asIdeal)
  set mk := Ideal.Quotient.mk v.asIdeal
  have hd0 : ∀ j, mk (d j : OC inp.C) ≠ 0 := fun j h0 =>
    (d j).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  set γ : Fin r → OC inp.C ⧸ v.asIdeal := fun j => mk (n j) / mk (d j) with hγ
  -- at each embedding, the residues cancel
  have hσ : ∀ σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck, ∑ j, β j * σ (γ j) = 0 := by
    intro σ
    obtain ⟨q, e, hD, -, hval⟩ := dplace_of_emb hS R v σ
    have hbj : ∀ j, (0 : WithTop ℤ) ≤ (q.φ (embR R (b j))).orderTop ∧
        (q.φ (embR R (b j))).coeff 0 = σ (γ j) := fun j => by
      have hm' : q.φ (embR R (b j)) * q.φ (embR R (d j : OC inp.C)) = q.φ (embR R (n j : OC inp.C)) := by
        rw [← map_mul, ← map_mul]; exact congrArg (fun z => q.φ (embR R z)) (hnd j)
      obtain ⟨h1, h2⟩ := hval (d j)
      obtain ⟨h3, h4⟩ := hval (n j)
      have hσd : σ (mk (d j)) ≠ 0 := fun h0 => hd0 j (σ.toRingHom.injective (by
        rw [map_zero]; exact h0))
      obtain ⟨h5, h6⟩ := nn_div_of_mul hm' h1 (by rw [h2]; exact hσd) h3
      exact ⟨h5, by rw [h6, h2, h4, hγ, map_div₀]⟩
    have hU : ∑ j, algebraMap Ck L (β j) * embR R (a j) =
        embR R (a j0) * ∑ j, algebraMap Ck L (β j) * embR R (b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hea : embR R (a j0) ≠ 0 := (_root_.map_ne_zero _).2 ha0
      rw [hb, map_div₀]; field_simp
    have hU0 : ∑ j, algebraMap Ck L (β j) * embR R (b j) ≠ 0 := by
      intro h0; rw [hU, h0, mul_zero] at hu; exact hu rfl
    have hφa : q.φ (embR R (a j0)) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
    have hφU : q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j)) ≠ 0 := (_root_.map_ne_zero _).2 hU0
    have hord := h q e hD
    rw [hU, map_mul, HahnSeries.order_mul hφa hφU, hD.2 (a j0) m ha0 hvm] at hord
    have he1 : (1 : ℤ) ≤ e := by exact_mod_cast hD.1
    have hpos : 1 ≤ (q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j))).order := by nlinarith
    have hφsum : q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j)) =
        ∑ j, HahnSeries.C (β j) * q.φ (embR R (b j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, q.φ_C]
    have hterm : ∀ j, (0 : WithTop ℤ) ≤ (HahnSeries.C (β j) * q.φ (embR R (b j))).orderTop ∧
        (HahnSeries.C (β j) * q.φ (embR R (b j))).coeff 0 = β j * σ (γ j) := fun j => by
      have hC := nn_C (β j)
      exact ⟨nonneg_mul hC.1 (hbj j).1, by rw [coeff_zero_mul hC.1 (hbj j).1, hC.2, (hbj j).2]⟩
    have hs := nn_sum Finset.univ _ fun j _ => (hterm j).1
    have hc0 : (q.φ (∑ j, algebraMap Ck L (β j) * embR R (b j))).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hφsum, hs.2] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2.symm
  -- sum over the embeddings: traces
  have htr : ∑ j, (Algebra.trace ℚ (OC inp.C ⧸ v.asIdeal) (γ j)) • β j = 0 := by
    have h1 : ∑ σ : (OC inp.C ⧸ v.asIdeal) →ₐ[ℚ] Ck, ∑ j, β j * σ (γ j) = 0 :=
      Finset.sum_eq_zero fun σ _ => hσ σ
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← trace_eq_sum_embeddings Ck (K := ℚ), Algebra.smul_def, mul_comm]
  have hz := (Fintype.linearIndependent_iff.1 hβ) _ htr j0
  have hγ0 : γ j0 = 1 := by
    have h1 := hnd j0
    simp only [hb, div_self ha0, one_mul] at h1
    have h2 : (d j0 : OC inp.C) = n j0 := (IsFractionRing.injective (OC inp.C) (FF inp.C)) h1
    rw [hγ]; simp only; rw [← h2, div_self (hd0 j0)]
  rw [hγ0, show (1 : OC inp.C ⧸ v.asIdeal) = algebraMap ℚ _ 1 from (map_one _).symm,
    Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hz
  exact Module.finrank_pos.ne' hz
end CL
end Risch.AlgC.M1
