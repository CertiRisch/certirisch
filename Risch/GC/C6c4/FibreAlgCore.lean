import Risch.GC.C6c4.Layer

/-!
# ADR 0065 C6c-4b L3, helpers over `F[X]` (Mathlib polynomials)

The polynomial-level facts behind `FibreAlg.lean`: products of distinct monic irreducibles, the prime lying under a
factor, the degree divisibility, the spanning count (`fibreSum`'s core) and the spanning relation over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Gate.FibC

open Polynomial

section Basic

variable {F : Type} [Field F]

/-- A product of monic polynomials is monic, of degree the sum of degrees. -/
theorem list_prod_monic : ∀ (L : List F[X]), (∀ g ∈ L, g.Monic) →
    L.prod.Monic ∧ L.prod.natDegree = (L.map natDegree).sum
  | [], _ => ⟨monic_one, by simp⟩
  | g :: L, h => by
    obtain ⟨h1, h2⟩ := list_prod_monic L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hg := h g List.mem_cons_self
    refine ⟨by rw [List.prod_cons]; exact hg.mul h1, ?_⟩
    rw [List.prod_cons, hg.natDegree_mul h1, h2, List.map_cons, List.sum_cons]

/-- Distinct monic irreducibles are coprime. -/
theorem coprime_of_ne {a b : F[X]} (ha : Irreducible a) (hb : Irreducible b) (ma : a.Monic) (mb : b.Monic)
    (hne : a ≠ b) : IsCoprime a b :=
  (ha.coprime_iff_not_dvd).2 fun h => hne (eq_of_monic_of_associated ma mb (ha.associated_of_dvd hb h))

theorem coprime_list_prod {a : F[X]} : ∀ (L : List F[X]), (∀ b ∈ L, IsCoprime a b) → IsCoprime a L.prod
  | [], _ => by simpa using isCoprime_one_right
  | b :: L, h => by
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (coprime_list_prod L fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A product of distinct monic irreducibles, each dividing `x`, divides `x`. -/
theorem list_prod_dvd : ∀ (L : List F[X]), L.Nodup → (∀ g ∈ L, g.Monic ∧ Irreducible g) →
    ∀ x, (∀ g ∈ L, g ∣ x) → L.prod ∣ x
  | [], _, _, x, _ => by simp
  | g :: L, hnd, h, x, hx => by
    rw [List.prod_cons]
    have hg := h g List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    refine IsCoprime.mul_dvd ?_ (hx g List.mem_cons_self)
      (list_prod_dvd L hnd'.2 (fun y hy => h y (List.mem_cons_of_mem _ hy)) x
        fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine coprime_list_prod L fun b hb => ?_
    have hb' := h b (List.mem_cons_of_mem _ hb)
    exact coprime_of_ne hg.2 hb'.2 hg.1 hb'.1 fun he => hnd'.1 (he ▸ hb)

theorem comp_list_prod (α : F[X]) : ∀ L : List F[X], L.prod.comp α = (L.map fun g => g.comp α).prod
  | [] => by simp
  | g :: L => by rw [List.prod_cons, mul_comp, comp_list_prod α L, List.map_cons, List.prod_cons]

/-- **The prime under a factor** (L3-3 over `F[X]`). -/
theorem over_uniqueP (Lp : List F[X]) (hLp : ∀ g ∈ Lp, g.Monic ∧ Irreducible g) (α μ : F[X])
    (hk : Irreducible μ) (hroot : μ ∣ Lp.prod.comp α) : ∃! π, π ∈ Lp ∧ μ ∣ π.comp α := by
  rw [comp_list_prod, hk.prime.dvd_prod_iff] at hroot
  obtain ⟨y, hy, hdy⟩ := hroot
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hy
  refine ⟨π, ⟨hπ, hdy⟩, fun π' ⟨hπ', hd'⟩ => ?_⟩
  by_contra hne
  have hc := (coprime_of_ne (hLp π' hπ').2 (hLp π hπ).2 (hLp π' hπ').1 (hLp π hπ).1 hne).map (compRingHom α)
  exact hk.not_isUnit (hc.isUnit_of_dvd' hd' hdy)

/-- `aeval` of `mk q` in `AdjoinRoot μ` is `mk` of the composition. -/
theorem aeval_mk_comp (μ p r : F[X]) : aeval (AdjoinRoot.mk μ r) p = AdjoinRoot.mk μ (p.comp r) := by
  rw [← AdjoinRoot.aeval_eq r, ← aeval_comp, AdjoinRoot.aeval_eq]

/-- **Degree divisibility** (L3-4 over `F[X]`, `π` not necessarily monic). -/
theorem deg_dvdP (μ π α : F[X]) (hk : Irreducible μ) (hj : Irreducible π) (h : μ ∣ π.comp α) :
    π.natDegree ∣ μ.natDegree := by
  have : Fact (Irreducible μ) := ⟨hk⟩
  have hne : μ ≠ 0 := hk.ne_zero
  have hπ0 : π ≠ 0 := hj.ne_zero
  have : Module.Finite F (AdjoinRoot μ) := (AdjoinRoot.powerBasis hne).finite
  set x := AdjoinRoot.mk μ α
  have hm : π * C π.leadingCoeff⁻¹ = minpoly F x := by
    refine minpoly.eq_of_irreducible_of_monic ?_ ?_ (monic_mul_leadingCoeff_inv hπ0)
    · exact (irreducible_mul_isUnit (isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hπ0)).isUnit)).2 hj
    · rw [map_mul, aeval_mk_comp, AdjoinRoot.mk_eq_zero.2 h, zero_mul]
  have hd := minpoly.degree_dvd (IsIntegral.of_finite F x)
  rw [← hm, natDegree_mul_leadingCoeff_inv _ hπ0] at hd
  have hf : Module.finrank F (AdjoinRoot μ) = μ.natDegree := finrank_quotient_span_eq_natDegree
  rwa [hf] at hd

end Basic

section Partition

/-- Summing over the parts of a partition of `L` by `s` (each element of `L` has exactly one part). -/
theorem sum_partition {α β : Type} [DecidableEq β] (w : α → ℕ) (p : β → α → Bool) (s : Finset β) :
    ∀ L : List α, (∀ x ∈ L, ∃! y, y ∈ s ∧ p y x = true) →
      (L.map w).sum = ∑ y ∈ s, ((L.filter (p y)).map w).sum
  | [], _ => by simp
  | a :: L, h => by
    have ih := sum_partition w p s L fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨y0, ⟨hy0, hpy0⟩, huniq⟩ := h a List.mem_cons_self
    have e : ∀ y ∈ s, ((List.filter (p y) (a :: L)).map w).sum =
        (if p y a = true then w a else 0) + ((L.filter (p y)).map w).sum := fun y _ => by
      rw [List.filter_cons]; split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← ih, List.map_cons, List.sum_cons,
      Finset.sum_eq_single y0 (fun y hy hne => if_neg fun hp => hne (huniq y ⟨hy, hp⟩))
        (fun h' => (h' hy0).elim), if_pos hpy0]

end Partition

section Span

variable {F : Type} [Field F] [DecidableEq F]

/-- In `F[X]/(mπ)` with `mπ ∣ π(α)`, `π` monic irreducible: `b(α)·X^i` lies in the span of `X^i α^a`, `a < deg π`. -/
theorem comp_mul_mem_span (mπ π α : F[X]) (hπm : π.Monic) (hπ1 : π ≠ 1) (hdvd : mπ ∣ π.comp α) (f : ℕ)
    (b : F[X]) (i : ℕ) (hi : i < f) :
    AdjoinRoot.mk mπ (b.comp α * X ^ i) ∈ Submodule.span F (Set.range fun ia : Fin f × Fin π.natDegree =>
      AdjoinRoot.mk mπ (X ^ (ia.1 : ℕ) * α ^ (ia.2 : ℕ))) := by
  have hb : AdjoinRoot.mk mπ (b.comp α) = AdjoinRoot.mk mπ ((b %ₘ π).comp α) := by
    conv_lhs => rw [← modByMonic_add_div b π]
    rw [add_comp, mul_comp, map_add, map_mul, AdjoinRoot.mk_eq_zero.2 hdvd, zero_mul, add_zero]
  have hlt := natDegree_modByMonic_lt b hπm hπ1
  rw [map_mul, hb, as_sum_range' (b %ₘ π) π.natDegree hlt]
  simp only [← C_mul_X_pow_eq_monomial, sum_comp, mul_comp, C_comp, X_pow_comp, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [Finset.mem_range] at ha
  have : AdjoinRoot.mk mπ (C ((b %ₘ π).coeff a) * α ^ a) * AdjoinRoot.mk mπ (X ^ i) =
      (b %ₘ π).coeff a • AdjoinRoot.mk mπ (X ^ i * α ^ a) := by
    rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul, ← map_mul]
    congr 1; ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i, hi⟩, ⟨a, ha⟩), rfl⟩)

/-- **The dimension bound** (`fibreSum`'s inequality): `deg mπ ≤ f·deg π`. -/
theorem deg_le_span (m mπ π α : F[X]) (hm0 : m ≠ 0) (hmπ : mπ.Monic) (hmπm : mπ ∣ m) (hπm : π.Monic)
    (hπ1 : π ≠ 1) (hdvd : mπ ∣ π.comp α) (f : ℕ)
    (hspan : ∀ l < m.natDegree, ∃ a : Fin f → F[X], m ∣ X ^ l - ∑ i, (a i).comp α * X ^ (i : ℕ)) :
    mπ.natDegree ≤ f * π.natDegree := by
  set V := Submodule.span F (Set.range fun ia : Fin f × Fin π.natDegree =>
      AdjoinRoot.mk mπ (X ^ (ia.1 : ℕ) * α ^ (ia.2 : ℕ)))
  have hle : mπ.natDegree ≤ m.natDegree := natDegree_le_of_dvd hmπm hm0
  have htop : V = ⊤ := by
    set pb := AdjoinRoot.powerBasis' hmπ
    rw [eq_top_iff, ← pb.basis.span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [pb.basis_eq_pow]
    have hl : (l : ℕ) < m.natDegree := lt_of_lt_of_le (by simpa [pb] using l.2) hle
    obtain ⟨a, ha⟩ := hspan l hl
    have hX : pb.gen ^ (l : ℕ) = AdjoinRoot.mk mπ (X ^ (l : ℕ)) := by
      simp [pb, AdjoinRoot.powerBasis'_gen, AdjoinRoot.mk_X]
    have hsum : AdjoinRoot.mk mπ (X ^ (l : ℕ)) = ∑ i, AdjoinRoot.mk mπ ((a i).comp α * X ^ (i : ℕ)) := by
      rw [← map_sum, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
      exact hmπm.trans ha
    rw [SetLike.mem_coe, hX, hsum]
    exact Submodule.sum_mem _ fun i _ => comp_mul_mem_span mπ π α hπm hπ1 hdvd f (a i) i i.2
  have h1 := finrank_le_of_span_eq_top htop
  have h2 : Module.finrank F (AdjoinRoot mπ) = mπ.natDegree := finrank_quotient_span_eq_natDegree
  rw [h2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  exact h1

/-- **`fibreSum` over `F[X]`.** -/
theorem fibreSumP (L Lp : List F[X]) (hL : L.Nodup) (hLi : ∀ g ∈ L, g.Monic ∧ Irreducible g) (hLp : Lp.Nodup)
    (hLpi : ∀ g ∈ Lp, g.Monic ∧ Irreducible g) (α : F[X]) (f : ℕ) (hroot : L.prod ∣ Lp.prod.comp α)
    (hdeg : L.prod.natDegree = f * Lp.prod.natDegree)
    (hspan : ∀ l < L.prod.natDegree, ∃ a : Fin f → F[X], L.prod ∣ X ^ l - ∑ i, (a i).comp α * X ^ (i : ℕ))
    (pd : F[X] → F[X] → Bool) (hpd : ∀ y ∈ Lp, ∀ μ ∈ L, pd y μ = true ↔ μ ∣ y.comp α)
    (π : F[X]) (hπ : π ∈ Lp) :
    ((L.filter (pd π)).map natDegree).sum = f * π.natDegree := by
  classical
  set s := Lp.toFinset
  have huniq : ∀ μ ∈ L, ∃! y, y ∈ s ∧ pd y μ = true := by
    intro μ hμ
    obtain ⟨y, ⟨hy, hdy⟩, hu⟩ := over_uniqueP Lp hLpi α μ (hLi μ hμ).2 ((List.dvd_prod hμ).trans hroot)
    refine ⟨y, ⟨List.mem_toFinset.2 hy, (hpd y hy μ hμ).2 hdy⟩, fun y' ⟨hy', hd'⟩ => ?_⟩
    exact hu y' ⟨List.mem_toFinset.1 hy', (hpd y' (List.mem_toFinset.1 hy') μ hμ).1 hd'⟩
  have hpart := sum_partition natDegree pd s L huniq
  have hm := list_prod_monic L fun g hg => (hLi g hg).1
  have hmp := list_prod_monic Lp fun g hg => (hLpi g hg).1
  have hle : ∀ y ∈ s, ((L.filter (pd y)).map natDegree).sum ≤ f * y.natDegree := by
    intro y hy
    have hy' := hLpi y (List.mem_toFinset.1 hy)
    have hsub := List.filter_sublist (p := pd y) (l := L)
    have hmy := list_prod_monic (L.filter (pd y)) fun g hg => (hLi g (hsub.subset hg)).1
    rw [← hmy.2]
    refine deg_le_span L.prod _ y α hm.1.ne_zero hmy.1 hsub.prod_dvd_prod hy'.1
      (fun h1 => hy'.2.not_isUnit (h1 ▸ isUnit_one)) ?_ f hspan
    refine list_prod_dvd _ (hL.filter _) (fun g hg => hLi g (hsub.subset hg)) _ fun g hg => ?_
    exact (hpd y (List.mem_toFinset.1 hy) g (hsub.subset hg)).1 (List.mem_filter.1 hg).2
  have hsum : ∑ y ∈ s, ((L.filter (pd y)).map natDegree).sum = ∑ y ∈ s, f * y.natDegree := by
    rw [← hpart, ← hm.2, hdeg, hmp.2, ← Finset.mul_sum, List.sum_toFinset _ hLp]
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsum π (List.mem_toFinset.2 hπ)

end Span

section SpanK

variable {K : Type} [Field K]

/-- **The spanning relation over `K`** (L3-6 over `K[X]`): `L = K[z]/μ` over `E = K(α(θ))` has degree
`f = deg μ / deg π`, so `θ^l` is an `E`-combination of `1, …, θ^{f-1}` (reduce `X^l` mod the minimal polynomial of `θ`
over `E`, of degree `≤ f`), and `E = K[α(θ)]`. -/
theorem exists_spanP (μ π α : K[X]) (hμ : Irreducible μ) (hπ : Irreducible π) (hroot : μ ∣ π.comp α) (l : ℕ) :
    ∃ a : Fin (μ.natDegree / π.natDegree) → K[X], μ ∣ X ^ l - ∑ i, (a i).comp α * X ^ (i : ℕ) := by
  have : Fact (Irreducible μ) := ⟨hμ⟩
  have hne : μ ≠ 0 := hμ.ne_zero
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have : Module.Finite K (AdjoinRoot μ) := (AdjoinRoot.powerBasis hne).finite
  set x := AdjoinRoot.mk μ α
  set β := AdjoinRoot.root μ
  set E := IntermediateField.adjoin K {x}
  have hxi : IsIntegral K x := IsIntegral.of_finite K x
  have hm : π * C π.leadingCoeff⁻¹ = minpoly K x := by
    refine minpoly.eq_of_irreducible_of_monic ?_ ?_ (monic_mul_leadingCoeff_inv hπ0)
    · exact (irreducible_mul_isUnit (isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hπ0)).isUnit)).2 hπ
    · rw [map_mul, aeval_mk_comp, AdjoinRoot.mk_eq_zero.2 hroot, zero_mul]
  have hE : Module.finrank K E = π.natDegree := by
    rw [IntermediateField.adjoin.finrank hxi, ← hm, natDegree_mul_leadingCoeff_inv _ hπ0]
  have hL : Module.finrank K (AdjoinRoot μ) = μ.natDegree := finrank_quotient_span_eq_natDegree
  have htower := Module.finrank_mul_finrank K E (AdjoinRoot μ)
  rw [hE, hL] at htower
  have hπpos : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
  have hf : Module.finrank E (AdjoinRoot μ) = μ.natDegree / π.natDegree := by
    rw [← htower, Nat.mul_div_cancel_left _ hπpos]
  have : Module.Finite E (AdjoinRoot μ) := Module.Finite.right K E (AdjoinRoot μ)
  have hβi : IsIntegral E β := IsIntegral.of_finite E β
  set qm := minpoly E β
  have hqm : qm.Monic := minpoly.monic hβi
  have hq1 : qm ≠ 1 := fun h => by
    have := minpoly.natDegree_pos hβi; rw [show minpoly E β = qm from rfl, h, natDegree_one] at this
    exact lt_irrefl 0 this
  have hdq : qm.natDegree ≤ μ.natDegree / π.natDegree := hf ▸ minpoly.natDegree_le β
  set r := (X ^ l : E[X]) %ₘ qm
  have hr : β ^ l = ∑ i ∈ Finset.range (μ.natDegree / π.natDegree), r.coeff i • β ^ i := by
    rw [← aeval_eq_sum_range' (lt_of_lt_of_le (natDegree_modByMonic_lt _ hqm hq1) hdq)]
    conv_lhs => rw [← aeval_X_pow (R := E) (n := l) β, ← modByMonic_add_div (X ^ l : E[X]) qm]
    rw [map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hmem : ∀ c : E, ∃ a : K[X], aeval x a = (c : AdjoinRoot μ) := by
    intro c
    have hc : (c : AdjoinRoot μ) ∈ E.toSubalgebra := c.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, ha⟩
  choose a ha using hmem
  refine ⟨fun i => a (r.coeff i), ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_sum, sub_eq_zero, map_pow, AdjoinRoot.mk_X, hr,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← aeval_mk_comp, ha, map_pow, AdjoinRoot.mk_X, Algebra.smul_def]
  rfl

/-- `deg π ∣ deg μ` (from `deg_dvdP`). -/
theorem deg_dvdK (μ π α : K[X]) (hμ : Irreducible μ) (hπ : Irreducible π) (hroot : μ ∣ π.comp α) :
    π.natDegree ∣ μ.natDegree := deg_dvdP μ π α hμ hπ hroot

end SpanK

section CPoly

open CompPoly Risch Risch.GC

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F]

theorem tp_list_prod : ∀ L : List (Poly F), tp L.prod = (L.map tp).prod
  | [] => by simp [CPolynomial.toPoly_one]
  | g :: L => by rw [List.prod_cons, CPolynomial.toPoly_mul, tp_list_prod L, List.map_cons, List.prod_cons]

theorem tp_symm (x : F[X]) : tp ((CPolynomial.ringEquiv (R := F)).symm x) = x := by
  rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]

theorem monic_of_lc {g : Poly F} (h : g.leadingCoeff = 1) : (tp g).Monic := by
  rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly, h]

theorem nred_eq_zero_iff' {μ : Poly F} (hm : (tp μ).Monic) (a : Poly F) : nred μ a = 0 ↔ tp μ ∣ tp a := by
  rw [← EuclideanDomain.mod_eq_zero, ← Risch.GC.toPoly_mod_monic hm, ← CPolynomial.toPoly_zero]
  exact ⟨fun h => by rw [← h]; rfl, fun h => CPolynomial.toPoly_injective h⟩

theorem foldl_rel {α β γ : Type} (R : α → β → Prop) (f : α → γ → α) (f' : β → γ → β)
    (hf : ∀ a b x, R a b → R (f a x) (f' b x)) :
    ∀ (l : List γ) (a : α) (b : β), R a b → R (l.foldl f a) (l.foldl f' b)
  | [], _, _, h => h
  | x :: l, a, b, h => foldl_rel R f f' hf l _ _ (hf a b x h)

theorem foldl_single {α γ : Type} (f : List α → γ → List α) (hf : ∀ acc i, ∃ x, f acc i = [x]) :
    ∀ (l : List γ) (acc : List α), l ≠ [] → ∃ x, l.foldl f acc = [x]
  | [], _, h => (h rfl).elim
  | [i], acc, _ => hf acc i
  | i :: j :: l, acc, _ => foldl_single f hf (j :: l) (f acc i) (List.cons_ne_nil _ _)

theorem foldl_horner {R : Type} [CommRing R] (y : R) (c : ℕ → R) : ∀ (n : ℕ) (v : R),
    (List.range n).reverse.foldl (fun acc i => acc * y + c i) v = v * y ^ n + ∑ i ∈ Finset.range n, c i * y ^ i
  | 0, v => by simp
  | n + 1, v => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons,
      foldl_horner y c n, Finset.sum_range_succ]
    ring

/-- `sevalQ μ 1 g [a]` is the singleton `[g(a) mod μ]`, up to `μ`. -/
theorem sevalQ_one_spec {μ : Poly F} (hm : (tp μ).Monic) (g a : Poly F) :
    ∃ x, sevalQ μ 1 g [a] = [x] ∧
      Ideal.Quotient.mk (Ideal.span {tp μ}) (tp x) =
        Ideal.Quotient.mk (Ideal.span {tp μ}) ((tp g).comp (tp a)) := by
  set Q := Ideal.Quotient.mk (Ideal.span {tp μ})
  have hstep : ∀ (acc : List (Poly F)) (i : ℕ), sadd 1 (smul' μ 1 acc [a]) [pCK (g.coeff i)] =
      [nred μ (lget acc 0 * a) + pCK (g.coeff i)] := fun acc i => by
    simp [sadd, smul', lget]
  have hQn : ∀ x : Poly F, Q (tp (nred μ x)) = Q (tp x) := fun x => by
    rw [nred, Risch.GC.toPoly_mod_monic hm, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      EuclideanDomain.mod_eq_sub_mul_div]
    exact ⟨-(tp x / tp μ), by ring⟩
  obtain ⟨x, hx⟩ := foldl_single (fun acc i => sadd 1 (smul' μ 1 acc [a]) [pCK (g.coeff i)])
    (fun acc i => ⟨_, hstep acc i⟩) (List.range (g.natDegree + 1)).reverse [] (by simp)
  refine ⟨x, hx, ?_⟩
  have hrel := foldl_rel (fun (acc : List (Poly F)) (v : _) => Q (tp (lget acc 0)) = v)
    (fun acc i => sadd 1 (smul' μ 1 acc [a]) [pCK (g.coeff i)])
    (fun v i => v * Q (tp a) + Q (C (g.coeff i)))
    (fun acc v i h => by
      show Q (tp (lget (sadd 1 (smul' μ 1 acc [a]) [pCK (g.coeff i)]) 0)) = _
      rw [hstep, ← h]
      simp only [lget, List.getD_cons_zero, CPolynomial.toPoly_add, map_add, hQn,
        CPolynomial.toPoly_mul, map_mul, pCK, CPolynomial.C_toPoly])
    (List.range (g.natDegree + 1)).reverse [] 0 (by simp [lget, CPolynomial.toPoly_zero])
  rw [hx, foldl_horner] at hrel
  simp only [lget, List.getD_cons_zero, zero_mul, zero_add] at hrel
  rw [hrel, comp, eval₂_eq_sum_range, map_sum, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, CPolynomial.coeff_toPoly]

/-- Monic division over a subring: divisibility over the field descends. -/
theorem dvd_of_map_subtype {K : Type} [Field K] (S : Subring K) {μ' h' : S[X]} (hmon : μ'.Monic)
    (h : μ'.map S.subtype ∣ h'.map S.subtype) : μ' ∣ h' := by
  refine (modByMonic_eq_zero_iff_dvd hmon).1 (Polynomial.map_injective S.subtype S.subtype_injective ?_)
  rw [map_modByMonic _ hmon, (modByMonic_eq_zero_iff_dvd (hmon.map _)).2 h, Polynomial.map_zero]

end CPoly

end Risch.GC.C6c.Gate.FibC
