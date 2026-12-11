import Risch.AlgC.M4.P6.SpecP
import Risch.AlgC.M4.P6.RiemHelp

/-!
# ADR 0062 P6 (C, item (b)): the degree bound at infinity

`weight_le_of_ordInf` (the converse of `weight_of_span`, any characteristic): over an algebraically closed field, for
`F` of class P's shape, monic of degree `n`, with `F_n(1, ·)` separable, if `ordInf_u(b) ≥ −M` at every point at
infinity (and `n ≤ M + 1`) then every monomial `xˡyᵏ` of `b` has `k + l ≤ M`. With `d` the top total degree, the top
form `c(Y) = Σ [x^{d−k}]bₖ·Yᵏ` is nonzero of degree `< n`, so it misses one of the `n` roots `u` of `F_n(1, ·)`; there
`ordInf_u(b) = −d`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4

variable {E : Type} [Field E]

/-- The coefficients of `vStar` below `M − d` vanish, and the one at `M − d` is `c(U(0))`. -/
lemma coeff_vStar {n : ℕ} (M d : ℕ) (hdM : d ≤ M) (b : Fin n → E[X])
    (hb : ∀ k : Fin n, b k ≠ 0 → (b k).natDegree + k ≤ d) (U : PowerSeries E) :
    (∀ i < M - d, PowerSeries.coeff i (vStar M b U) = 0) ∧
      PowerSeries.coeff (M - d) (vStar M b U) =
        ∑ k : Fin n, (b k).coeff (d - k) * PowerSeries.constantCoeff U ^ (k : ℕ) := by
  have hP : ∀ k : Fin n, ∀ a, a < M - d →
      PowerSeries.coeff a ((reflect (M - k) (b k)).eval₂ PowerSeries.C PowerSeries.X) = 0 := by
    intro k a ha
    rw [eval₂_C_X_eq_coe, Polynomial.coeff_coe, coeff_reflect]
    by_cases hbk : b k = 0
    · rw [hbk, coeff_zero]
    have h := hb k hbk
    rw [revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [vStar, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun x hx => by
      rw [hP k x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), zero_mul]
  · rw [vStar, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (M - d, 0)]
    · rw [eval₂_C_X_eq_coe, Polynomial.coeff_coe, coeff_reflect, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_pow]
      by_cases hbk : b k = 0
      · simp [hbk]
      have h := hb k hbk
      rw [revAt_le (by omega), show M - k - (M - d) = d - k by omega]
    · intro x hx hne
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [hP k x.1 (by
        by_contra hge
        apply hne
        exact Prod.ext (by omega) (by omega)), zero_mul]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

/-- **The degree bound from the orders at infinity.** -/
theorem weight_le_of_ordInf [IsAlgClosed E] [DecidableEq E] (n M : ℕ) (hnM : n ≤ M + 1) (F : E[X][X])
    (hmon : F.coeff n = 1) (hsep : (topF n F).Separable) (b : Fin n → E[X])
    (h : ∀ u, (topF n F).IsRoot u → (((-(M : ℤ)) : ℤ) : WithTop ℤ) ≤ ordInfDatum (infDatumP n F) b u)
    (k : Fin n) : (b k).natDegree + k ≤ M := by
  classical
  by_contra hcon
  push_neg at hcon
  have hk0 : b k ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hcon; have := k.2; omega
  set f : Fin n → ℕ := fun j => if b j = 0 then 0 else (b j).natDegree + j with hf
  set d := Finset.univ.sup f with hd
  have hb : ∀ j : Fin n, b j ≠ 0 → (b j).natDegree + j ≤ d := fun j hj => by
    have := Finset.le_sup (f := f) (Finset.mem_univ j)
    simp only [hf, if_neg hj] at this
    exact this
  have hMd : M < d := lt_of_lt_of_le hcon (hb k hk0)
  obtain ⟨kmax, -, hkmax⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨k, Finset.mem_univ _⟩ f
  have hbmax : b kmax ≠ 0 := fun h0 => by
    rw [← hd, hf] at hkmax; simp only [h0, ↓reduceIte] at hkmax; omega
  have hdmax : (b kmax).natDegree + kmax = d := by
    have h2 : f kmax = (b kmax).natDegree + kmax := by
      show (if b kmax = 0 then 0 else (b kmax).natDegree + kmax) = _
      rw [if_neg hbmax]
    rw [← h2, hd, hkmax]
  -- the top form
  set c : E[X] := ∑ j : Fin n, Polynomial.C ((b j).coeff (d - j)) * X ^ (j : ℕ) with hc
  have hcoeff : c.coeff kmax = (b kmax).leadingCoeff := by
    rw [hc, finsetSum_coeff, Finset.sum_eq_single kmax]
    · rw [coeff_C_mul_X_pow, if_pos rfl, leadingCoeff, show d - kmax = (b kmax).natDegree by omega]
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg (fun h => hj (Fin.ext h.symm))]
    · simp
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, coeff_zero] at hcoeff; exact leadingCoeff_ne_zero.2 hbmax hcoeff.symm
  have hcdeg : c.natDegree < n := by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.2
    have : c.natDegree ≤ n - 1 := by
      rw [hc]
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.2; omega
    omega
  -- a root of `F_n(1, ·)` where the top form does not vanish
  have hT0 : topF n F ≠ 0 := hsep.ne_zero
  obtain ⟨u, hu, hcu⟩ : ∃ u, (topF n F).IsRoot u ∧ c.eval u ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsub : (topF n F).roots.toFinset ⊆ c.roots.toFinset := fun u hu => by
      rw [Multiset.mem_toFinset, mem_roots hc0]
      exact hall u ((mem_roots hT0).1 (Multiset.mem_toFinset.1 hu))
    have h1 := Finset.card_le_card hsub
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      topF_natDegree n F hmon] at h1
    have h2 := (Multiset.toFinset_card_le c.roots).trans (card_roots' c)
    omega
  have hs : (derivative (topF n F)).eval u ≠ 0 := Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id E) hsep hu
  -- the order at `u` is `−d`
  set M' := max d (n - 1)
  have hM' : ∀ j : Fin n, (b j).natDegree + j ≤ M' := fun j => by
    by_cases hj : b j = 0
    · rw [hj, natDegree_zero]; have := j.2; omega
    · exact (hb j hj).trans (le_max_left _ _)
  obtain ⟨hlow, hval⟩ := coeff_vStar M' d (le_max_left _ _) b hb (brInf n F u)
  rw [(brInf_spec n F u hu hs).2] at hval
  have hval' : PowerSeries.coeff (M' - d) (vStar M' b (brInf n F u)) = c.eval u := by
    rw [hval, hc, eval_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [eval_mul, eval_C, eval_pow, eval_X]
  have hord : (vStar M' b (brInf n F u)).order = ((M' - d : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.2 ⟨by rw [hval']; exact hcu, hlow⟩
  have hu' := h u hu
  rw [ordInf_eq n F u M' b hM', hord] at hu'
  have e : Risch.G5.ofENat ((M' - d : ℕ) : ℕ∞) = (((M' - d : ℕ) : ℤ) : WithTop ℤ) := rfl
  rw [e] at hu'
  norm_cast at hu'
  have hdM' : d ≤ M' := le_max_left _ _
  simp only [Int.subNatNat_eq_coe] at hu'
  omega

/-! ### The unknowns -/

/-- **P6-D8's unknowns.** The coefficients of `xˡyᵏ`, `k < n`, `k + l ≤ M`. -/
def unkP (n M : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun k => (List.range (M + 1 - k)).map fun l => (k, l)

lemma mem_unkP (n M : ℕ) (x : ℕ × ℕ) : x ∈ unkP n M ↔ x.1 < n ∧ x.1 + x.2 ≤ M := by
  simp only [unkP, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, l, hl, rfl⟩; exact ⟨hk, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, x.2, by omega, rfl⟩

lemma unkP_nodup (n M : ℕ) : (unkP n M).Nodup := by
  rw [unkP, List.nodup_flatMap]
  refine ⟨fun k _ => (List.nodup_range).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
  rw [Function.onFun, List.disjoint_left]
  intro x hx hx'
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l', -, h⟩ := List.mem_map.1 hx'
  exact hab (Prod.mk.inj h).1.symm

lemma unkP_get (n M : ℕ) (j : Fin (unkP n M).length) :
    ((unkP n M).get j).1 < n ∧ ((unkP n M).get j).1 + ((unkP n M).get j).2 ≤ M :=
  (mem_unkP n M _).1 (List.get_mem _ _)

end Risch.AlgC.M4.P6
