import Risch.AlgC.M4.P7.EulerBranch
import Risch.AlgC.M4.P7.WronskiTaylor
import Risch.AlgC.M4.P6.UnkBound
import Risch.AlgC.M4.P6.PrinSub
import Risch.AlgC.M4.P6.CompHelpP
import Risch.AlgC.M4.P6.DvdP
import Risch.AlgC.M4.Step56i

/-!
# ADR 0062 P7 (A1 step 3a): helpers for F-S1 on P

* `weight_le_of_ordInf'`: P6's weight bound from the orders at infinity, for each nonzero entry, without P6's
  `n ≤ M + 1` (that hypothesis only served to rule out a zero entry);
* `coeff_shift_eq_zero`: `[s^m] β(ξ + s) = 0` when `deg β < m`;
* weights of `F` (class P's shape), of the monomials `xⁱyʲ` of `holoIdxP`, and of `bivOfVec`;
* `ordAff_Ct`: the order of `(x − ξ)ᵈ` at a point of the curve.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4 Risch.AlgC.M4.P6

namespace Risch.AlgC.M4.P7

section Weight

variable {E : Type} [Field E]

theorem weight_le_of_ordInf' [IsAlgClosed E] [DecidableEq E] (n M : ℕ) (F : E[X][X])
    (hmon : F.coeff n = 1) (hsep : (topF n F).Separable) (b : Fin n → E[X])
    (h : ∀ u, (topF n F).IsRoot u → (((-(M : ℤ)) : ℤ) : WithTop ℤ) ≤ ordInfDatum (infDatumP n F) b u)
    (k : Fin n) (hk0 : b k ≠ 0) : (b k).natDegree + k ≤ M := by
  classical
  by_contra hcon
  push_neg at hcon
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

end Weight

section Shift

variable {E : Type} [Field E]

theorem eval₂_shift_coe (r : E[X]) (a : E) :
    r.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X) = ((taylor a r : E[X]) : PowerSeries E) := by
  have hring : (eval₂RingHom PowerSeries.C (PowerSeries.C a + PowerSeries.X) : E[X] →+* PowerSeries E) =
      (Polynomial.coeToPowerSeries.ringHom (R := E)).comp (Polynomial.compRingHom (X + C a)) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [Polynomial.coeToPowerSeries.ringHom]
    · simp [Polynomial.coeToPowerSeries.ringHom, add_comm]
  have h' := congrArg (fun φ : E[X] →+* PowerSeries E => φ r) hring
  simp only [coe_eval₂RingHom, RingHom.comp_apply] at h'
  rw [h', taylor_apply]
  simp [Polynomial.coeToPowerSeries.ringHom]

theorem coeff_shift_eq_zero (β : E[X]) (a : E) (m : ℕ) (hm : β = 0 ∨ β.natDegree < m) :
    PowerSeries.coeff m (β.eval₂ PowerSeries.C (PowerSeries.C a + PowerSeries.X)) = 0 := by
  rw [eval₂_shift_coe, Polynomial.coeff_coe]
  rcases hm with rfl | hm
  · simp
  · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hm)

end Shift

section Wt

variable {E : Type} [Field E] [DecidableEq E]

theorem wtLe_of_shape (n : ℕ) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) : WtLe F n := by
  intro k hk
  have : (F.coeff k).natDegree ≤ n - k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_contra h
    have := hsh k j h
    have : (n - k : ℕ) < j := by exact_mod_cast hj
    omega
  have hkn : k ≤ n := by
    obtain ⟨j, hj⟩ : ∃ j, (F.coeff k).coeff j ≠ 0 := by
      by_contra h; push_neg at h; exact hk (Polynomial.ext h)
    have := hsh k j hj; omega
  omega

theorem wtLe_hmon {n : ℕ} (ij : ℕ × ℕ) (hij : ij ∈ holoIdxP n) : WtLe (hmon ij : E[X][X]) (n - 3) := by
  have := mem_holoIdxP hij
  intro k hk
  simp only [hmon, coeff_monomial] at hk ⊢
  split_ifs at hk ⊢ with h
  · subst h; rw [natDegree_monomial, if_neg one_ne_zero]; omega
  · exact absurd rfl hk

theorem coeff_bivOfVec {n : ℕ} (w : Fin n → E[X]) (k : Fin n) : (bivOfVec w).coeff k = w k := by
  rw [bivOfVec, finsetSum_coeff, Finset.sum_eq_single k (fun j _ hj => by
    rw [coeff_monomial, if_neg (fun h => hj (Fin.ext h))]) (by simp), coeff_monomial, if_pos rfl]

theorem coeff_bivOfVec_ge {n : ℕ} (w : Fin n → E[X]) (k : ℕ) (hk : n ≤ k) : (bivOfVec w).coeff k = 0 := by
  rw [bivOfVec, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_monomial, if_neg (by have := j.2; omega)]

theorem wtLe_bivOfVec {n M : ℕ} (w : Fin n → E[X]) (hw : ∀ k, w k ≠ 0 → (w k).natDegree + k ≤ M) :
    WtLe (bivOfVec w) M := by
  intro k hk
  by_cases hkn : k < n
  · have := coeff_bivOfVec w ⟨k, hkn⟩
    simp only at this
    rw [this] at hk ⊢
    exact hw ⟨k, hkn⟩ hk
  · exact absurd (coeff_bivOfVec_ge w k (by omega)) hk

end Wt

section Ct

variable {E : Type} [Field E] [DecidableEq E]

theorem ordAff_Ct (F : E[X][X]) (ξ : E) (d : ℕ) (x y : E) (h0 : evalAt F x y = 0)
    (hsm : evalAt (dXL F) x y ≠ 0 ∨ evalAt (derivative F) x y ≠ 0) (hf : F.map (evalRingHom x) ≠ 0) :
    ordAff F (Polynomial.C ((X - Polynomial.C ξ) ^ d)) x y =
      if x = ξ then (d * (F.map (evalRingHom x)).rootMultiplicity y : ℕ∞) else 0 := by
  rw [ordAff_C F _ x y h0 hsm hf (pow_ne_zero _ (X_sub_C_ne_zero ξ))]
  split_ifs with hx
  · subst hx; rw [rootMultiplicity_X_sub_C_pow]
  · rw [rootMultiplicity_eq_zero (by simp [sub_eq_zero, hx]), Nat.cast_zero, zero_mul]

end Ct

end Risch.AlgC.M4.P7
