import Risch.AlgC.M4.P6.OrdMul
import Risch.AlgC.M4.P6.RamWit

/-!
# ADR 0062 P6-S5 (assembly): a function whose orders dominate `r(x)`'s is divisible by `r`

`dvd_of_ordAff_ge` (the plane `dvd_of_ordK_ge`): on a curve `F = 0` (monic of degree `n` in `y`, smooth at its
affine points, over an algebraically closed field), if `B = Σ_{k<n} bₖ(x) yᵏ` has `ord_P(B) ≥ ord_P(r(x))` at every
affine point `P`, then `r ∣ bₖ` for every `k`.

- `ordAff_mul`: orders of products add (`evalSerL` is a ring map).
- `mult_le_of_ordAff`: if `ord_{(ξ, η)}(B) ≥ mult_η F(ξ, ·)` then `η` has at least that multiplicity in `B(ξ, ·)`.
  Moving `x` from the branch's `X(t)` to `ξ` changes `B` by a multiple of `X(t) − ξ` (`evalSerL_sub_dvd`), whose order
  is `mult_η F(ξ, ·)` (`ordAff_xsub`).
- So `F(ξ, ·)` divides `B(ξ, ·)`, which has degree `< n`, so `B(ξ, ·) = 0`, i.e. `(x − ξ) ∣ bₖ`. Induct on `r`'s
  roots.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.AlgC.M4

variable {E : Type} [Field E]

local notation "cc" => (PowerSeries.constantCoeff (R := E))

/-- **Orders of products add.** -/
lemma ordAff_mul (F P Q : E[X][X]) (ξ η : E) :
    ordAff F (P * Q) ξ η = ordAff F P ξ η + ordAff F Q ξ η := by
  rw [ordAff, ordAff, ordAff, evalSerL_eq_hom, evalSerL_eq_hom, evalSerL_eq_hom, map_mul, PowerSeries.order_mul]

/-- **The multiplicity of `η` in `B(ξ, ·)` is at least `F(ξ, ·)`'s when `B`'s order is.** -/
lemma mult_le_of_ordAff (F : E[X][X]) (ξ η : E) (h0 : evalAt F ξ η = 0)
    (hsm : evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) (hf : F.map (evalRingHom ξ) ≠ 0)
    (B : E[X][X]) (hg : B.map (evalRingHom ξ) ≠ 0)
    (hB : ((F.map (evalRingHom ξ)).rootMultiplicity η : ℕ∞) ≤ ordAff F B ξ η) :
    (F.map (evalRingHom ξ)).rootMultiplicity η ≤ (B.map (evalRingHom ξ)).rootMultiplicity η := by
  set e := (F.map (evalRingHom ξ)).rootMultiplicity η
  have hXs : cc (parP F ξ η).1 = ξ := cc_parP_fst F ξ η h0 hsm
  have hx := ordAff_xsub F ξ η h0 hsm hf
  rw [ordAff, evalSerL_C] at hx
  simp only [eval₂_sub, eval₂_X, eval₂_C] at hx
  -- `B(ξ, Ys)` has order at least `e`
  have hdiff := evalSerL_sub_dvd B (parP F ξ η).1 (PowerSeries.C ξ) (parP F ξ η).2
  have h1 : (e : ℕ∞) ≤ (evalSerL B (parP F ξ η).1 (parP F ξ η).2 -
      evalSerL B (PowerSeries.C ξ) (parP F ξ η).2).order := by
    obtain ⟨c, hc⟩ := hdiff
    rw [hc, PowerSeries.order_mul, hx]
    exact le_self_add
  have h2 : (e : ℕ∞) ≤ (evalSerL B (PowerSeries.C ξ) (parP F ξ η).2).order := by
    have := PowerSeries.min_order_le_order_add (evalSerL B (parP F ξ η).1 (parP F ξ η).2)
      (-(evalSerL B (parP F ξ η).1 (parP F ξ η).2 - evalSerL B (PowerSeries.C ξ) (parP F ξ η).2))
    rw [PowerSeries.order_neg, ← sub_eq_add_neg, sub_sub_cancel] at this
    exact le_trans (le_min hB h1) this
  rw [evalSerL_C_left] at h2
  set g := B.map (evalRingHom ξ)
  by_cases hy : evalAt (derivative F) ξ η ≠ 0
  · -- the y-branch: `e = 1`, and `g(η) = 0`
    simp only [parP, if_pos hy] at h2 hx
    have he : e = 1 := by
      simp only [add_sub_cancel_left, PowerSeries.order_X] at hx
      exact_mod_cast hx.symm
    rw [he] at h2 ⊢
    have hcc : cc ((g.map PowerSeries.C).eval (brY F ξ η)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.coeff_of_lt_order 0 (by exact_mod_cast lt_of_lt_of_le (by norm_num) h2)
    rw [eval_map, cc_eval₂_C, (brY_spec F ξ η h0 hy).2] at hcc
    exact (rootMultiplicity_pos hg).2 hcc
  · -- the x-branch: `Ys = η + s`, so `B(ξ, η + s) = shiftS g η`
    simp only [parP, if_neg hy] at h2
    have hs : (g.map PowerSeries.C).eval (PowerSeries.C η + PowerSeries.X) = shiftS g η := by
      rw [shiftS, eval_map, aeval_def]; rfl
    rw [hs, order_shift g η hg] at h2
    exact_mod_cast h2

variable [IsAlgClosed E]

/-- **`F(ξ, ·)` divides `B(ξ, ·)`, so `B(ξ, ·) = 0`.** -/
lemma fibre_zero_of_ordAff (n : ℕ) (F : E[X][X]) (hF : F.Monic) (hdeg : F.natDegree = n)
    (hsm : ∀ ξ η, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0)
    (B : E[X][X]) (hB : B.natDegree < n) (ξ : E)
    (h : ∀ η, evalAt F ξ η = 0 → ((F.map (evalRingHom ξ)).rootMultiplicity η : ℕ∞) ≤ ordAff F B ξ η) :
    B.map (evalRingHom ξ) = 0 := by
  classical
  set f := F.map (evalRingHom ξ)
  have hfm : f.Monic := hF.map _
  have hfd : f.natDegree = n := by
    show (F.map (evalRingHom ξ)).natDegree = n; rw [hF.natDegree_map, hdeg]
  by_contra hg
  set g := B.map (evalRingHom ξ)
  have hle : f.roots ≤ g.roots := by
    refine Multiset.le_iff_count.2 fun η => ?_
    rw [count_roots, count_roots]
    by_cases hη : f.IsRoot η
    · exact mult_le_of_ordAff F ξ η hη (hsm ξ η hη) hfm.ne_zero B hg (h η hη)
    · rw [rootMultiplicity_eq_zero hη]; exact Nat.zero_le _
  have hdvd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hg f.roots).2 hle
  have hcard : (f.roots.map fun a => X - Polynomial.C a).prod.natDegree = n := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, IsAlgClosed.card_roots_eq_natDegree, hfd]
  have := natDegree_le_of_dvd hdvd hg
  rw [hcard] at this
  have hgd : g.natDegree ≤ B.natDegree := natDegree_map_le
  omega

/-- **The plane `dvd_of_ordK_ge`.** -/
theorem dvd_of_ordAff_ge (n : ℕ) (F : E[X][X]) (hF : F.Monic) (hdeg : F.natDegree = n)
    (hsm : ∀ ξ η, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) :
    ∀ (r : E[X]), r ≠ 0 → ∀ (B : E[X][X]), B.natDegree < n →
      (∀ ξ η, evalAt F ξ η = 0 → ordAff F (Polynomial.C r) ξ η ≤ ordAff F B ξ η) →
      Polynomial.C r ∣ B := by
  intro r
  induction h : r.natDegree using Nat.strong_induction_on generalizing r with
  | _ d ih =>
    intro hr B hB hord
    by_cases hd : d = 0
    · subst hd
      rw [eq_C_of_natDegree_eq_zero h] at hr ⊢
      have hc : r.coeff 0 ≠ 0 := fun h0 => hr (by rw [h0, map_zero])
      exact ⟨Polynomial.C (Polynomial.C (r.coeff 0)⁻¹) * B, by
        rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, one_mul]⟩
    · obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root r (by rw [degree_eq_natDegree hr, h]; exact_mod_cast hd)
      obtain ⟨r', hr'⟩ := dvd_iff_isRoot.2 hξ
      have hr'0 : r' ≠ 0 := fun h0 => hr (by rw [hr', h0, mul_zero])
      have hd' : r'.natDegree < d := by
        rw [← h, hr', natDegree_mul (X_sub_C_ne_zero ξ) hr'0, natDegree_X_sub_C]; omega
      -- `(x − ξ) ∣ B`
      have hfin : ∀ ξ' η', evalAt F ξ' η' = 0 → ordAff F (Polynomial.C (X - Polynomial.C ξ)) ξ' η' ≠ ⊤ :=
        fun ξ' η' h0 => by
          rw [ordAff_C F _ ξ' η' h0 (hsm ξ' η' h0) ((hF.map _).ne_zero) (X_sub_C_ne_zero ξ)]
          exact WithTop.mul_ne_top (ENat.natCast_ne_top _) (ENat.natCast_ne_top _)
      have hB0 : B.map (evalRingHom ξ) = 0 := by
        refine fibre_zero_of_ordAff n F hF hdeg hsm B hB ξ fun η h0 => ?_
        have hx := ordAff_xsub F ξ η h0 (hsm ξ η h0) ((hF.map _).ne_zero)
        rw [← hx]
        refine le_trans ?_ (hord ξ η h0)
        rw [hr', map_mul, ordAff_mul]
        exact le_self_add
      obtain ⟨B', hB'⟩ : Polynomial.C (X - Polynomial.C ξ) ∣ B := by
        refine (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ?_
        have := congrArg (fun P => P.coeff k) hB0
        simp only [coeff_map, coe_evalRingHom, coeff_zero] at this
        exact dvd_iff_isRoot.2 this
      have hB'd : B'.natDegree < n := by
        have : B.natDegree = B'.natDegree := by
          rw [hB', natDegree_C_mul (by exact X_sub_C_ne_zero ξ)]
        omega
      have hord' : ∀ ξ' η', evalAt F ξ' η' = 0 → ordAff F (Polynomial.C r') ξ' η' ≤ ordAff F B' ξ' η' := by
        intro ξ' η' h0
        have h1 := hord ξ' η' h0
        rw [hr', map_mul, ordAff_mul, hB', ordAff_mul] at h1
        exact (WithTop.add_le_add_iff_left (hfin ξ' η' h0)).1 h1
      obtain ⟨Q, hQ⟩ := ih _ hd' r' rfl hr'0 B' hB'd hord'
      exact ⟨Q, by rw [hB', hQ, hr', map_mul, mul_assoc]⟩

end Risch.AlgC.M4.P6
