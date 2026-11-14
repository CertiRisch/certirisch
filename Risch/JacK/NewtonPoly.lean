import Risch.JacK.Residue

/-!
# ADR 0027 T7, part 3: the Newton polygon of `u` over `ℚ̄_p` (stage K4)

For a monic `U` over `𝕂 = ℚ̄_p` and a scale `κ` such that `κU` is integral, with a unit coefficient
at `j₀` and every higher coefficient in `𝓂`: exactly `j₀` roots of `U` are integral, and the
reduction of `κU` is a nonzero multiple of `∏_{‖α‖ ≤ 1} (X − ᾱ)` (`newton_poly`). This is how the
checker's `finPart` (K3) reads the centres of `u`'s roots.

Proof: `U = ∏_{‖α‖≤1}(X − α) · ∏_{‖β‖>1}(X − β) = c · V · Π` with `Π = ∏(1 − β⁻¹X) ≡ 1 (mod 𝓂)`, so
`κU = λ·W`, `W = VΠ` integral with `W̄ = V̄` monic of degree `m = #{‖α‖ ≤ 1}`; comparing the
coefficients `j₀` and `m` gives `‖λ‖ = 1` and `m = j₀`.
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-! ## The reduction of an element -/

/-- `x` in `𝒪[𝕂]` (`0` outside). -/
noncomputable def lift (x : 𝕂) : 𝒪[𝕂] := if h : ‖x‖ ≤ 1 then ⟨x, (mem_integer_iff' x).2 h⟩ else 0

lemma lift_coe {x : 𝕂} (h : ‖x‖ ≤ 1) : ((lift x : 𝒪[𝕂]) : 𝕂) = x := by simp [lift, h]

lemma lift_of_coe (x : 𝒪[𝕂]) : lift (x : 𝕂) = x :=
  Subtype.ext (lift_coe ((mem_integer_iff' _).1 x.2))

/-- The reduction of `x ∈ 𝕂` (`0` outside `𝒪[𝕂]`). -/
noncomputable def rd (x : 𝕂) : 𝓀[𝕂] := resK (lift x)

lemma rd_coe (x : 𝒪[𝕂]) : rd (x : 𝕂) = resK x := by rw [rd, lift_of_coe]

lemma rd_eq_iff {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd x = rd y ↔ ‖x - y‖ < 1 := by
  rw [rd, rd, resK_eq_iff, lift_coe hx, lift_coe hy]

lemma rd_eq_zero_iff {x : 𝕂} (hx : ‖x‖ ≤ 1) : rd x = 0 ↔ ‖x‖ < 1 := by
  rw [rd, resK_eq_zero_iff, lift_coe hx]

lemma rd_mul {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x * y) = rd x * rd y := by
  have : x * y = ((lift x * lift y : 𝒪[𝕂]) : 𝕂) := by
    rw [Subring.coe_mul, lift_coe hx, lift_coe hy]
  rw [this, rd_coe, map_mul, rd, rd]

lemma rd_add {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x + y) = rd x + rd y := by
  have : x + y = ((lift x + lift y : 𝒪[𝕂]) : 𝕂) := by
    rw [Subring.coe_add, lift_coe hx, lift_coe hy]
  rw [this, rd_coe, map_add, rd, rd]

lemma rd_sub {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : rd (x - y) = rd x - rd y := by
  have : x - y = ((lift x - lift y : 𝒪[𝕂]) : 𝕂) := by
    rw [AddSubgroupClass.coe_sub, lift_coe hx, lift_coe hy]
  rw [this, rd_coe, map_sub, rd, rd]

lemma rd_one : rd (1 : 𝕂) = 1 := by
  rw [show (1 : 𝕂) = ((1 : 𝒪[𝕂]) : 𝕂) from rfl, rd_coe, map_one]

lemma norm_eq_one_of_rd_ne_zero {x : 𝕂} (hx : ‖x‖ ≤ 1) (h : rd x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun hlt => h ((rd_eq_zero_iff hx).2 hlt))

/-! ## Integral polynomials -/

local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

lemma norm_coeff_map_le (W : 𝒪[𝕂][X]) (j : ℕ) : ‖(W.map ι).coeff j‖ ≤ 1 := by
  rw [coeff_map]; exact (mem_integer_iff' _).1 (W.coeff j).2

lemma rd_coeff_map (W : 𝒪[𝕂][X]) (j : ℕ) : rd ((W.map ι).coeff j) = (W.map resK).coeff j := by
  rw [coeff_map, coeff_map]; exact rd_coe _

/-! ## The Newton polygon -/

/-- The roots of `U` in the closed unit disc. -/
noncomputable def finRoots (U : 𝕂[X]) : Multiset 𝕂 := U.roots.filter fun α => ‖α‖ ≤ 1

/-- `∏_{‖α‖ ≤ 1} (X − ᾱ)` over the residue field. -/
noncomputable def finRed (U : 𝕂[X]) : 𝓀[𝕂][X] := ((finRoots U).map fun α => X - C (rd α)).prod

lemma finRed_monic (U : 𝕂[X]) : (finRed U).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma finRed_natDegree (U : 𝕂[X]) : (finRed U).natDegree = (finRoots U).card := by
  rw [finRed, natDegree_multiset_prod_of_monic _ fun _ ha => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha; exact monic_X_sub_C _]
  simp

lemma finRed_roots (U : 𝕂[X]) : (finRed U).roots = (finRoots U).map rd := by
  rw [finRed, show (fun α => X - C (rd α)) = (fun a => X - C a) ∘ (rd : 𝕂 → 𝓀[𝕂]) from rfl,
    ← Multiset.map_map, roots_multiset_prod_X_sub_C]

/-- The integral factorisation: `U = C c · (V · Π).map ι`, `V̄ = finRed U`, `Π̄ = 1`. -/
lemma factor_integral [IsAlgClosed 𝕂] {U : 𝕂[X]} (hU : U.Monic) :
    ∃ (c : 𝕂) (W : 𝒪[𝕂][X]), U = C c * W.map ι ∧ W.map resK = finRed U := by
  classical
  set S := finRoots U
  set T := U.roots.filter fun α => ¬ ‖α‖ ≤ 1
  have hsplit : U = (U.roots.map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hU IsAlgClosed.card_roots_eq_natDegree).symm
  have hST : U.roots = S + T := (Multiset.filter_add_not _ _).symm
  have hT0 : ∀ β ∈ T, β ≠ 0 := by
    intro β hβ h0
    have := (Multiset.mem_filter.1 hβ).2
    rw [h0, norm_zero] at this
    exact this zero_le_one
  have hTinv : ∀ β ∈ T, ‖β⁻¹‖ ≤ 1 := by
    intro β hβ
    have h := (Multiset.mem_filter.1 hβ).2
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
  have hTinv' : ∀ β ∈ T, ‖β⁻¹‖ < 1 := by
    intro β hβ
    have h := (Multiset.mem_filter.1 hβ).2
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 h)
  refine ⟨(T.map fun β => -β).prod,
    (S.map fun α => X - C (lift α)).prod * (T.map fun β => 1 - C (lift β⁻¹) * X).prod, ?_, ?_⟩
  · rw [Polynomial.map_mul, Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    have hS : (S.map ((Polynomial.map ι) ∘ fun α => X - C (lift α))) = S.map fun a => X - C a := by
      refine Multiset.map_congr rfl fun α hα => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
      rw [show ι (lift α) = (lift α : 𝕂) from rfl, lift_coe (Multiset.mem_filter.1 hα).2]
    have hT : (T.map ((Polynomial.map ι) ∘ fun β => 1 - C (lift β⁻¹) * X)) =
        T.map fun β => 1 - C β⁻¹ * X := by
      refine Multiset.map_congr rfl fun β hβ => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
        map_X, map_C]
      rw [show ι (lift β⁻¹) = (lift β⁻¹ : 𝕂) from rfl, lift_coe (hTinv β hβ)]
    rw [hS, hT]
    conv_lhs => rw [hsplit, hST, Multiset.map_add, Multiset.prod_add]
    have hTprod : (T.map fun a => X - C a).prod =
        C (T.map fun β => -β).prod * (T.map fun β => 1 - C β⁻¹ * X).prod := by
      rw [map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun β hβ => ?_
      simp only [Function.comp_apply]
      have h1 : -β * β⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ (hT0 β hβ)]
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, h1, C_neg, C_neg, C_1]
      ring
    rw [hTprod]; ring
  · rw [Polynomial.map_mul, Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    have hT : (T.map ((Polynomial.map resK) ∘ fun β => 1 - C (lift β⁻¹) * X)) = T.map fun _ => 1 := by
      refine Multiset.map_congr rfl fun β hβ => ?_
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
        map_X, map_C]
      have : resK (lift β⁻¹) = 0 := by
        rw [resK_eq_zero_iff, lift_coe (hTinv β hβ)]; exact hTinv' β hβ
      rw [this, C_0, zero_mul, sub_zero]
    rw [hT, Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one, finRed]
    congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    rfl

/-- **The Newton polygon (finite part).** -/
theorem newton_poly [IsAlgClosed 𝕂] {U : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} {j0 : ℕ}
    (hint : ∀ j, ‖κ * U.coeff j‖ ≤ 1) (hj0 : ‖κ * U.coeff j0‖ = 1)
    (habove : ∀ j, j0 < j → ‖κ * U.coeff j‖ < 1) :
    (finRoots U).card = j0 ∧
      ∃ μ : 𝓀[𝕂], μ ≠ 0 ∧ ∀ j, rd (κ * U.coeff j) = μ * (finRed U).coeff j := by
  obtain ⟨c, W, hUW, hWr⟩ := factor_integral hU
  set m := (finRoots U).card
  set lam := κ * c
  have hcoef : ∀ j, κ * U.coeff j = lam * (W.map ι).coeff j := fun j => by
    rw [hUW, coeff_C_mul]; ring
  have hWm : rd ((W.map ι).coeff m) = 1 := by
    rw [rd_coeff_map, hWr, show m = (finRed U).natDegree from (finRed_natDegree U).symm,
      (finRed_monic U).coeff_natDegree]
  have hWabove : ∀ j, m < j → ‖(W.map ι).coeff j‖ < 1 := by
    intro j hj
    rw [← rd_eq_zero_iff (norm_coeff_map_le W j), rd_coeff_map, hWr]
    exact coeff_eq_zero_of_natDegree_lt (by rw [finRed_natDegree]; exact hj)
  have hWm1 : ‖(W.map ι).coeff m‖ = 1 :=
    norm_eq_one_of_rd_ne_zero (norm_coeff_map_le W m) (by rw [hWm]; exact one_ne_zero)
  have hlam_le : ‖lam‖ ≤ 1 := by
    have := hint m; rw [hcoef, norm_mul, hWm1, mul_one] at this; exact this
  have hlam_ge : 1 ≤ ‖lam‖ := by
    have := hj0; rw [hcoef, norm_mul] at this
    have h2 := norm_coeff_map_le W j0
    nlinarith [norm_nonneg lam, norm_nonneg ((W.map ι).coeff j0)]
  have hlam : ‖lam‖ = 1 := le_antisymm hlam_le hlam_ge
  have hmj : m = j0 := by
    rcases lt_trichotomy m j0 with h | h | h
    · exfalso
      have := hj0; rw [hcoef, norm_mul, hlam, one_mul] at this
      exact absurd this (ne_of_lt (hWabove j0 h))
    · exact h
    · exfalso
      have := habove m h; rw [hcoef, norm_mul, hlam, one_mul, hWm1] at this
      exact lt_irrefl _ this
  refine ⟨hmj, rd lam, ?_, fun j => ?_⟩
  · intro h0
    rw [rd_eq_zero_iff hlam_le, hlam] at h0
    exact lt_irrefl _ h0
  · rw [hcoef, rd_mul hlam_le (norm_coeff_map_le W j), rd_coeff_map, hWr]

/-- **The reduction of `c·U^N` has degree `≤ N·#(integral roots)`**: if `c·U^N` is integral, its
coefficients above `N·m` lie in `𝓂` (`m` = the number of integral roots of the monic `U`). This
bounds the norm `A² − B²f = c·u^N` mod `p` in Lemma S: the roots in the disc at `∞` drop out. -/
theorem norm_coeff_lt_of_pow [IsAlgClosed 𝕂] {U : 𝕂[X]} (hU : U.Monic) {c : 𝕂} (N : ℕ)
    (hint : ∀ j, ‖(C c * U ^ N).coeff j‖ ≤ 1) :
    ∀ j, N * (finRoots U).card < j → ‖(C c * U ^ N).coeff j‖ < 1 := by
  obtain ⟨c₀, W, hUW, hWr⟩ := factor_integral hU
  set m := (finRoots U).card
  set lam := c * c₀ ^ N
  have hcoef : ∀ j, (C c * U ^ N).coeff j = lam * ((W ^ N).map ι).coeff j := fun j => by
    rw [hUW, mul_pow, ← C_pow, Polynomial.map_pow, ← mul_assoc, ← C_mul, coeff_C_mul]
  have hWN : (W ^ N).map resK = (finRed U) ^ N := by rw [Polynomial.map_pow, hWr]
  have hmon : ((finRed U) ^ N).Monic := (finRed_monic U).pow N
  have hdeg : ((finRed U) ^ N).natDegree = N * m := by
    rw [natDegree_pow, finRed_natDegree]
  have hlead : rd (((W ^ N).map ι).coeff (N * m)) = 1 := by
    rw [rd_coeff_map, hWN, ← hdeg, hmon.coeff_natDegree]
  have hlead1 : ‖((W ^ N).map ι).coeff (N * m)‖ = 1 :=
    norm_eq_one_of_rd_ne_zero (norm_coeff_map_le _ _) (by rw [hlead]; exact one_ne_zero)
  have hlam : ‖lam‖ ≤ 1 := by
    have := hint (N * m); rw [hcoef, norm_mul, hlead1, mul_one] at this; exact this
  intro j hj
  rw [hcoef, norm_mul]
  have hsmall : ‖((W ^ N).map ι).coeff j‖ < 1 := by
    rw [← rd_eq_zero_iff (norm_coeff_map_le _ _), rd_coeff_map, hWN]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hj)
  calc ‖lam‖ * ‖((W ^ N).map ι).coeff j‖ ≤ 1 * ‖((W ^ N).map ι).coeff j‖ :=
        mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hsmall

end Risch.JacK
