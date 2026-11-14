import Risch.JacK.WDisc
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# ADR 0027 K3 (M-1): the zero polynomial of `A + B·y` in a Weierstrass disc

At a Weierstrass centre `r` (`f(r) = 0`, `f′(r)` a unit) the parameter is `s = y` and
`x(s) = r + S(s²)` (`exists_wexp`). The zeros of `G(s) = A(x(s)) + s·B(x(s))` are found through the
norm `G(s)·G(−s) = Q(x(s))` (`Q = A² − B²f = κ·U^N`): with `Wt` the Weierstrass polynomial of
`Q(r + t)` (roots `α − r`, `α` the disc roots of `U`) and `M(w) = ∏_β (w − f(r + β))` over `Wt`'s roots
(a resultant, so over `ℤ_p`; `exists_norm_poly`), `Wt ∣ M(f(r + t))`, hence `Q(x(s)) = M(s²)·unit`.
The roots of `M(s²)` are `±V(α)`; `evAt` places `G`'s zeros on `V(α)`, so `G = W^N·h` with `W`'s roots
the points' `y`-coordinates (`wdisc_roots`).
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **`M(w) = ∏_{β} (w − F(β))` over the roots of a monic `Wt` is defined over `ℤ_p`.** -/
theorem exists_norm_poly {Wt : ℤ_[p][X]} (hWt : Wt.Monic) (F : ℤ_[p][X]) :
    ∃ M : ℤ_[p][X], M.map ψ = ((Wt.map ψ).roots.map fun β => X - C ((F.map ψ).eval β)).prod := by
  set f : (ℤ_[p][X])[X] := Wt.map C
  set g : (ℤ_[p][X])[X] := C X - F.map C
  refine ⟨resultant f g Wt.natDegree F.natDegree, ?_⟩
  have hφ : (resultant f g Wt.natDegree F.natDegree).map ψ =
      mapRingHom ψ (resultant f g Wt.natDegree F.natDegree) := rfl
  rw [hφ, ← resultant_map_map]
  have hf : f.map (mapRingHom ψ) = (Wt.map ψ).map C := by
    simp only [f, Polynomial.map_map]
    congr 1
    ext a; simp
  have hg : g.map (mapRingHom ψ) = C X - (F.map ψ).map C := by
    simp only [g, Polynomial.map_sub, map_C, Polynomial.map_map, coe_mapRingHom, map_X]
    congr 2
    ext a; simp
  have hdeg : ((Wt.map ψ).map (C : 𝕂 →+* 𝕂[X])).natDegree = Wt.natDegree := by
    rw [(hWt.map ψ).natDegree_map, hWt.natDegree_map]
  have hsplit : ((Wt.map ψ).map (C : 𝕂 →+* 𝕂[X])).Splits := (IsAlgClosed.splits _).map _
  have hgdeg : (C X - (F.map ψ).map (C : 𝕂 →+* 𝕂[X])).natDegree ≤ F.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_map_le.trans natDegree_map_le
  rw [hf, hg, ← hdeg, resultant_eq_prod_eval _ _ _ hgdeg hsplit, ((hWt.map ψ).map C).leadingCoeff,
    one_pow, one_mul, (IsAlgClosed.splits (Wt.map ψ)).roots_map C, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply, eval_sub, eval_C, eval_map, eval₂_at_apply]

/-- A polynomial over `ℤ_p` that is `∏ (X − β)` over points of the open disc is distinguished. -/
theorem dist_of_map_prod {P : ℤ_[p][X]} {R : Multiset 𝕂} (hR : ∀ β ∈ R, ‖β‖ < 1)
    (hP : P.map ψ = (R.map fun β => X - C β).prod) :
    P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ (P.map ψ).roots = R := by
  have hmonK : (P.map ψ).Monic := by
    rw [hP]; exact monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C β
  have hmon : P.Monic := by
    rw [Monic, leadingCoeff_map_of_injective psi_injective] at hmonK
    exact psi_injective (by rw [hmonK, map_one])
  have hdeg : P.natDegree = R.card := by
    rw [← natDegree_map_eq_of_injective psi_injective, hP,
      natDegree_multiset_prod_of_monic _ fun q hq => by
        obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hq; exact monic_X_sub_C β]
    simp
  refine ⟨⟨⟨fun {n} hn => ?_⟩, hmon⟩, by rw [hP, roots_multiset_prod_X_sub_C]⟩
  have := (prod_X_sub_disc hR n).2 (by omega)
  rw [← hP, coeff_map, norm_algebraMap_zp] at this
  exact (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 this)

/-- **`Wt ∣ M(F(t))`** for `M = ∏_β (w − F(β))` over `Wt`'s roots. -/
theorem dvd_norm_poly_comp {Wt F M : ℤ_[p][X]} (hWt : Wt.Monic)
    (hM : M.map ψ = ((Wt.map ψ).roots.map fun β => X - C ((F.map ψ).eval β)).prod) :
    Wt ∣ M.comp F := by
  rw [← map_dvd_map ψ psi_injective hWt, map_comp, hM, multiset_prod_comp, Multiset.map_map]
  conv_lhs => rw [(prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hWt.map ψ)
    IsAlgClosed.card_roots_eq_natDegree).symm]
  refine Multiset.prod_dvd_prod_of_dvd _ _ fun β _ => ?_
  simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
  exact X_sub_C_dvd_sub_C_eval

/-- **The cofactor of `Wt` in `M(F(t))` is a unit at `0`** (`M`, `Wt` distinguished of the same degree,
`F(0) ∈ (p)`, `F′(0)` a unit), by reduction mod `p`: `M̄(F̄) = F̄^d = t^d·F̄₁^d`, `W̄t = t^d`. -/
theorem isUnit_cofactor {Wt M F L : ℤ_[p][X]}
    (hWt : Wt.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hM : M.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (hdeg : M.natDegree = Wt.natDegree)
    (hF0 : F.coeff 0 ∈ IsLocalRing.maximalIdeal ℤ_[p]) (hF1 : IsUnit (F.coeff 1))
    (hL : M.comp F = Wt * L) : IsUnit (L.coeff 0) := by
  set mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])
  have e1 := hWt.map_eq_X_pow
  have e2 := hM.map_eq_X_pow
  set Fb := F.map mk
  have hFb0 : Fb.coeff 0 = 0 := by
    rw [coeff_map]; exact Ideal.Quotient.eq_zero_iff_mem.2 hF0
  have hFb : Fb = X * Fb.divX := by
    have := divX_mul_X_add Fb
    rw [hFb0, C_0, add_zero] at this
    rw [mul_comm]; exact this.symm
  have h1 := congrArg (Polynomial.map mk) hL
  rw [map_comp, e2, Polynomial.map_mul, e1, hdeg, X_pow_comp] at h1
  rw [show F.map mk = X * Fb.divX from hFb, mul_pow] at h1
  have h2 : L.map mk = Fb.divX ^ Wt.natDegree :=
    (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h1).symm
  have h3 : mk (L.coeff 0) = (mk (F.coeff 1)) ^ Wt.natDegree := by
    have := congrArg (fun q => q.coeff 0) h2
    rw [coeff_map] at this
    rw [this, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, coeff_divX, zero_add,
      coeff_map]
  have hne : mk (L.coeff 0) ≠ 0 := by
    rw [h3]
    refine pow_ne_zero _ fun h0 => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact (IsLocalRing.mem_maximalIdeal _).1 h0 hF1
  by_contra hnu
  exact hne (Ideal.Quotient.eq_zero_iff_mem.2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))

/-- **Splitting `±` roots.** If `R + (−R) = N•(T + (−T))`, `R ⊆ T`, and `T` meets `−T` only in
`0`, then `R = N•T`. -/
lemma eq_nsmul_of_add_neg {R T : Multiset 𝕂} {N : ℕ}
    (hRT : R + R.map Neg.neg = N • (T + T.map Neg.neg)) (hsub : ∀ x ∈ R, x ∈ T)
    (hT : ∀ x ∈ T, -x ∈ T → x = 0) : R = N • T := by
  classical
  ext v
  have hc : ∀ (S : Multiset 𝕂) (w : 𝕂), (S.map Neg.neg).count w = S.count (-w) := by
    intro S w
    rw [show w = -(-w) by ring, Multiset.count_map_eq_count' _ _ neg_injective, neg_neg]
  have h := congrArg (Multiset.count v) hRT
  rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_add, hc, hc] at h
  rw [Multiset.count_nsmul]
  by_cases hv : v = 0
  · subst hv
    rw [neg_zero] at h
    have h2 : 2 * R.count 0 = 2 * (N * T.count 0) := by rw [two_mul, h]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos h2
  by_cases hvT : v ∈ T
  · have h1 : -v ∉ T := fun h' => hv (hT v hvT h')
    have h2 : -v ∉ R := fun h' => h1 (hsub _ h')
    rw [Multiset.count_eq_zero.2 h1, Multiset.count_eq_zero.2 h2, add_zero, add_zero] at h
    exact h
  · have h2 : v ∉ R := fun h' => hvT (hsub _ h')
    rw [Multiset.count_eq_zero.2 hvT, Multiset.count_eq_zero.2 h2, mul_zero]

/-- `rescale (−1)` on a polynomial: `Z(−s)`. -/
lemma rescale_neg_coe {R : Type*} [CommRing R] (P : R[X]) :
    PowerSeries.rescale (-1 : R) (P : PowerSeries R) = ((P.comp (-X) : R[X]) : PowerSeries R) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [Polynomial.coe_add, map_add, hP, hQ, add_comp, Polynomial.coe_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
      map_mul, map_pow, PowerSeries.rescale_neg_one_X, Polynomial.coe_neg, Polynomial.coe_X]
    congr 1
    ext m; simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]

lemma neg_prod_comp (s : Multiset 𝕂) :
    C ((-1) ^ s.card) * ((s.map fun β => X - C β).prod).comp (-X) =
      ((s.map Neg.neg).map fun β => X - C β).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, mul_comp, Multiset.map_cons,
      Multiset.map_cons, Multiset.prod_cons, ← ih, pow_succ, C_mul]
    simp only [sub_comp, X_comp, C_comp, C_neg, C_1]
    ring

/-- `(−1)^d·Z(−s)` for a distinguished `Z`: distinguished, with the negated roots. -/
lemma neg_dist {Z : ℤ_[p][X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    (C ((-1) ^ Z.natDegree) * Z.comp (-X)).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      ((C ((-1) ^ Z.natDegree) * Z.comp (-X)).map ψ).roots = (Z.map ψ).roots.map Neg.neg := by
  have hsplit := (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hZ.monic.map ψ)
    IsAlgClosed.card_roots_eq_natDegree).symm
  have hcard : (Z.map ψ).roots.card = Z.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hZ.monic.natDegree_map]
  have hmap : (C ((-1) ^ Z.natDegree) * Z.comp (-X)).map ψ =
      (((Z.map ψ).roots.map Neg.neg).map fun β => X - C β).prod := by
    rw [Polynomial.map_mul, map_C, map_pow, map_neg, map_one, map_comp, Polynomial.map_neg, map_X,
      ← hcard]
    have h := neg_prod_comp (Z.map ψ).roots
    rw [← hsplit] at h
    exact h
  have hR : ∀ β ∈ (Z.map ψ).roots.map Neg.neg, ‖β‖ < 1 := by
    intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hβ
    rw [norm_neg]
    exact norm_lt_one_of_root_dist hZ ((mem_roots (hZ.monic.map ψ).ne_zero).1 hγ)
  exact dist_of_map_prod hR hmap

section RingVersions

variable {R : Type*} [CommRing R]

lemma rescale_aeval' (S : PowerSeries R) (A : R[X]) :
    PowerSeries.rescale (-1 : R) (aeval S A) = aeval (PowerSeries.rescale (-1 : R) S) A := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  refine RingHom.ext fun c => ?_
  ext n
  rcases n with _ | n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_rescale]

lemma rescale_expand_two' (φ : PowerSeries R) :
    PowerSeries.rescale (-1 : R) (PowerSeries.expand 2 two_ne_zero φ) =
      PowerSeries.expand 2 two_ne_zero φ := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [(even_iff_two_dvd.2 h).neg_one_pow, one_mul]
  · rw [mul_zero]

lemma aeval_X_sq_coe (M : R[X]) :
    aeval ((PowerSeries.X : PowerSeries R) ^ 2) M = ((M.comp (X ^ 2) : R[X]) : PowerSeries R) := by
  rw [← Polynomial.eval₂_C_X_eq_coe, eval₂_comp, eval₂_X_pow, aeval_def]
  rfl

lemma constantCoeff_aeval_of_zero {S : PowerSeries R} (hS : PowerSeries.constantCoeff S = 0)
    (P : R[X]) : PowerSeries.constantCoeff (aeval S P) = P.coeff 0 := by
  rw [aeval_def, hom_eval₂, hS, coeff_zero_eq_eval_zero]
  have : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext c; simp
  rw [this, eval₂_id]

end RingVersions

end Risch.JacK
