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

/-- A polynomial whose substitution is `W·u` (`W` distinguished, `u` a unit) is nonzero mod `p`. -/
lemma map_ne_zero_of_aeval {P W : ℤ_[p][X]}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {u S : PowerSeries ℤ_[p]}
    (hu : IsUnit u) (h : (W : PowerSeries ℤ_[p]) * u = aeval S P) :
    (P : PowerSeries ℤ_[p]).map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
  set mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])
  intro h0
  have hP : ∀ i, P.coeff i ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro i
    have := congrArg (PowerSeries.coeff i) h0
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  -- every coefficient of `P(S)` is in `𝓂`
  have hcoef : ∀ k, PowerSeries.coeff k (aeval S P) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro k
    rw [aeval_eq_sum_range, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (hP i)
  -- but `W·u ≡ Xᵈ·ū` has a unit coefficient at `d`
  have hWu : mk (PowerSeries.coeff W.natDegree ((W : PowerSeries ℤ_[p]) * u)) =
      mk (PowerSeries.constantCoeff u) := by
    have e1 : ((W : PowerSeries ℤ_[p]) * u).map mk = PowerSeries.X ^ W.natDegree * u.map mk := by
      rw [map_mul, ← Polynomial.polynomial_map_coe, hW.map_eq_X_pow, Polynomial.coe_pow,
        Polynomial.coe_X]
    have := congrArg (PowerSeries.coeff W.natDegree) e1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  have hmem := hcoef W.natDegree
  rw [← h] at hmem
  have hu0 : PowerSeries.constantCoeff u ∉ IsLocalRing.maximalIdeal ℤ_[p] := fun hm =>
    (IsLocalRing.mem_maximalIdeal _).1 hm ((PowerSeries.isUnit_iff_constantCoeff.1 hu))
  apply hu0
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem ⊢
  rw [← hWu]; exact hmem

/-- **The zeros of `A + y·B` in a Weierstrass disc** (`s = y`, `x = r + S(s²)`): the Weierstrass
polynomial of `G(s) = A(x(s)) + s·B(x(s))` has as roots the `y`-coordinates `V(α)` of the disc roots
`α` of `U`, each `N` times. -/
theorem wdisc_roots {f A B : ℤ_[p][X]} {r : ℤ_[p]} (hr : f.eval r = 0)
    (hu : IsUnit (f.derivative.eval r)) {U0 : PowerSeries ℤ_[p]}
    (hU0 : aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X)
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    {Z : ℤ_[p][X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {h : PowerSeries ℤ_[p]} (hh : IsUnit h)
    (hG : aeval (PowerSeries.C r + PowerSeries.expand 2 two_ne_zero (PowerSeries.X * U0)) A +
        PowerSeries.X *
          aeval (PowerSeries.C r + PowerSeries.expand 2 two_ne_zero (PowerSeries.X * U0)) B =
      (Z : PowerSeries ℤ_[p]) * h) :
    (Z.map ψ).roots = N • ((U.roots.filter fun α => ‖α - ψ r‖ < 1).map V.eval) := by
  classical
  set S₂ := PowerSeries.expand 2 two_ne_zero (PowerSeries.X * U0) with hS₂
  set xs := PowerSeries.C r + S₂ with hxs
  set Q := A ^ 2 - B ^ 2 * f with hQ
  set D := U.roots.filter fun α => ‖α - ψ r‖ < 1 with hD
  set T := D.map V.eval with hT
  -- `f(x(s)) = s²`
  have hxf : aeval xs f = PowerSeries.X ^ 2 := by
    have h2 := congrArg (PowerSeries.expand 2 two_ne_zero) hU0
    rwa [← Polynomial.aeval_algHom_apply, map_add, PowerSeries.expand_C,
      PowerSeries.expand_X] at h2
  have hS0 : PowerSeries.constantCoeff S₂ = 0 := by
    rw [hS₂, PowerSeries.constantCoeff_expand, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  -- the conjugate zero factor
  set d := Z.natDegree
  set Zm := C ((-1 : ℤ_[p]) ^ d) * Z.comp (-X) with hZm
  obtain ⟨hZmD, hZmR⟩ := neg_dist hZ
  have hsgn : ((-1 : ℤ_[p]) ^ d) * ((-1) ^ d) = 1 := by rw [← mul_pow]; simp
  have hGbar : aeval xs A - PowerSeries.X * aeval xs B =
      (Zm : PowerSeries ℤ_[p]) * (PowerSeries.C ((-1) ^ d) * PowerSeries.rescale (-1 : ℤ_[p]) h) := by
    have hC : PowerSeries.rescale (-1 : ℤ_[p]) (PowerSeries.C r) = PowerSeries.C r := by
      ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_rescale]
    have hxsr : PowerSeries.rescale (-1 : ℤ_[p]) xs = xs := by
      rw [hxs, map_add, hC, hS₂, rescale_expand_two']
    have e := congrArg (PowerSeries.rescale (-1 : ℤ_[p])) hG
    rw [map_add, map_mul, rescale_aeval', rescale_aeval', hxsr,
      PowerSeries.rescale_neg_one_X, map_mul, rescale_neg_coe] at e
    have e2 : aeval xs A - PowerSeries.X * aeval xs B =
        ((Z.comp (-X) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * PowerSeries.rescale (-1 : ℤ_[p]) h := by
      rw [← e]; ring
    rw [e2, hZm, Polynomial.coe_mul, Polynomial.coe_C]
    have : PowerSeries.C ((-1 : ℤ_[p]) ^ d) * PowerSeries.C ((-1) ^ d) = (1 : PowerSeries ℤ_[p]) := by
      rw [← map_mul, hsgn, map_one]
    linear_combination (((Z.comp (-X) : ℤ_[p][X]) : PowerSeries ℤ_[p]) *
      PowerSeries.rescale (-1 : ℤ_[p]) h) * this.symm
  set hm := PowerSeries.C ((-1 : ℤ_[p]) ^ d) * PowerSeries.rescale (-1 : ℤ_[p]) h
  have hhm : IsUnit hm := by
    refine IsUnit.mul ?_ ?_
    · exact (IsUnit.of_mul_eq_one _ hsgn).map PowerSeries.C
    · rw [PowerSeries.isUnit_iff_constantCoeff] at hh ⊢
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  -- the norm, in the disc
  set Qr := Q.comp (X + C r) with hQr
  have hnorm : ((Z * Zm : ℤ_[p][X]) : PowerSeries ℤ_[p]) * (h * hm) = aeval S₂ Qr := by
    have hGG : (aeval xs A + PowerSeries.X * aeval xs B) * (aeval xs A - PowerSeries.X * aeval xs B) =
        aeval xs Q := by
      rw [hQ, map_sub, map_mul, map_pow, map_pow, hxf]; ring
    have hcomp : aeval xs Q = aeval S₂ Qr := by
      rw [hQr, aeval_comp, map_add, aeval_X, aeval_C, hxs, PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, add_comm]
    rw [← hcomp, ← hGG, hG, hGbar, Polynomial.coe_mul]; ring
  have hZZm : (Z * Zm).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := hZ.mul hZmD
  have hQr0 := map_ne_zero_of_aeval hZZm (hh.mul hhm) hnorm
  obtain ⟨Wt, ht, hWF⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := (Qr : PowerSeries ℤ_[p])) hQr0
  obtain ⟨htp, hhtp, hQrW⟩ := eq_mul_poly_of_dist hWF.isDistinguishedAt hWF.eq_mul
  have hWroots := roots_dist_part hWF.isDistinguishedAt hWF.isUnit hWF.eq_mul
  have hQrmap : Qr.map ψ = C κ * (U.comp (X + C (ψ r))) ^ N := by
    rw [hQr, map_comp, hF1, Polynomial.map_add, map_X, map_C, mul_comp, C_comp, pow_comp]
  rw [hQrmap, roots_C_mul _ hκ, roots_pow, roots_comp_add hU, Multiset.filter_nsmul,
    Multiset.filter_map] at hWroots
  -- `hWroots : roots Wt = N • (D − r)`
  have hDeq : (U.roots.filter ((fun β : 𝕂 => ‖β‖ < 1) ∘ fun α => α - ψ r)) = D := rfl
  rw [hDeq] at hWroots
  have hr1 : ‖ψ r‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have hfα : ∀ α ∈ D, ‖(f.map ψ).eval α‖ < 1 := by
    intro α hα
    have hd := (Multiset.mem_filter.1 hα).2
    have hα1 : ‖α‖ ≤ 1 := norm_le_one_of_disc hr1 hd
    rw [← rd_eq_zero_iff (norm_eval_le_one (intPoly_map_zp f) hα1), rd_eval (intPoly_map_zp f) hα1,
      (rd_eq_iff hα1 hr1).2 hd, ← rd_eval (intPoly_map_zp f) hr1, eval_map_algebraMap,
      aeval_algebraMap_apply, show aeval r f = f.eval r from rfl, hr, map_zero]
    exact (rd_eq_zero_iff (by simp)).2 (by simp)
  -- the norm polynomial `M`
  set F := f.comp (X + C r) with hFdef
  obtain ⟨M, hMmap⟩ := exists_norm_poly hWF.isDistinguishedAt.monic F
  have hFev : ∀ α : 𝕂, (F.map ψ).eval (α - ψ r) = (f.map ψ).eval α := by
    intro α; rw [hFdef, map_comp, eval_comp]; simp
  have hMmap' : M.map ψ = (((N • D).map fun α => (f.map ψ).eval α).map fun β => X - C β).prod := by
    rw [hMmap, hWroots, Multiset.map_nsmul, Multiset.map_nsmul, Multiset.map_nsmul,
      Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, hFev]
  have hMR : ∀ β ∈ (N • D).map fun α => (f.map ψ).eval α, ‖β‖ < 1 := by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hβ
    exact hfα α (Multiset.mem_of_mem_nsmul hα)
  obtain ⟨hMD, hMroots⟩ := dist_of_map_prod hMR hMmap'
  have hdegM : M.natDegree = Wt.natDegree := by
    have h1 : (M.map ψ).roots.card = M.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hMD.monic.natDegree_map]
    have h2 : (Wt.map ψ).roots.card = Wt.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hWF.isDistinguishedAt.monic.natDegree_map]
    rw [← h1, ← h2, hMroots, hWroots, Multiset.card_map, Multiset.card_nsmul, Multiset.card_nsmul,
      Multiset.card_map]
  -- `M(F(t)) = Wt·L`, `L(0)` a unit
  obtain ⟨L, hL⟩ := dvd_norm_poly_comp hWF.isDistinguishedAt.monic hMmap
  have hFt : F = taylor r f := rfl
  have hF0 : F.coeff 0 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [hFt, taylor_coeff_zero, hr]; exact Ideal.zero_mem _
  have hF1 : IsUnit (F.coeff 1) := by rw [hFt, taylor_coeff_one]; exact hu
  have hLu := isUnit_cofactor hWF.isDistinguishedAt hMD hdegM hF0 hF1 hL
  -- substitute `t = S(s²)`: `M(s²) = Wt(S)·L(S)`, `Qr(S) = Wt(S)·htp(S)`
  have hSF : aeval S₂ F = PowerSeries.X ^ 2 := by
    rw [hFdef, aeval_comp, map_add, aeval_X, aeval_C, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, add_comm, ← hxs, hxf]
  have hMs : ((M.comp (X ^ 2) : ℤ_[p][X]) : PowerSeries ℤ_[p]) = aeval S₂ Wt * aeval S₂ L := by
    rw [← aeval_X_sq_coe, ← hSF, ← aeval_comp, hL, map_mul]
  have hQS : aeval S₂ Qr = aeval S₂ Wt * aeval S₂ htp := by rw [hQrW, map_mul]
  have hunitS : ∀ P : ℤ_[p][X], IsUnit (P.coeff 0) → IsUnit (aeval S₂ P) := fun P hP => by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval_of_zero hS0]; exact hP
  have hhtp0 : IsUnit (htp.coeff 0) := by
    rw [← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff, hhtp]
    exact hWF.isUnit.map _
  obtain ⟨v, hv⟩ := hunitS htp hhtp0
  have hMZ : ((M.comp (X ^ 2) : ℤ_[p][X]) : PowerSeries ℤ_[p]) =
      ((Z * Zm : ℤ_[p][X]) : PowerSeries ℤ_[p]) * (h * hm * aeval S₂ L * ↑v⁻¹) := by
    have e : ((M.comp (X ^ 2) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * aeval S₂ htp =
        ((Z * Zm : ℤ_[p][X]) : PowerSeries ℤ_[p]) * (h * hm) * aeval S₂ L := by
      rw [hMs, hnorm, hQS]; ring
    rw [← hv] at e
    calc ((M.comp (X ^ 2) : ℤ_[p][X]) : PowerSeries ℤ_[p])
        = ((M.comp (X ^ 2) : ℤ_[p][X]) : PowerSeries ℤ_[p]) * ↑v * ↑v⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [e]; ring
  have hroots2 := roots_dist_part hZZm ((((hh.mul hhm).mul (hunitS L hLu)).mul v⁻¹.isUnit)) hMZ
  -- the roots of `M(s²)`: `±V(α)`
  have hDU : ∀ α ∈ D, α ∈ U.roots := fun α hα => (Multiset.mem_filter.1 hα).1
  have hMsmap : (M.comp (X ^ 2)).map ψ = ((N • (T + T.map Neg.neg)).map fun β => X - C β).prod := by
    rw [map_comp, Polynomial.map_pow, map_X, hMmap', multiset_prod_comp, hT]
    simp only [Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_add, Multiset.prod_add,
      Multiset.map_map]
    rw [← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
    rw [← hF4 α (hDU α hα), C_pow, C_neg]
    ring
  have hTsmall : ∀ x ∈ T + T.map Neg.neg, ‖x‖ < 1 := by
    have hV : ∀ α ∈ D, ‖V.eval α‖ < 1 := by
      intro α hα
      have h1 := hfα α hα
      rw [← hF4 α (hDU α hα), norm_pow] at h1
      by_contra hge; push Not at hge
      nlinarith [norm_nonneg (V.eval α)]
    intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 h; exact hV α hα
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hy
      rw [norm_neg]; exact hV α hα
  rw [hMsmap, roots_multiset_prod_X_sub_C, Multiset.filter_eq_self.2 (fun x hx =>
    hTsmall x (Multiset.mem_of_mem_nsmul hx)), Polynomial.map_mul,
    roots_mul (mul_ne_zero (hZ.monic.map ψ).ne_zero (hZmD.monic.map ψ).ne_zero), hZmR] at hroots2
  -- `T` meets `−T` only in `0`
  have hTT : ∀ x ∈ T, -x ∈ T → x = 0 := by
    intro x hx hnx
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨α', hα', he⟩ := Multiset.mem_map.1 hnx
    have hf : (f.map ψ).eval α = (f.map ψ).eval α' := by
      rw [← hF4 α (hDU α hα), ← hF4 α' (hDU α' hα'), he, neg_sq]
    have := wdisc_inj hu (Multiset.mem_filter.1 hα).2 (Multiset.mem_filter.1 hα').2 hf
    subst this
    have h2 : (2 : 𝕂) * V.eval α = 0 := by linear_combination he
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  -- every zero of `G` is on a point: `s₀ = V(α)`
  have hsub : ∀ s₀ ∈ (Z.map ψ).roots, s₀ ∈ T := by
    intro s₀ hs₀
    have hmem : s₀ ∈ T + T.map Neg.neg :=
      Multiset.mem_of_mem_nsmul (hroots2 ▸ Multiset.mem_add.2 (Or.inl hs₀))
    rcases Multiset.mem_add.1 hmem with h1 | h1
    · exact h1
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h1
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hy
    by_cases hV0 : V.eval α = 0
    · rw [hV0, neg_zero, ← hV0]; exact Multiset.mem_map_of_mem _ hα
    exfalso
    have hZne : Z.map ψ ≠ 0 := (hZ.monic.map ψ).ne_zero
    have hs : aeval (-V.eval α) Z = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hZne).1 hs₀
    have hdeg : 1 ≤ Z.natDegree := by
      by_contra h0; push Not at h0
      have : Z = 1 := eq_one_of_monic_natDegree_zero hZ.monic (by omega)
      rw [this, Polynomial.map_one, roots_one] at hs₀
      exact Multiset.notMem_zero _ hs₀
    obtain ⟨hT1, hTf⟩ := evAt_wexp hU0 hZ hdeg hs
    set T₀ := evAt Z hZ (-V.eval α) hs S₂
    have hαD := (Multiset.mem_filter.1 hα).2
    have hα' : ψ r + T₀ = α := by
      refine wdisc_inj hu (by rwa [add_sub_cancel_left]) hαD ?_
      rw [hTf, neg_sq, hF4 α (hDU α hα)]
    -- `evAt G = A(α) − V(α)B(α) = 0`
    have hev := evAt_eq_zero_of_dvd hZ hs ⟨h, hG⟩
    have hCr : evAt Z hZ (-V.eval α) hs (PowerSeries.C r) = ψ r := by
      rw [show (PowerSeries.C r : PowerSeries ℤ_[p]) = ((C r : ℤ_[p][X]) : PowerSeries ℤ_[p]) by simp,
        evAt_coe, aeval_C]
    have hX : evAt Z hZ (-V.eval α) hs PowerSeries.X = -V.eval α := by
      rw [show (PowerSeries.X : PowerSeries ℤ_[p]) = ((X : ℤ_[p][X]) : PowerSeries ℤ_[p]) by simp,
        evAt_coe, aeval_X]
    have hxsev : evAt Z hZ (-V.eval α) hs xs = α := by rw [hxs, map_add, hCr, hα']
    rw [map_add, map_mul, evAt_aeval, evAt_aeval, hxsev, hX] at hev
    have hB : (B.map ψ).eval α = 0 := by
      have h2 : (2 : 𝕂) * ((B.map ψ).eval α * V.eval α) = 0 := by
        linear_combination hF2 α (hDU α hα) - hev
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_right hV0
    have hA : (A.map ψ).eval α = 0 := by
      have := hF2 α (hDU α hα); rwa [hB, zero_mul, add_zero] at this
    exact hF3 α (hDU α hα) hV0 ⟨hA, hB⟩
  exact eq_nsmul_of_add_neg hroots2 hsub hTT

end Risch.JacK
