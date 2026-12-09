import Risch.AlgC.M4.PointCount

/-!
# ADR 0062 PK′, B2: check (i) puts every point of `E` in A's residue disc (Lemma 8)

At a point `P` over `v`, `c(P)` is a root of `charpolyAt(v, c)` (`c ∈ {x, y}`): `m(c) ∈ v` for `m` the minimal polynomial
of `c̄` in `κ(v)`, and `OverPlC` evaluates it at `P`. So `c(P)` is a root of `normCoord(E, c)` when `E(v) > 0`. That
polynomial is monic and `p`-integral, `≡ (T − c_A)^d (mod p)` (check (i)): so `c(P)` is integral and
`‖c(P) − c_A‖^d = ‖(U − (T − c_A)^d)(c(P))‖ < 1`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

/-- A polynomial vanishing at `c̄ ∈ κ(v)` vanishes at `c(P)`. -/
theorem root_of_overPlC (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η) (Q : K[X][X])
    (c : OC C) (hc : algebraMap (OC C) (FF C) c = toFFK C (AdjoinRoot.mk C.toPoly Q)) (m : K[X])
    (hm : aeval (Ideal.Quotient.mk v.asIdeal c) m = 0) :
    m.eval₂ (embC σ) (evalAt (Q.map (mapRingHom (embC σ))) ξ η) = 0 := by
  have h0 : eval₂ (eval₂RingHom (embC σ) ξ) η C.toPoly = 0 := by rw [← evalAt_map_eq]; exact hP.1
  set ev := evB σ C ξ η h0
  set φ : K →+* AdjoinRoot C.toPoly :=
    (AdjoinRoot.mk C.toPoly).comp ((Polynomial.C : K[X] →+* K[X][X]).comp (Polynomial.C : K →+* K[X]))
  set Qm : AdjoinRoot C.toPoly := m.eval₂ φ (AdjoinRoot.mk C.toPoly Q)
  have hφK : ∀ a : K, toFFK C (φ a) = algebraMap K (FF C) a := fun a => by
    simp only [φ, RingHom.coe_comp, Function.comp_apply]
    rw [toFFK, AdjoinRoot.lift_mk, eval₂_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hev : ∀ a : K, ev (φ a) = embC σ a := fun a => by
    simp only [φ, RingHom.coe_comp, Function.comp_apply]
    rw [evB_mk, eval₂_C, coe_eval₂RingHom, eval₂_C]
  -- `m(c) ∈ v`
  have hmem : aeval c m ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact hm
  have hval : v.valuation (FF C) (toFFK C Qm) < 1 := by
    have : algebraMap (OC C) (FF C) (aeval c m) = toFFK C Qm := by
      rw [← aeval_algebraMap_apply, hc, aeval_def, hom_eval₂]
      congr 1
      exact RingHom.ext fun a => (hφK a).symm
    rw [← this]; exact (v.valuation_lt_one_iff_mem _).2 hmem
  obtain ⟨R, hR⟩ := AdjoinRoot.mk_surjective Qm
  rw [← hR] at hval
  have hz := hP.2 _ _ (inRK_mod C R) hval
  have hevR : ev (AdjoinRoot.mk C.toPoly R) = 0 := by
    rw [mk_eq_modK]
    change evB σ C ξ η h0 (AdjoinRoot.mk C.toPoly (R %ₘ C.toPoly)) = 0
    rw [evB_mk, ← sum_fin_eq_eval₂K C _ _ _ (natDegree_mod_lt C R)]
    exact hz
  rw [hR] at hevR
  have : ev Qm = m.eval₂ (embC σ) (evalAt (Q.map (mapRingHom (embC σ))) ξ η) := by
    rw [hom_eval₂, evB_mk, ← evalAt_map_eq]
    congr 1
    exact RingHom.ext hev
  rw [← this]; exact hevR

/-- `c(P)` is a root of `charpolyAt(v, c)`. -/
theorem charpolyAt_root (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η) (Q : K[X][X])
    (c : OC C) (hc : algebraMap (OC C) (FF C) c = toFFK C (AdjoinRoot.mk C.toPoly Q)) :
    (charpolyAt C v c).eval₂ (embC σ) (evalAt (Q.map (mapRingHom (embC σ))) ξ η) = 0 := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  have hroot := root_of_overPlC C σ v ξ η hP Q c hc _ (minpoly.aeval K (Ideal.Quotient.mk v.asIdeal c))
  have hk : Module.finrank K (OC C ⧸ v.asIdeal) / (minpoly K (Ideal.Quotient.mk v.asIdeal c)).natDegree ≠ 0 := by
    intro h0
    have := natDegree_charpolyAt C v c
    rw [charpolyAt, h0, pow_zero, natDegree_one] at this
    exact (Module.finrank_pos (R := K) (M := OC C ⧸ v.asIdeal)).ne' this.symm
  rw [charpolyAt, eval₂_pow, hroot, zero_pow hk]

/-- `c(P)` is a root of `normCoord(E, c)` when `E(v) > 0`. -/
theorem normCoord_root (E : Divisor C) (hE0 : 0 ≤ E) (v : HeightOneSpectrum (OC C)) (hv : E (.inl v) ≠ 0)
    (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η) (Q : K[X][X]) (c : OC C)
    (hc : algebraMap (OC C) (FF C) c = toFFK C (AdjoinRoot.mk C.toPoly Q)) :
    (normCoord C E c).eval₂ (embC σ) (evalAt (Q.map (mapRingHom (embC σ))) ξ η) = 0 := by
  rw [normCoord, eval₂_finsetProd]
  refine Finset.prod_eq_zero (i := v) (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 hv)) ?_
  have hpos : 0 < (E (.inl v)).toNat := by
    have : (0 : ℤ) ≤ E (.inl v) := hE0 (.inl v)
    omega
  rw [eval₂_pow, charpolyAt_root C σ v ξ η hP Q c hc, zero_pow hpos.ne']

omit [DecidableEq K] [CharZero K] in
theorem norm_le_one_of_root_Cp (G : ℂ_[p][X]) (hG : G.Monic) (hint : ∀ k, ‖G.coeff k‖ ≤ 1) (β : ℂ_[p])
    (hβ : G.eval β = 0) : ‖β‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set n := G.natDegree
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [eq_one_of_monic_natDegree_zero hG h0, eval_one] at hβ; exact one_ne_zero hβ
  have hsum := eval_eq_sum_range (p := G) β
  rw [Finset.sum_range_succ, hG.coeff_natDegree, one_mul, hβ] at hsum
  have hlow : ‖∑ k ∈ Finset.range n, G.coeff k * β ^ k‖ ≤ ‖β‖ ^ (n - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_pow]
    calc ‖G.coeff k‖ * ‖β‖ ^ k ≤ 1 * ‖β‖ ^ k := mul_le_mul_of_nonneg_right (hint k) (by positivity)
      _ = ‖β‖ ^ k := one_mul _
      _ ≤ ‖β‖ ^ (n - 1) := pow_le_pow_right₀ hgt.le (by omega)
  have heq : β ^ n = -∑ k ∈ Finset.range n, G.coeff k * β ^ k := by linear_combination -hsum
  have : ‖β‖ ^ n ≤ ‖β‖ ^ (n - 1) := by rw [← norm_pow, heq, norm_neg]; exact hlow
  have h2 : ‖β‖ ^ (n - 1) < ‖β‖ ^ n := pow_lt_pow_right₀ hgt (by omega)
  linarith

omit [DecidableEq K] [CharZero K] in
theorem norm_embC (c : K) : ‖embC σ c‖ = ‖σ c‖ := by
  rw [embC, RingHom.comp_apply, norm_algebraMap']

omit [DecidableEq K] [CharZero K] in
theorem coeff_resPoly (R : Risch.GC.K.DegOnePrime K) (hres0 : R.res 0 = 0) (u : K[X]) (i : ℕ) :
    (resPoly R u).coeff i = R.res (u.coeff i) := by
  classical
  rw [resPoly, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, hres0]

omit [DecidableEq K] [CharZero K] in
/-- **Check (i) at one root.** A monic `p`-integral `U ≡ (T − a)^d (mod p)` has its roots in `a`'s residue disc. -/
theorem checkI_root (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (U : K[X]) (hU : U.Monic) (a : K) (ha : R.isInt a = true) (d : ℕ) (hchk : CheckI R U a d)
    (ζ : ℂ_[R.p]) (hζ : U.eval₂ (embC σ) ζ = 0) : ‖ζ - embC σ a‖ < 1 := by
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  have hint : ∀ i, ‖σ (U.coeff i)‖ ≤ 1 := fun i => (hR.isInt_iff _).1 (hchk.1 i)
  have haI : ‖σ a‖ ≤ 1 := (hR.isInt_iff _).1 ha
  -- `ζ` is integral
  have hζ1 : ‖ζ‖ ≤ 1 := by
    refine norm_le_one_of_root_Cp (U.map (embC σ)) (hU.map _) (fun k => ?_) ζ (by rw [eval_map]; exact hζ)
    rw [coeff_map, norm_embC]; exact hint k
  -- `U − (T − a)^d` has coefficients in `p`
  set aZ : ℤ_[R.p] := ⟨σ a, haI⟩
  set W : K[X] := (X - Polynomial.C a) ^ d
  set Z : ℤ_[R.p][X] := (X - Polynomial.C aZ) ^ d
  have hWZ : W.map σ = Z.map (PadicInt.Coe.ringHom) := by
    simp only [W, Z, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]; rfl
  have hresA : R.res a = PadicInt.toZMod aZ := (hR.res_eq a haI).symm
  have hdiff : ∀ i, ‖σ ((U - W).coeff i)‖ < 1 := by
    intro i
    have e1 := congrArg (fun q => q.coeff i) hchk.2
    rw [coeff_resPoly R hres0, hresA, ← hR.res_eq _ (hint i)] at e1
    have e2 : ((X - Polynomial.C (PadicInt.toZMod aZ)) ^ d).coeff i = PadicInt.toZMod (Z.coeff i) := by
      rw [show (X - Polynomial.C (PadicInt.toZMod aZ)) ^ d = Z.map PadicInt.toZMod by
        simp [Z, Polynomial.map_pow, Polynomial.map_sub], coeff_map]
    rw [e2] at e1
    set u : ℤ_[R.p] := ⟨σ (U.coeff i), hint i⟩
    have e3 : PadicInt.toZMod (u - Z.coeff i) = 0 :=
      (RingHom.map_sub PadicInt.toZMod _ _).trans (sub_eq_zero.2 e1)
    have hmax : u - Z.coeff i ∈ IsLocalRing.maximalIdeal ℤ_[R.p] := by
      rw [← PadicInt.ker_toZMod]; exact e3
    have hlt : ‖u - Z.coeff i‖ < 1 := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hmax)
    have hW : σ (W.coeff i) = (Z.coeff i : ℚ_[R.p]) := by
      have := congrArg (fun q => q.coeff i) hWZ
      simpa [coeff_map] using this
    rw [coeff_sub, map_sub, hW]
    exact hlt
  -- `‖(U − W)(ζ)‖ < 1`
  have hp1 : ∀ x : ℚ_[R.p], ‖x‖ < 1 → ‖x‖ ≤ (R.p : ℝ)⁻¹ := fun x hx => by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)
    simpa using this
  have hpinv : (R.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : R.p.Prime).one_lt)
  have hsmall : ‖((U - W).map (embC σ)).eval ζ‖ < 1 := by
    rw [eval_eq_sum_range]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun k _ => ?_) hpinv
    rw [norm_mul, norm_pow, coeff_map, norm_embC]
    calc ‖σ ((U - W).coeff k)‖ * ‖ζ‖ ^ k ≤ (R.p : ℝ)⁻¹ * 1 :=
          mul_le_mul (hp1 _ (hdiff k)) (pow_le_one₀ (norm_nonneg _) hζ1) (by positivity) (by positivity)
      _ = (R.p : ℝ)⁻¹ := mul_one _
  have hsplit : ((U - W).map (embC σ)).eval ζ = -(ζ - embC σ a) ^ d := by
    rw [Polynomial.map_sub, eval_sub, eval_map, hζ]
    simp [W, Polynomial.map_pow]
  rw [hsplit, norm_neg, norm_pow] at hsmall
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd, pow_zero] at hsmall; exact absurd hsmall (lt_irrefl 1)
  · exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 hsmall

theorem charpolyAt_monic (v : HeightOneSpectrum (OC C)) (c : OC C) : (charpolyAt C v c).Monic := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := kappa_finite C v
  exact (minpoly.monic (IsIntegral.of_finite K _)).pow _

theorem normCoord_monic (E : Divisor C) (c : OC C) : (normCoord C E c).Monic :=
  monic_prod_of_monic _ _ fun v _ => (charpolyAt_monic C v c).pow _

/-- **M4-B2.** -/
theorem b2_main (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (E : Divisor C) (hE0 : 0 ≤ E) (xA yA : K) (hxA : R.isInt xA = true) (hyA : R.isInt yA = true) (d : ℕ)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (v : HeightOneSpectrum (OC C)) (hv : E (.inl v) ≠ 0) (ξ η : ℂ_[R.p]) (hP : OverPlC σ C v ξ η) :
    ‖ξ - embC σ xA‖ < 1 ∧ ‖η - embC σ yA‖ < 1 := by
  have hcx : algebraMap (OC C) (FF C) (xOC C) =
      toFFK C (AdjoinRoot.mk C.toPoly (Polynomial.C X)) := by
    rw [toFFK, AdjoinRoot.lift_mk, eval₂_C, xOC, ← IsScalarTower.algebraMap_apply]
  have hcy : algebraMap (OC C) (FF C) (yOC C) = toFFK C (AdjoinRoot.mk C.toPoly X) := by
    rw [toFFK, AdjoinRoot.lift_mk, eval₂_X]; rfl
  have hx := normCoord_root C σ E hE0 v hv ξ η hP _ _ hcx
  have hy := normCoord_root C σ E hE0 v hv ξ η hP _ _ hcy
  simp only [Polynomial.map_C, coe_mapRingHom, map_X, evalAt, Polynomial.map_X, coe_evalRingHom, eval_C,
    eval_X] at hx hy
  exact ⟨checkI_root R σ hR _ (normCoord_monic C E _) xA hxA d hix ξ hx,
    checkI_root R σ hR _ (normCoord_monic C E _) yA hyA d hiy η hy⟩

end Risch.AlgC.M4
