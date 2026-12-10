import Risch.AlgC.M4.P4.S23

/-!
# ADR 0062 P5-L1 `coord_poly_P`: no finite poles ⇒ polynomial coordinates

In a realization of a class P input, an element with order `≥ 0` at every finite `DPlace` is `Σ_{k<n} bₖ(x)·yᵏ` with
`bₖ ∈ Ck[x]`:
1. its minimal polynomial over `Ck(x)` has coefficients without finite poles (the `n` embeddings over each `α`, L2), so
   in `Ck[x]` (`ratFunc_poly`): the element is integral over `Ck[x]`;
2. `L` is the function field of the curve over `Ck` (`toLP`, `AdjoinRoot.lift`, onto by `R.gen`), whose power basis is an
   integral basis by `normal_main` (smoothness over `AlgebraicClosure Ck`: `smoothProjP_any`).
-/

open Polynomial

namespace Risch.AlgC.M4.P5

open Risch.GC Risch.GCInt Risch.Hyp Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P4

section RF

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- A rational function without finite poles is a polynomial. -/
theorem ratFunc_poly (a : RatFunc Ck) (hfin : ∀ α : Ck, a ≠ 0 → 0 ≤ (expand _ (isTransc_shift α) a).order) :
    ∃ q : Ck[X], a = algebraMap Ck[X] (RatFunc Ck) q := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  set n := a.num
  set d := a.denom
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero a
  have hn0 : n ≠ 0 := RatFunc.num_ne_zero ha
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom a
  have hae : a = algebraMap Ck[X] (RatFunc Ck) n / algebraMap Ck[X] (RatFunc Ck) d := (RatFunc.num_div_denom a).symm
  have hd : d.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root d (by
      rw [Polynomial.degree_eq_natDegree hd0]; exact_mod_cast hdeg)
    have hnα : n.eval α ≠ 0 := by
      intro h0
      have h1 : X - Polynomial.C α ∣ n := dvd_iff_isRoot.mpr h0
      have h2 : X - Polynomial.C α ∣ d := dvd_iff_isRoot.mpr hα
      exact not_isUnit_X_sub_C α (hcop.isUnit_of_dvd' h1 h2)
    have h := hfin α ha
    rw [hae, map_div₀, expand_shift_poly, expand_shift_poly] at h
    have htd : taylor α d ≠ 0 := fun h0 => hd0 (taylor_injective α (by rw [h0, map_zero]))
    have hkn := order_kap_eq_zero (q := taylor α n) (by rwa [taylor_coeff_zero])
    have hkd := order_kap_pos htd (by rw [taylor_coeff_zero]; exact hα)
    rw [order_div (kap_ne_zero fun h0 => hn0 (taylor_injective α (by rw [h0, map_zero])))
      (kap_ne_zero htd), hkn] at h
    omega
  have hd1 : d = 1 := (RatFunc.monic_denom a).natDegree_eq_zero.mp hd
  exact ⟨n, by rw [hae, hd1, map_one, div_one]⟩

end RF

section Int

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

/-- **Integral over `Ck[x]`.** On class P, an element pole-free at every finite place is a root of a monic polynomial
over `Ck[x]`. -/
theorem integral_of_orders_P (hC : ClassP inp.C) (z : L)
    (hz : ∀ p : DPlace Ck L, (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop → NN (p.φ z)) :
    ∃ m₀ : Ck[X][X], m₀.Monic ∧ m₀.eval₂ (aeval R.x : Ck[X] →ₐ[Ck] L).toRingHom z = 0 := by
  classical
  set G := toGP R hC
  have hfd : FiniteDimensional G.Kx L := by
    refine Module.finite_of_finrank_pos ?_
    rw [G.deg]; exact Nat.pos_of_ne_zero fun h0 => by
      have := G.minpoly_y; have h1 := G.fK_natDegree
      rw [h0] at h1
      have h2 := minpoly.natDegree_pos G.y_isIntegral
      rw [this, h1] at h2; omega
  -- every coefficient of `minpoly z` is a polynomial in `x`
  have hcoef : ∀ j, ∃ q : Ck[X], (minpoly G.Kx z).coeff j = G.eψ (algebraMap Ck[X] (RatFunc Ck) q) := by
    intro j
    set a := (minpoly G.Kx z).coeff j
    obtain ⟨q, hq⟩ := ratFunc_poly (G.eψ.symm a) fun α hr => by
      obtain ⟨σ, hσ, hτ, hw⟩ := embOver_fin G hC α z fun p hp => hz p hp
      have h := coeff_minpoly_mem (G.τfin α _ (Nat.factorial_pos _)) (fun i => σ (Fin.cast G.deg i))
        (hσ.comp (Fin.cast_injective G.deg)) (fun i => hτ _) NNsub z (fun i => hw _) j
      have h' : NN (lsub 1 one_ne_zero _ (Nat.factorial_pos _) (expand _ (isTransc_shift α) (G.eψ.symm a))) := h
      rw [NN_lsub_iff] at h'
      exact h'.resolve_left ((_root_.map_ne_zero _).2 hr)
    exact ⟨q, by rw [← hq, RingEquiv.apply_symm_apply]⟩
  have hint : IsIntegral G.Kx z := .of_finite G.Kx z
  set m := minpoly G.Kx z
  set ι' : Ck[X] →+* G.Kx := G.eψ.toRingHom.comp (algebraMap Ck[X] (RatFunc Ck))
  have hι' : Function.Injective ι' :=
    G.eψ.injective.comp (IsFractionRing.injective Ck[X] (RatFunc Ck))
  have hlift : m ∈ Polynomial.lifts ι' := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    obtain ⟨q, hq⟩ := hcoef k
    exact ⟨q, by rw [hq]; rfl⟩
  obtain ⟨m₀, hm₀⟩ := (Polynomial.mem_lifts m).mp hlift
  refine ⟨m₀, monic_of_injective hι' (hm₀ ▸ minpoly.monic hint), ?_⟩
  have hcomp : (algebraMap G.Kx L).comp ι' = (aeval R.x : Ck[X] →ₐ[Ck] L).toRingHom := by
    refine RingHom.ext fun q => ?_
    show (G.eψ (algebraMap Ck[X] (RatFunc Ck) q) : L) = aeval R.x q
    rw [G.eψ_apply, G.ψ_algebraMap]; rfl
  rw [← hcomp, ← eval₂_map, hm₀]
  exact minpoly.aeval G.Kx z

/-- **P5-L1.** On class P, an element of a realization pole-free at every finite place has polynomial coordinates in the
power basis. -/
theorem coord_poly_P (hC : ClassP inp.C) (z : L)
    (hz : ∀ p : DPlace Ck L, (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop → NN (p.φ z)) :
    ∃ b : Fin inp.C.n → Ck[X], z = ∑ k, aeval R.x (b k) * R.y ^ (k : ℕ) := by
  classical
  obtain ⟨m₀, hm, hev⟩ := integral_of_orders_P R hC z hz
  set C' := inp.C.baseChange Ck
  have hrat : ∀ (A : Type) [Field A] (f g : ℚ →+* A), f = g := fun A _ f g => Subsingleton.elim f g
  have hK : C'.toPolyK = inp.C.toPoly.map ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck))) := by
    rw [Curve.toPolyK, toPoly_baseChange, Polynomial.map_map, hrat Ck (Rat.castHom Ck) (algebraMap ℚ Ck)]
  haveI : Fact (Irreducible C'.toPolyK) := ⟨hK ▸ irreducible_RatFunc Ck inp.C hC⟩
  haveI : CharZero (AlgebraicClosure Ck) :=
    charZero_of_injective_algebraMap (algebraMap Ck (AlgebraicClosure Ck)).injective
  have hsm : SmoothProjP C'.n (C'.toPoly.map (mapRingHom (algebraMap Ck (AlgebraicClosure Ck)))) := by
    have h := smoothProjP_any (AlgebraicClosure Ck) inp.C hC
    rw [toPoly_baseChange, Polynomial.map_map, Polynomial.mapRingHom_comp,
      hrat (AlgebraicClosure Ck) ((algebraMap Ck (AlgebraicClosure Ck)).comp (Rat.castHom Ck))
        (algebraMap ℚ (AlgebraicClosure Ck))]
    exact h
  -- `FF C' → L`
  have hroot : C'.toPolyK.eval₂ R.ψ R.y = 0 := by
    rw [hK, eval₂_map]
    have : R.ψ.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck))) =
        eval₂RingHom (algebraMap ℚ L) R.x := by
      refine Polynomial.ringHom_ext (fun q => ?_) ?_
      · exact congrArg (· q) (Subsingleton.elim
          ((R.ψ.comp ((algebraMap Ck[X] (RatFunc Ck)).comp (mapRingHom (algebraMap ℚ Ck)))).comp Polynomial.C)
          ((eval₂RingHom (algebraMap ℚ L) R.x).comp Polynomial.C))
      · simp [R.ψ_algebraMap, R.ψ_X]
    rw [this]; exact R.curve
  set Φ : FF C' →+* L := AdjoinRoot.lift R.ψ R.y hroot
  have hΦof : ∀ r : RatFunc Ck, Φ (AdjoinRoot.of _ r) = R.ψ r := fun r => AdjoinRoot.lift_of hroot
  have hΦy : Φ (yF C') = R.y := AdjoinRoot.lift_root hroot
  have hΦalg : Φ.comp (algebraMap Ck[X] (FF C')) = (aeval R.x : Ck[X] →ₐ[Ck] L).toRingHom := by
    refine RingHom.ext fun q => ?_
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply Ck[X] (RatFunc Ck) (FF C'), AdjoinRoot.algebraMap_eq,
      hΦof, R.ψ_algebraMap]; rfl
  -- `Φ` is onto
  have hsurj : ∀ w : L, ∃ w', Φ w' = w := by
    intro w
    have hmem : w ∈ (Φ.fieldRange.toIntermediateField fun c => ⟨AdjoinRoot.of _ (RatFunc.C c), by
        rw [hΦof, R.ψ_C]⟩ : IntermediateField Ck L) := by
      have hle : IntermediateField.adjoin Ck {R.x, R.y} ≤ (Φ.fieldRange.toIntermediateField fun c =>
          ⟨AdjoinRoot.of _ (RatFunc.C c), by rw [hΦof, R.ψ_C]⟩) := by
        rw [IntermediateField.adjoin_le_iff]
        intro u hu
        rcases hu with rfl | rfl
        · exact ⟨AdjoinRoot.of _ RatFunc.X, by rw [hΦof, R.ψ_X]⟩
        · exact ⟨yF C', hΦy⟩
      rw [R.gen] at hle
      exact hle (IntermediateField.mem_top)
    exact hmem
  obtain ⟨z', hz'⟩ := hsurj z
  have hint : IsIntegral Ck[X] z' := ⟨m₀, hm, Φ.injective (by
    rw [map_zero, ← hev, ← hz', hom_eval₂, hΦalg])⟩
  obtain ⟨b, hb⟩ := normal_main C' hsm ⟨z', hint⟩
  refine ⟨b, ?_⟩
  rw [← hz', show (z' : FF C') = ((⟨z', hint⟩ : Risch.GC.K.OC C') : FF C') from rfl, hb, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, hΦy, AdjoinRoot.algebraMap_eq, hΦof, R.ψ_algebraMap]

end Int

end Risch.AlgC.M4.P5
