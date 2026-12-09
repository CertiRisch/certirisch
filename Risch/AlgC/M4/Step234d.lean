import Risch.AlgC.M4.Step234c
import Risch.AlgC.M4.SmoothIrr
import Risch.AlgC.M4.TubeAlg

/-!
# ADR 0062 PK′, steps 2–4: reduction mod `p`

`F̄ = F mod p`, `Ψ̄ = Ψ mod p` over `𝔽_p[x][y]`; `shiftZ ā` shifts `x ↦ ā + t` into `𝔽_p⟦t⟧[y]`.
* `shiftT` and the tube norms reduce to `shiftZ` and resultants of the reduced tubes;
* `F̄` is irreducible (`SmoothIrr` over `𝓀[ℚ̄_p]`, H4), so the reduced tube norms of `Ψ ≢ 0` are nonzero.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- Reduction mod `p`, coefficientwise. -/
noncomputable abbrev redB (G : Biv p) : (ZMod p)[X][X] := G.map (mapRingHom PadicInt.toZMod)

/-- `G(ā + t, y)` over `𝔽_p⟦t⟧`. -/
noncomputable def shiftZ (a : ZMod p) (G : (ZMod p)[X][X]) : (PowerSeries (ZMod p))[X] :=
  G.map (coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C a)))

theorem shiftT_red (xA : ℤ_[p]) (G : Biv p) :
    (shiftT xA G).map (PowerSeries.map PadicInt.toZMod) = shiftZ (PadicInt.toZMod xA) (redB G) := by
  rw [shiftT, shiftZ, redB, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, coe_mapRingHom, Polynomial.map_C,
      C_comp, coeToPowerSeries.ringHom_apply, Polynomial.coe_C, PowerSeries.map_C]
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, coe_mapRingHom, Polynomial.map_X,
      X_comp, coeToPowerSeries.ringHom_apply]
    simp

theorem redPT_eq (R : (PowerSeries ℤ_[p])[X]) :
    redPT R = (R.map (PowerSeries.map PadicInt.toZMod)).map PowerSeries.constantCoeff := by
  rw [redPT, Polynomial.map_map]
  congr 1

/-- The reduced tube norm is the resultant of the reduced tube. -/
theorem tubeNorm_red (R : (PowerSeries ℤ_[p])[X]) (hR : R.Monic) (xA : ℤ_[p]) (G : Biv p) :
    PowerSeries.map PadicInt.toZMod (tubeNorm R xA G) =
      resultant (R.map (PowerSeries.map PadicInt.toZMod)) (shiftZ (PadicInt.toZMod xA) (redB G)) := by
  set φ : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) := PowerSeries.map PadicInt.toZMod
  have h1 := resultant_map_map R (shiftT xA G) R.natDegree (shiftT xA G).natDegree φ
  rw [tubeNorm, ← h1, shiftT_red]
  have hRm : (R.map φ).natDegree = R.natDegree := hR.natDegree_map φ
  have hle : (shiftZ (PadicInt.toZMod xA) (redB G)).natDegree ≤ (shiftT xA G).natDegree := by
    rw [← shiftT_red]; exact natDegree_map_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, ← hRm, (hR.map φ).coeff_natDegree, one_pow, one_mul]

section Irr

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (σ : K →+* ℚ_[p])

local notation "𝕂" => PadicAlgCl p

omit [DecidableEq K] [CharZero K] in
theorem embσ_eq (c : K) (hc : ‖σ c‖ ≤ 1) :
    Risch.G5.K.embσ σ c = algebraMap ℤ_[p] 𝕂 (toZp (σ c)) := by
  rw [Risch.G5.K.embσ, RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂]
  congr 1; exact (toZp_coe _ hc).symm

omit [CharZero K] in
omit [DecidableEq K] in
/-- `F̄` over `𝓀[ℚ̄_p]` is `redBivσ σ F`. -/
theorem redB_map_zmodK (F : K[X][X]) (hint : ∀ i j, ‖σ ((F.coeff i).coeff j)‖ ≤ 1) :
    (redB (bivσ σ F)).map (mapRingHom Risch.JacK.zmodK) = redBivσ σ F := by
  classical
  ext1 i
  rw [coeff_map, coe_mapRingHom, coeff_map, coe_mapRingHom, redBivσ, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  have key : Risch.G5.K.redPolyσ σ (F.coeff i) = (((bivσ σ F).coeff i).map PadicInt.toZMod).map Risch.JacK.zmodK := by
    rw [Risch.G5.K.redPolyσ, Risch.G5.K.toKKσ, ← Risch.JacK.Unram.redP_map_psi]
    congr 1
    ext j
    rw [coeff_map, coeff_map, coeff_bivσ, embσ_eq σ _ (hint i j)]
  split_ifs with h
  · exact key.symm
  · rw [← key, notMem_support_iff.mp h, Risch.G5.K.redPolyσ, Risch.G5.K.toKKσ, Polynomial.map_zero,
      Risch.JacK.redP, intLift_zero, Polynomial.map_zero]


omit [DecidableEq K] [CharZero K] in
theorem natDegree_bivσ (F : K[X][X]) (hint : ∀ i j, ‖σ ((F.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ F).natDegree = F.natDegree := by
  rw [← natDegree_map_eq_of_injective (f := mapRingHom (jz (p := p))) (Polynomial.map_injective _ jz_injective'),
    bivσ_map σ F hint, natDegree_map_eq_of_injective (f := mapRingHom (embC σ))
      (Polynomial.map_injective _ (embC σ).injective)]

/-- **`F̄` is irreducible** (H4 through `SmoothIrr`). -/
theorem irreducible_redB (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) :
    Irreducible (redB (bivσ σ C.toPoly)) := by
  set Fb := redB (bivσ σ C.toPoly)
  have hFpm : (bivσ σ C.toPoly).Monic := bivσ_monic σ _ (Risch.GC.K.toPoly_monic C) hint
  have hFbm : Fb.Monic := hFpm.map _
  have hmapK := redB_map_zmodK σ C.toPoly hint
  have hinj : Function.Injective (mapRingHom (Risch.JacK.zmodK (p := p))) :=
    Polynomial.map_injective _ (Risch.JacK.zmodK (p := p)).injective
  have hFn : (redBivσ σ C.toPoly).natDegree = C.n := by
    rw [← hmapK, hFbm.natDegree_map, hFpm.natDegree_map, natDegree_bivσ σ _ hint, Risch.G5.K.natDegree_toPolyK]
  have hshape : ∀ i j, ((redBivσ σ C.toPoly).coeff i).coeff j ≠ 0 → i + j ≤ C.n := fun i j h => by
    refine hC.2.2 i j fun h0 => h ?_
    rw [← hmapK, coeff_map, coe_mapRingHom, coeff_map, coeff_map, coe_mapRingHom, coeff_map, coeff_bivσ, h0]
    have : toZp (σ 0) = (0 : ℤ_[p]) := PadicInt.ext (by rw [toZp_coe _ (by simp)]; simp)
    rw [this, map_zero, map_zero]
  refine ⟨fun hu => ?_, fun G H hGH => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    rw [hFpm.natDegree_map, natDegree_bivσ σ _ hint, Risch.G5.K.natDegree_toPolyK] at this
    have := hC.1; omega
  -- normalize to monic factors
  have hlc : G.leadingCoeff * H.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hGH]; exact hFbm
  have huG : IsUnit G.leadingCoeff := isUnit_iff_exists_inv.2 ⟨_, hlc⟩
  set u := huG.unit
  set G' := G * Polynomial.C (↑u⁻¹ : (ZMod p)[X])
  set H' := H * Polynomial.C (↑u : (ZMod p)[X])
  have hG' : G'.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]; exact u.mul_inv
  have hH' : H'.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, show (↑u : (ZMod p)[X]) = G.leadingCoeff from rfl, mul_comm, hlc]
  have hGH' : Fb = G' * H' := by
    rw [hGH]; simp only [G', H']
    rw [show G * Polynomial.C (↑u⁻¹ : (ZMod p)[X]) * (H * Polynomial.C (↑u : (ZMod p)[X])) =
      G * H * Polynomial.C ((↑u⁻¹ : (ZMod p)[X]) * ↑u) by rw [Polynomial.C_mul]; ring, u.inv_mul, C_1, mul_one]
  have htriv := factor_trivial_of_smooth (redBivσ σ C.toPoly) (G'.map (mapRingHom Risch.JacK.zmodK))
    (H'.map (mapRingHom Risch.JacK.zmodK)) C.n (by have := hC.1; omega) hshape hgood (hG'.map _) (hH'.map _)
    (by rw [← hmapK, show redB (bivσ σ C.toPoly) = G' * H' from hGH', Polynomial.map_mul]) hFn
  rcases htriv with h | h
  · left
    rw [hG'.natDegree_map] at h
    have : G' = 1 := eq_one_of_monic_natDegree_zero hG' h
    have hG : G = Polynomial.C (↑u : (ZMod p)[X]) := by
      have := congrArg (· * Polynomial.C (↑u : (ZMod p)[X])) this
      simp only [G', one_mul, mul_assoc, ← Polynomial.C_mul, u.inv_mul, C_1, mul_one] at this
      exact this
    rw [hG]; exact (Polynomial.isUnit_C.2 u.isUnit)
  · right
    rw [hH'.natDegree_map] at h
    have : H' = 1 := eq_one_of_monic_natDegree_zero hH' h
    have hH : H = Polynomial.C (↑u⁻¹ : (ZMod p)[X]) := by
      have := congrArg (· * Polynomial.C (↑u⁻¹ : (ZMod p)[X])) this
      simp only [H', one_mul, mul_assoc, ← Polynomial.C_mul, u.mul_inv, C_1, mul_one] at this
      exact this
    rw [hH]; exact (Polynomial.isUnit_C.2 u⁻¹.isUnit)

theorem shiftZ_injective (a : ZMod p) :
    Function.Injective (coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C a)) :
      (ZMod p)[X] →+* PowerSeries (ZMod p)) := by
  intro f g h
  simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, coeToPowerSeries.ringHom_apply] at h
  exact comp_X_add_C_injective a (Polynomial.coe_injective (ZMod p) h)

/-- **The shifted reduced norm of `Ψ̄ ≢ 0` is nonzero.** -/
theorem resultant_shiftZ_ne_zero (Fb Ψb : (ZMod p)[X][X]) (hirr : Irreducible Fb) (hFm : Fb.Monic)
    (hΨ0 : Ψb ≠ 0) (hdeg : Ψb.natDegree < Fb.natDegree) (a : ZMod p) :
    resultant (shiftZ a Fb) (shiftZ a Ψb) ≠ 0 := by
  set φ := (coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C a)) : (ZMod p)[X] →+* PowerSeries (ZMod p))
  have hφ := shiftZ_injective a
  intro h0
  rw [shiftZ, shiftZ] at h0
  have h1 : resultant (Fb.map φ) (Ψb.map φ) Fb.natDegree Ψb.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hφ Fb, ← natDegree_map_eq_of_injective hφ Ψb]; exact h0
  rw [resultant_map_map, map_eq_zero_iff φ hφ] at h1
  -- over `𝔽_p(x)`
  set ι := algebraMap (ZMod p)[X] (RatFunc (ZMod p))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have h2 := resultant_map_map Fb Ψb Fb.natDegree Ψb.natDegree ι
  rw [h1, map_zero, ← natDegree_map_eq_of_injective hι Fb, ← natDegree_map_eq_of_injective hι Ψb] at h2
  have hirrK : Irreducible (Fb.map ι) := (hFm.irreducible_iff_irreducible_map_fraction_map).1 hirr
  have hcop : IsCoprime (Fb.map ι) (Ψb.map ι) := by
    refine (hirrK.coprime_iff_not_dvd).2 fun hdvd => ?_
    have hΨK : Ψb.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).2 hΨ0
    have := natDegree_le_of_dvd hdvd hΨK
    rw [natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι] at this
    omega
  exact ((resultant_eq_zero_iff.1 h2).2) hcop

end Irr

end Risch.AlgC.M4
