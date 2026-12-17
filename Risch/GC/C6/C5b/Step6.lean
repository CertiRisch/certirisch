import Risch.GC.C6.C5b.C9

/-!
# ADR 0065 C5b-3: step 6 of Theorem CK′ (the residues; B.4a (ii))

For `ω = ω_{i,a}` and `k ≥ 1`, the coefficient of `s^{kNd−1}` in `ω·(S − s^{Nd})^k` vanishes. In `Ô`, with
`Ψ̂ = c⁻¹ψ̂ − t^{Nd}` and `ρ̂ = (x_A + t)ᵃ·vᵢ·Ψ̂ᵏ`:
* `ι₀(ρ̂) = (x_A + t)ᵃ·D̂·ε₀ᵢ·(S − t^{Nd})ᵏ` (Lemma C9);
* `ι₀(ρ̂) = Tr(ρ̂ε₀) = Tr(ρ̂) − Tr(ρ̂(1 − ε₀))`;
* `Tr(ρ̂) = (x_A + t)ᵃ·D̂·βᵢ(x_A + t)` with `βᵢ` the `i`-th coordinate of `Ψᵏ` (Lemma C3), of degree `≤ kNd − δᵢ`
  (Lemma C2), and `a ≤ δᵢ − 2`;
* `t^{kNd}` divides `Tr(ρ̂(1 − ε₀))`: `ψ̂(1 − ε₀)` is divisible by `t^{Nd}` (B2.4, `ψ ∈ J^{Nd}`) — this is B.4a (ii),
  the other branches over `x_A`, taken in `Ô` instead of branch by branch.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Dv

variable {S : Type*} [CommRing S] {n : ℕ} {𝒯 : Table (PowerSeries S) n}

theorem DvT_smul {k : ℕ} (r : PowerSeries S) {u : TabAlg 𝒯} (hu : DvT k u) : DvT k (r • u) :=
  fun m => by rw [TabAlg.coord_smul]; exact Dvd.dvd.mul_left (hu m) _

theorem DvT_X_smul (k : ℕ) (u : TabAlg 𝒯) : DvT k ((PowerSeries.X ^ k : PowerSeries S) • u) :=
  fun m => by rw [TabAlg.coord_smul]; exact dvd_mul_right _ _

theorem DvT_sub {k : ℕ} {u v : TabAlg 𝒯} (hu : DvT k u) (hv : DvT k v) : DvT k (u - v) :=
  fun m => by rw [TabAlg.coord_sub]; exact dvd_sub (hu m) (hv m)

theorem DvT_pow {k : ℕ} {u : TabAlg 𝒯} (hu : DvT k u) : ∀ j, DvT (j * k) (u ^ j)
  | 0 => by rw [zero_mul]; exact DvT_zero _
  | j + 1 => by rw [pow_succ, add_mul, one_mul]; exact DvT_mul (DvT_pow hu j) hu

end Dv

section Six

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

include hxA in
/-- `f(x) ∈ O_(p)` for `p`-integral `f`, with `f̂ = f(x_A + t)·1`. -/
theorem exists_poly_zpO (f : Polynomial K) (hf : ∀ j, ‖σ (f.coeff j)‖ ≤ 1) :
    ∃ g : zpO R σ hR hA hgood, (g : Risch.GC.K.OC C) = algebraMap (Polynomial K) (Risch.GC.K.OC C) f ∧
      hatS R σ hR hA hgood xA hxA g = shiftZp σ xA f • 1 := by
  classical
  set i0 : Fin C.n := ⟨0, n_pos_of_accept hA⟩
  set b : Fin C.n → Polynomial K := fun m => if m = i0 then f else 0
  have hb : InBK C B ((algebraMap (Polynomial K) (Risch.GC.K.OC C) f : Risch.GC.K.OC C) : FF C) b := by
    have h := InB_coordO hA (algebraMap (Polynomial K) (Risch.GC.K.OC C) f)
    convert h using 2 with m
    rw [coordO_algebraMap, Algebra.algebraMap_eq_smul_one, TabAlg.coord_smul, TabAlg.coord_one]
    simp only [b, mul_ite, mul_one, mul_zero]
    rfl
  have hbn : ∀ m j, ‖σ ((b m).coeff j)‖ ≤ 1 := fun m j => by
    simp only [b]; split_ifs
    · exact hf j
    · simp
  obtain ⟨g, hg, hhat⟩ := exists_zpO R σ hR hA hgood xA hxA _ b hb hbn
  refine ⟨g, Subtype.ext hg, ?_⟩
  rw [hhat]
  refine TabAlg.ext fun m => ?_
  show shiftZp σ xA (b m) = _
  rw [TabAlg.coord_smul, TabAlg.coord_one, show (tabZp hA hgood σ hR xA hxA).z = i0 from rfl]
  simp only [b]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact shiftZp_eq_of_map R σ xA hxA 0 (by simp) 0 (by rw [map_zero, map_zero])

include hxA in
theorem shiftZp_C (q : K) (hq : ‖σ q‖ ≤ 1) :
    shiftZp σ xA (Polynomial.C q) = PowerSeries.C (Risch.AlgC.M4.toZp (σ q)) :=
  shiftZp_eq_of_map R σ xA hxA _ (fun j => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hq
    · rw [map_zero, norm_zero]; exact zero_le_one) _ (by
    rw [PowerSeries.map_C, show zq (Risch.AlgC.M4.toZp (σ q)) = σ q from Risch.AlgC.M4.toZp_coe _ hq, evL_apply,
      Polynomial.map_C, Polynomial.C_comp, Polynomial.coe_C])

include hxA in
theorem shiftZp_X_sub : shiftZp σ xA (X - Polynomial.C xA) = PowerSeries.X :=
  shiftZp_eq_of_map R σ xA hxA _ (fun j => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> simp_all [norm_neg]) _ (by
    rw [PowerSeries.map_X, evL_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    simp)

/-- At every place over `∞`, `v(c⁻¹ψ − (x − x_A)^{Nd}) ≤ v(x^{Nd})` (Lemma C2's input). -/
theorem vInf_Psi_le (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C)
    (hEaff : ∀ w, E (Sum.inr w) = 0) (d N : ℕ) (φ : FF C)
    (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 φ) (c₀ cK : K)
    (w : Risch.GC.K.InfPlace C) :
    vInf C w (algebraMap K (FF C) cK⁻¹ * ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) -
      (xF C - algebraMap K (FF C) xA) ^ (N * d)) ≤ vInf C w (xF C ^ (N * d)) := by
  have h1 := psi_val_inf C xA vA E hEaff d N φ hφ w
  rw [← vInf_apply, ← vInf_apply] at h1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · have : algebraMap K (FF C) cK⁻¹ * ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) =
        algebraMap K (FF C) cK⁻¹ * algebraMap K (FF C) c₀ * ((xF C - algebraMap K (FF C) xA) ^ (N * d) * φ) := by ring
    rw [this, map_mul, map_mul, h1]
    calc vInf C w (algebraMap K (FF C) cK⁻¹) * vInf C w (algebraMap K (FF C) c₀) * vInf C w (xF C ^ (N * d))
        ≤ 1 * 1 * vInf C w (xF C ^ (N * d)) := by
          gcongr
          · exact vInf_const_le C w _
          · exact vInf_const_le C w _
      _ = _ := by rw [one_mul, one_mul]
  · rw [map_pow, map_pow, vInf_xsub]

theorem int_C (q : K) (hq : ‖σ q‖ ≤ 1) (j : ℕ) : ‖σ ((Polynomial.C q).coeff j)‖ ≤ 1 := by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · rw [map_zero, norm_zero]; exact zero_le_one

include hxA in
theorem int_X_sub_C (j : ℕ) : ‖σ ((X - Polynomial.C xA).coeff j)‖ ≤ 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases j with _ | _ | j
  · simp only [if_neg (show (1 : ℕ) ≠ 0 by omega), if_pos rfl, zero_sub, map_neg, norm_neg]; exact hxA
  · simp only [if_pos rfl, if_neg (show (0 + 1 : ℕ) ≠ 0 by omega), sub_zero, map_one, norm_one]; simp
  · simp only [if_neg (show (1 : ℕ) ≠ j + 1 + 1 by omega), if_neg (show j + 1 + 1 ≠ 0 by omega), sub_zero, map_zero,
      norm_zero]; exact zero_le_one

include hR in
/-- **C5b-I3, step 6 (B.4a (ii)).** -/
theorem step6_C (a : List K) (hPA : checkPtAK C.n mc xA a = true) (ha : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hT : checkTubeK R C.n mc xA a ε = true)
    (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = ofL R σ hR hA hgood xA hxA ε)
    (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d N : ℕ) (hNd : 1 ≤ N * d)
    (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : K) (hc₀ : c₀ ≠ 0) (b : Fin C.n → Polynomial K)
    (hb : InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b)
    (hbn : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1) (cbar : ZMod R.p) (hcbar : cbar ≠ 0) (S : PowerSeries ℤ_[R.p])
    (hCS : PowerSeries.C ((cbar.val : ℕ) : ℤ_[R.p]) * S = ι₀ (psiHat hA hgood σ hR xA hxA b))
    (ia : ℕ × ℕ) (hia : ia ∈ holoIdxC C.n δ) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff (k * (N * d) - 1)
      (omegaC R σ hR hA hgood xA hxA ε₀ ia * (PowerSeries.map zq S - PowerSeries.X ^ (N * d)) ^ k) = 0 := by
  classical
  set Kn := N * d
  have hε0 := eps_ne_zero R σ hR hA hgood xA hxA a ε hT ε₀ hred
  have hι1 := iota_eps_one R σ hR hA hgood xA hxA ε₀ hε0 hidem ι₀ hι
  have hιs := iota_smul ε₀ hε0 ι₀ hι
  obtain ⟨hi_lt, -, ha_lt⟩ := mem_holoIdxC hia
  set i : Fin C.n := ⟨ia.1, hi_lt⟩
  -- the constant
  have hcl := Risch.AlgC.M4.isUnit_natCast_val cbar hcbar
  set cK : K := ((cbar.val : ℕ) : K)
  have hσc : σ cK = (((cbar.val : ℕ) : ℤ_[R.p]) : ℚ_[R.p]) := by
    rw [show cK = ((cbar.val : ℕ) : K) from rfl, map_natCast, PadicInt.coe_natCast]
  have hcKn : ‖σ cK‖ = 1 := by rw [hσc, PadicInt.norm_def.symm]; exact PadicInt.isUnit_iff.1 hcl
  have hcK0 : cK ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at hcKn; exact zero_ne_one hcKn
  have hcKi : ‖σ cK⁻¹‖ ≤ 1 := by rw [map_inv₀, norm_inv, hcKn, inv_one]
  have hcinv : Risch.AlgC.M4.toZp (σ cK⁻¹) * ((cbar.val : ℕ) : ℤ_[R.p]) = 1 := by
    apply Subtype.ext
    change ((Risch.AlgC.M4.toZp (σ cK⁻¹) : ℤ_[R.p]) : ℚ_[R.p]) * (((cbar.val : ℕ) : ℤ_[R.p]) : ℚ_[R.p]) = 1
    rw [Risch.AlgC.M4.toZp_coe _ hcKi, ← hσc, map_inv₀, inv_mul_cancel₀ ((map_ne_zero σ).2 hcK0)]
  set cinv := Risch.AlgC.M4.toZp (σ cK⁻¹)
  -- the elements of `O_(p)`
  obtain ⟨ψ, hψFF, hhat⟩ := exists_zpO R σ hR hA hgood xA hxA _ b hb hbn
  obtain ⟨gc, hgc, hgchat⟩ := exists_poly_zpO R σ hR hA hgood xA hxA (Polynomial.C cK⁻¹) (int_C R σ _ hcKi)
  obtain ⟨gx, hgx, hgxhat⟩ := exists_poly_zpO R σ hR hA hgood xA hxA (X - Polynomial.C xA) (int_X_sub_C R σ xA hxA)
  set Ψ : zpO R σ hR hA hgood := gc * ψ - gx ^ Kn
  have hΨhat : hatS R σ hR hA hgood xA hxA Ψ =
      PowerSeries.C cinv • psiHat hA hgood σ hR xA hxA b - (PowerSeries.X ^ Kn : PowerSeries ℤ_[R.p]) • 1 := by
    show hatS R σ hR hA hgood xA hxA (gc * ψ - gx ^ Kn) = _
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, hgchat, hhat, hgxhat, shiftZp_C R σ xA hxA _ hcKi,
      shiftZp_X_sub R σ xA hxA, smul_mul_assoc, one_mul, _root_.smul_pow, one_pow]
  have hS : S = PowerSeries.C cinv * ι₀ (psiHat hA hgood σ hR xA hxA b) := by
    rw [← hCS, ← mul_assoc, ← map_mul, hcinv, map_one, one_mul]
  have hιΨ : ι₀ (hatS R σ hR hA hgood xA hxA Ψ) = S - PowerSeries.X ^ Kn := by
    rw [hΨhat, map_sub, hιs, hιs, map_one, mul_one, hS]
  -- `ρ̂`
  set xh : PowerSeries ℤ_[R.p] := PowerSeries.C (Risch.AlgC.M4.toZp (σ xA)) + PowerSeries.X
  set Ψh := hatS R σ hR hA hgood xA hxA Ψ
  set ρ := xh ^ ia.2 • (TabAlg.vD i * Ψh ^ k)
  set det := (TabAlg.trMat (tabZp hA hgood σ hR xA hxA)).det
  have h1 : ι₀ ρ = xh ^ ia.2 * (det * TabAlg.coord ε₀ i) * (S - PowerSeries.X ^ Kn) ^ k := by
    rw [hιs, map_mul, iota_vD R σ hR hA hgood xA hxA ε₀ hε0 hidem ι₀ hι, map_pow, hιΨ]; ring
  have h2 : ι₀ ρ = TabAlg.tr ρ - TabAlg.tr (ρ * (1 - ε₀)) := by
    have := TabAlg.tr_mul_rankOne ι₀ hιs ε₀ hι ρ
    rw [hι1, mul_one] at this
    rw [← this, ← TabAlg.tr_sub]; congr 1; ring
  -- `Tr(ρ̂)`: Lemmas C3 and C2
  set β : Fin C.n → Polynomial K := fun m => TabAlg.coord (coordO hA ((Ψ ^ k : zpO R σ hR hA hgood) : Risch.GC.K.OC C)) m
  have hβn : ∀ m j, ‖σ ((β m).coeff j)‖ ≤ 1 := fun m j => (Ψ ^ k).2 m j
  have h3 : TabAlg.tr ρ = xh ^ ia.2 * (det * shiftZp σ xA (β i)) := by
    rw [TabAlg.tr_smul, TabAlg.tr_vD_mul, ← map_pow, hatS_eq_psiHat]
    rfl
  have hβdeg : β i ≠ 0 → ((β i).natDegree : ℤ) + δ.getD i 0 ≤ (k * Kn : ℕ) := by
    refine Risch.GC.C4b.OverK.bound_of_val hA β (k * Kn) (fun w => ?_) i
    rw [← InB_coordO hA, ← vInf_apply, ← vInf_apply]
    show vInf C w (((Ψ ^ k : zpO R σ hR hA hgood) : Risch.GC.K.OC C) : FF C) ≤ _
    have hΨFF : (((Ψ : zpO R σ hR hA hgood) : Risch.GC.K.OC C) : FF C) = algebraMap K (FF C) cK⁻¹ *
        ((xF C - algebraMap K (FF C) xA) ^ Kn * (algebraMap K (FF C) c₀ * φ)) - (xF C - algebraMap K (FF C) xA) ^ Kn := by
      show (((gc * ψ - gx ^ Kn : zpO R σ hR hA hgood) : Risch.GC.K.OC C) : FF C) = _
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      have hcoe : (((algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C cK⁻¹)) : Risch.GC.K.OC C) : FF C) =
          algebraMap K (FF C) cK⁻¹ := by
        -- over `K` by the scalar tower `K → K[X] → O → FF` (over `ℚ`, `Subsingleton (ℚ →+* FF C)`)
        show algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C cK⁻¹)) = _
        rw [← IsScalarTower.algebraMap_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [hψFF, hgc, hgx, hcoe, xsub_eq]
      rfl
    simp only [SubmonoidClass.coe_pow]
    rw [map_pow, hΨFF]
    calc _ ≤ vInf C w (xF C ^ Kn) ^ k := pow_le_pow_left₀ zero_le (vInf_Psi_le xA vA E hEaff d N φ hφ c₀ cK w) k
      _ = _ := by rw [← map_pow, ← pow_mul, mul_comm]
  -- `Tr(ρ̂(1 − ε₀))` (B2.4)
  have hz : ((ψ : Risch.GC.K.OC C) : FF C) = (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ) :=
    hψFF
  have hDψ := DvT_psi_sub_eps R σ hR hA hgood xA hxA a hPA ha vA hvA hD ε hT ε₀ hidem hred Kn (ψ : Risch.GC.K.OC C)
    (psi_mem_Jpow xA vA E hE0 d N φ hφ c₀ hc₀ _ hz) b (by rw [hz]; exact hb) hbn
  have hDΨ : DvT Kn (Ψh * (1 - ε₀)) := by
    rw [show Ψh * (1 - ε₀) = PowerSeries.C cinv • (psiHat hA hgood σ hR xA hxA b * (1 - ε₀)) -
        (PowerSeries.X ^ Kn : PowerSeries ℤ_[R.p]) • (1 - ε₀) by
      rw [show Ψh = _ from hΨhat, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]]
    exact DvT_sub (DvT_smul _ hDψ) (DvT_X_smul Kn _)
  have hidem' : IsIdempotentElem (1 - ε₀) := IsIdempotentElem.one_sub hidem
  have hρe : ρ * (1 - ε₀) = xh ^ ia.2 • (TabAlg.vD i * (Ψh * (1 - ε₀)) ^ k) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [mul_pow, hidem'.pow_succ_eq k', smul_mul_assoc, mul_assoc]
  have h4 : (PowerSeries.X : PowerSeries ℤ_[R.p]) ^ (k * Kn) ∣ TabAlg.tr (ρ * (1 - ε₀)) := by
    rw [hρe]
    exact TabAlg.dvd_tr _ _ (DvT_smul _ (DvT_mul_left _ (DvT_pow hDΨ k)))
  -- over `ℚ_p`
  have hccD : PowerSeries.constantCoeff (evL σ xA (CPolynomial.toPoly (discBK C.n mc))) ≠ 0 := by
    rw [← map_atA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_atA, ← CPolynomial.eval_toPoly]
    exact (map_ne_zero σ).2 hD
  set Dq := evL σ xA (CPolynomial.toPoly (discBK C.n mc))
  have hDq : PowerSeries.map zq det = Dq := map_det_trMat R σ hR hA hgood xA hxA
  obtain ⟨T', hT'eq⟩ : ∃ T', T' = PowerSeries.map zq (TabAlg.tr (ρ * (1 - ε₀))) := ⟨_, rfl⟩
  have hT' : (PowerSeries.X : PowerSeries ℚ_[R.p]) ^ (k * Kn) ∣ T' := by
    have := map_dvd (PowerSeries.map (zq (p := R.p))) h4
    rwa [map_pow, PowerSeries.map_X, ← hT'eq] at this
  obtain ⟨Pq, hPqeq⟩ : ∃ Pq, Pq = PowerSeries.map zq xh ^ ia.2 * evL σ xA (β i) := ⟨_, rfl⟩
  have hlhs : omegaC R σ hR hA hgood xA hxA ε₀ ia * (PowerSeries.map zq S - PowerSeries.X ^ Kn) ^ k =
      Pq - Dq⁻¹ * T' := by
    have hkey := congrArg (PowerSeries.map (zq (p := R.p))) (h1.symm.trans (h2.trans (by rw [h3])))
    simp only [map_mul, map_sub, map_pow, PowerSeries.map_X, hDq, ← hT'eq] at hkey
    rw [shiftZp_map σ xA hxA _ (hβn i)] at hkey
    have hinv := PowerSeries.mul_inv_cancel _ hccD
    rw [omegaC, dif_pos hi_lt]
    simp only [map_mul, map_sub, map_pow, PowerSeries.map_X]
    rw [hPqeq]
    linear_combination (Dq⁻¹) * hkey + (PowerSeries.map zq xh ^ ia.2 * evL σ xA (β i) -
      PowerSeries.map zq xh ^ ia.2 * PowerSeries.map zq (TabAlg.coord ε₀ i) *
      (PowerSeries.map zq S - PowerSeries.X ^ Kn) ^ k) * hinv
  rw [hlhs, map_sub]
  have hkK : 1 ≤ k * Kn := Nat.mul_le_mul hk hNd
  have hP0 : PowerSeries.coeff (k * Kn - 1) Pq = 0 := by
    have hPq : Pq = (((X + Polynomial.C (σ xA)) ^ ia.2 * ((β i).map σ).comp (X + Polynomial.C (σ xA)) :
        Polynomial ℚ_[R.p]) : PowerSeries ℚ_[R.p]) := by
      simp only [hPqeq, xh, evL_apply, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C,
        show zq (Risch.AlgC.M4.toZp (σ xA)) = σ xA from Risch.AlgC.M4.toZp_coe _ hxA, add_comm (PowerSeries.C _)]
    rw [hPq, Polynomial.coeff_coe]
    by_cases hβ0 : β i = 0
    · simp [hβ0]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one, Polynomial.natDegree_comp,
      Polynomial.natDegree_X_add_C, mul_one, Polynomial.natDegree_map]
    have h5 : ((β i).natDegree : ℤ) + δ.getD ia.1 0 ≤ ((k * Kn : ℕ) : ℤ) := hβdeg hβ0
    have h6 : ia.2 < (δ.getD ia.1 0 - 1).toNat := ha_lt
    generalize k * Kn = M at h5 hkK ⊢
    omega
  have hT0 : PowerSeries.coeff (k * Kn - 1) (Dq⁻¹ * T') = 0 := by
    obtain ⟨q, hq⟩ := hT'
    rw [hq, mul_left_comm Dq⁻¹ ((PowerSeries.X : PowerSeries ℚ_[R.p]) ^ (k * Kn)) q, PowerSeries.coeff_X_pow_mul',
      if_neg (by omega)]
  rw [hP0, hT0, sub_zero]

end Six

end Risch.GC.C5b.OverK
