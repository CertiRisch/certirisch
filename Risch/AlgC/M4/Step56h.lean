import Risch.AlgC.M4.Step56g

/-!
# ADR 0062 PK′, step 6: the residue at `A` vanishes

The `n` sheets over `x_A` (H6: `F(x_A, y)` separable, so `n` simple roots over `ℂ_p`, each with a branch), Lemma 4
for `ρ = Z/(F_y·(x − x_A)^{kNd})`, Lemma 3 (`Tr ρ = β_{n−1}/(x − x_A)^{kNd}`, residue `0` by Lemma 2's degree
bound), and at the other sheets `ψ` vanishes to order `≥ Nd` (point identity), so their residues are `0`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p])

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ ℂ_[p]

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evalAt_map_fibre {L : Type} [Field L] (φ : K →+* L) (G : K[X][X]) (x : K) (η : L) :
    evalAt (G.map (mapRingHom φ)) (φ x) η = ((G.map (evalRingHom x)).map φ).eval η := by
  rw [evalAt, Polynomial.map_map, Polynomial.map_map]
  congr 2
  refine RingHom.ext fun q => ?_
  simp [eval_map, eval₂_at_apply]

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem evalSer_bivσ_eq (G : K[X][X]) (hG : ∀ i j, ‖σ ((G.coeff i).coeff j)‖ ≤ 1) (Xs Ys : PowerSeries ℂ_[p]) :
    evalSer (bivσ σ G) Xs Ys = evalSerL (G.map (mapRingHom (embC σ))) Xs Ys := by
  rw [evalSer_eq_evalSerL, bivσ_map σ G hG]

/-- **Step 6 over `ℂ_p`.** -/
theorem residue_zero (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsmCp : SmoothCp (bivσ σ C.toPoly)) (xA yA : K) (hxA : ‖σ xA‖ ≤ 1)
    (hA : evalAt C.toPoly xA yA = 0) (hsep : (fibre C xA).Separable)
    (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d N : ℕ) (hNd : 1 ≤ N * d) (a : FF C)
    (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (c₀ : K) (hc₀ : c₀ ≠ 0)
    (b : Fin C.n → K[X])
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (cK : K) (hcK : cK ≠ 0) (i j : ℕ) (hij : i + j + 3 ≤ C.n)
    (k : ℕ) (hk : 1 ≤ k) (Ys : PowerSeries ℂ_[p])
    (hYs : evalSer (bivσ σ C.toPoly) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys = 0)
    (hYs0 : PowerSeries.constantCoeff Ys = embC σ yA) :
    PowerSeries.coeff (k * (N * d) - 1)
      (evalSer (bivσ σ (monomial j (monomial i 1))) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys *
        (evalSer (bivσ σ (derivative C.toPoly)) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys)⁻¹ *
        (PowerSeries.C (embC σ cK)⁻¹ * evalSer (bivσ σ (bivOfVec b)) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys -
          PowerSeries.X ^ (N * d)) ^ k) = 0 := by
  classical
  have hn : 3 ≤ C.n := hC.1
  set φ := embC σ
  set ξ := φ xA
  set Xs : PowerSeries ℂ_[p] := PowerSeries.C ξ + PowerSeries.X
  set FL := C.toPoly.map (mapRingHom φ)
  have hFLY : evalSerL FL Xs Ys = 0 := by rw [← evalSer_bivσ_eq σ _ hint]; exact hYs
  -- the fibre over `ℂ_p`
  set fib := (fibre C xA).map φ
  have hfm : fib.Monic := ((Risch.GC.K.toPoly_monic C).map _).map _
  have hfdeg : fib.natDegree = C.n := by
    rw [natDegree_map, fibre, (Risch.GC.K.toPoly_monic C).natDegree_map, Risch.G5.K.natDegree_toPolyK]
  have hfsep : fib.Separable := hsep.map
  have hf0 : fib ≠ 0 := hfm.ne_zero
  have hfib : ∀ η, evalAt FL ξ η = fib.eval η := fun η => evalAt_map_fibre φ C.toPoly xA η
  have hfibd : ∀ η, evalAt (derivative FL) ξ η = (derivative fib).eval η := fun η => by
    rw [show derivative FL = (derivative C.toPoly).map (mapRingHom φ) from derivative_map _ _,
      evalAt_map_fibre]
    simp only [fib, fibre, derivative_map]
  set T := fib.roots.toFinset
  have hT : T.card = C.n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hfsep), IsAlgClosed.card_roots_eq_natDegree, hfdeg]
  have hTmem : ∀ η, η ∈ T ↔ fib.eval η = 0 := fun η => by
    rw [Multiset.mem_toFinset, mem_roots hf0]; rfl
  have hder : ∀ η ∈ T, (derivative fib).eval η ≠ 0 := fun η hη => by
    have hr : Polynomial.aeval η fib = 0 := by rw [coe_aeval_eq_eval]; exact (hTmem η).1 hη
    have := hfsep.aeval_derivative_ne_zero hr
    rwa [coe_aeval_eq_eval] at this
  have hyA : φ yA ∈ T := by
    rw [hTmem, ← hfib, ← evalAt_map_hom]
    simp [hA]
  -- the branches
  set br : ℂ_[p] → PowerSeries ℂ_[p] := fun η => if η = φ yA then Ys else
    if h : ∃ Y, evalSerL FL Xs Y = 0 ∧ PowerSeries.constantCoeff Y = η then h.choose else 0
  have hbr : ∀ η ∈ T, evalSerL FL Xs (br η) = 0 ∧ PowerSeries.constantCoeff (br η) = η := by
    intro η hη
    by_cases hηA : η = φ yA
    · simp only [br, hηA, ↓reduceIte]; exact ⟨hFLY, hYs0⟩
    · have hex : ∃ Y, evalSerL FL Xs Y = 0 ∧ PowerSeries.constantCoeff Y = η :=
        exists_branchA FL ξ η (by rw [hfib]; exact (hTmem η).1 hη) (by rw [hfibd]; exact hder η hη)
      simp only [br, hηA, ↓reduceIte, hex, ↓reduceDIte]
      exact hex.choose_spec
  -- the sheets
  set e : Fin C.n ≃ T := (T.equivFin.trans (finCongr hT)).symm
  set yv : Fin C.n → ℂ_[p] := fun i => (e i).1
  set ι : Fin C.n → (FF C →+* LaurentSeries ℂ_[p]) := fun i => sheetL ξ C φ (br (yv i)) (hbr _ (e i).2).1
  have hι₀ : ∀ i r, ι i (algebraMap (RatFunc K) (FF C) r) = iota0 φ ξ r := fun i r => sheetL_algebraMap _ _ _ _ _ _
  have hinj : Function.Injective fun i => ι i (yF C) := by
    intro i₁ i₂ h
    simp only [ι, sheetL_yF] at h
    have h' := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h)
    rw [(hbr _ (e i₁).2).2, (hbr _ (e i₂).2).2] at h'
    exact e.injective (Subtype.ext h')
  set iA : Fin C.n := e.symm ⟨φ yA, hyA⟩
  have hiA : yv iA = φ yA := by simp [yv, iA]
  -- the element and Lemma 4
  obtain ⟨β, hβ, hβdeg⟩ := beta_deg C hC hsq hsm xA yA vA hvA E hE0 hEaff d N a ha c₀ cK hc₀ hcK i j k hij
  set t := xF C - algebraMap K (FF C) xA
  set ψ := t ^ (N * d) * (algebraMap K (FF C) c₀ * a)
  set Z := xF C ^ i * yF C ^ j * (ψ * algebraMap K (FF C) cK⁻¹ - t ^ (N * d)) ^ k
  set r : RatFunc K := ((algebraMap K[X] (RatFunc K) ((X - Polynomial.C xA) ^ (N * d))) ^ k)⁻¹
  set ρ := algebraMap (RatFunc K) (FF C) r * Z / FyF C
  have hL4 := lemma4_main C hC.2.1 (iota0 φ ξ) ι hι₀ hinj ρ
  rw [trace_euler C hC.2.1 (by omega) Z β hβ r] at hL4
  -- `x − x_A ↦ s`
  have hsX : shPoly φ ξ (X - Polynomial.C xA) = PowerSeries.X := by simp [shPoly, ξ]
  have hr : iota0 φ ξ r = (ofPS (PowerSeries.X ^ (k * (N * d))))⁻¹ := by
    simp only [r, map_inv₀, map_pow, iota0_algebraMap, map_pow, hsX]
    rw [← pow_mul, mul_comm (N * d) k]
  -- the left side has no residue
  have hlhs : (iota0 φ ξ (r * algebraMap K[X] (RatFunc K) (β ⟨C.n - 1, by omega⟩))).coeff (-1) = 0 := by
    rw [map_mul, hr, iota0_algebraMap, mul_comm, coeff_ofPS_mul_inv _ _ (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by omega))), shPoly_eq_coe, Polynomial.coeff_coe]
    rcases hβdeg with h0 | hdeg
    · rw [h0]; simp
    · refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map]
      omega
  -- the value of each sheet on `ρ`
  set HL := (monomial j (monomial i (1 : K))).map (mapRingHom φ)
  set GyL := (derivative C.toPoly).map (mapRingHom φ)
  set ΨL := (bivOfVec b).map (mapRingHom φ)
  set P : Fin C.n → PowerSeries ℂ_[p] := fun i' => evalSerL HL Xs (br (yv i')) *
    (evalSerL GyL Xs (br (yv i')))⁻¹ * (PowerSeries.C (φ cK)⁻¹ * evalSerL ΨL Xs (br (yv i')) -
      PowerSeries.X ^ (N * d)) ^ k
  have hG0 : ∀ i', PowerSeries.constantCoeff (evalSerL GyL Xs (br (yv i'))) ≠ 0 := fun i' => by
    have h2 : PowerSeries.constantCoeff (br (yv i')) = yv i' := (hbr _ (e i').2).2
    have hcx : PowerSeries.constantCoeff Xs = ξ := by simp [Xs]
    rw [constantCoeff_evalSerL, hcx, h2]
    show evalAt ((derivative C.toPoly).map (mapRingHom φ)) ξ (yv i') ≠ 0
    rw [← derivative_map, hfibd]
    exact hder _ (e i').2
  have hval : ∀ i', (ι i' ρ).coeff (-1) = PowerSeries.coeff (k * (N * d) - 1) (P i') := by
    intro i'
    set Y := br (yv i')
    have hY := (hbr _ (e i').2).1
    have hψ : ι i' ψ = ofPS (evalSerL ΨL Xs Y) := by
      rw [inRK_eq_toFFK C ψ b hb]; exact sheetL_toFFK ξ C φ Y hY _
    have hFy : ι i' (FyF C) = ofPS (evalSerL GyL Xs Y) := by
      rw [FyF_eq]; exact sheetL_toFFK ξ C φ Y hY _
    have hH : evalSerL HL Xs Y = Xs ^ i * Y ^ j := by simp [HL, evalSerL, Xs]
    have hx := sheetL_xF C φ ξ Y hY
    have hyy := sheetL_yF ξ C φ Y hY
    have hc := sheetL_const C φ ξ Y hY
    have hι : ι i' ρ = ofPS (P i') * (ofPS (PowerSeries.X ^ (k * (N * d))))⁻¹ := by
      change sheetL ξ C φ Y hY ρ = _
      change sheetL ξ C φ Y hY ψ = _ at hψ
      change sheetL ξ C φ Y hY (FyF C) = _ at hFy
      simp only [ρ, Z, map_div₀, map_mul, map_pow, map_sub, sheetL_algebraMap, hψ, hFy]
      simp only [t, map_sub, hx, hc, hyy]
      rw [hr, div_eq_mul_inv, inv_ofPS _ (hG0 i')]
      change _ = ofPS (evalSerL HL Xs Y * (evalSerL GyL Xs Y)⁻¹ * (PowerSeries.C (φ cK)⁻¹ * evalSerL ΨL Xs Y -
        PowerSeries.X ^ (N * d)) ^ k) * _
      rw [hH]
      simp only [map_mul, map_pow, map_sub, map_inv₀, Xs, map_add, show φ xA = ξ from rfl]
      ring
    rw [hι, coeff_ofPS_mul_inv _ _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))]
  -- the other sheets: `ψ` vanishes to order `≥ Nd` there
  have hother : ∀ i', i' ≠ iA → PowerSeries.coeff (k * (N * d) - 1) (P i') = 0 := by
    intro i' hi'
    set Y := br (yv i')
    have hY := (hbr _ (e i').2).1
    have hY0 := (hbr _ (e i').2).2
    have hne : yv i' ≠ φ yA := fun h => hi' (by
      apply e.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext h)
    have hpar : ParAt (bivσ σ C.toPoly) ξ (yv i') Xs Y :=
      ⟨by simp [Xs], hY0, by rw [evalSer_bivσ_eq σ _ hint]; exact hY, Or.inl (by simp [Xs])⟩
    have hpi := point_identity C σ hint hsm hsmCp (by omega) xA yA hxA vA hvA E hE0 d N a ha c₀ hc₀ b hb hbint
      ξ (yv i') Xs Y hpar
    have hnA : ¬ OverPlC σ C vA ξ (yv i') := fun hov =>
      hne (pt_of_overA C σ (by omega) xA yA vA hvA ξ (yv i') hov).2
    have hXA : evalSer (bivσ σ (bivOfVec (bXA C xA))) Xs Y = PowerSeries.X := by
      have hj := jz_toZp σ xA hxA
      rw [bivσ_bXA C σ (by omega) xA hxA, evalSer]
      simp only [Polynomial.map_C, eval_C, coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, Xs]
      rw [show (algebraMap ℚ_[p] ℂ_[p]) (PadicInt.Coe.ringHom (toZp (σ xA))) = ξ from hj]
      ring
    simp only [hnA, ↓reduceIte, mul_zero, add_zero, hXA, PowerSeries.order_X, mul_one] at hpi
    have hdvd : PowerSeries.X ^ (N * d) ∣ evalSerL ΨL Xs Y := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [← evalSer_bivσ_eq σ _ (int_bivOfVec σ b hbint)]
      refine PowerSeries.coeff_of_lt_order m ?_
      rw [hpi]
      exact lt_of_lt_of_le (by exact_mod_cast hm) le_self_add
    obtain ⟨Q, hQ⟩ := hdvd
    have hP : P i' = PowerSeries.X ^ (k * (N * d)) * (evalSerL HL Xs Y * (evalSerL GyL Xs Y)⁻¹ *
        (PowerSeries.C (φ cK)⁻¹ * Q - 1) ^ k) := by
      show evalSerL HL Xs Y * (evalSerL GyL Xs Y)⁻¹ * (PowerSeries.C (φ cK)⁻¹ * evalSerL ΨL Xs Y -
        PowerSeries.X ^ (N * d)) ^ k = _
      rw [hQ, show PowerSeries.C (φ cK)⁻¹ * (PowerSeries.X ^ (N * d) * Q) - PowerSeries.X ^ (N * d) =
        PowerSeries.X ^ (N * d) * (PowerSeries.C (φ cK)⁻¹ * Q - 1) by ring, mul_pow, ← pow_mul,
        mul_comm (N * d) k]
      ring
    rw [hP]
    exact coeff_X_pow_mul_eq_zero _ _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  -- the sum
  have hsum := congrArg (fun f : LaurentSeries ℂ_[p] => f.coeff (-1)) hL4
  simp only [HahnSeries.coeff_sum, hval] at hsum
  rw [hlhs, Finset.sum_eq_single iA (fun i' _ h => hother i' h) (by simp)] at hsum
  -- `A`'s sheet is `Ys`
  have hbrA : br (yv iA) = Ys := by simp only [br, hiA, ↓reduceIte]
  simp only [P, hbrA] at hsum
  rw [evalSer_bivσ_eq σ _ (int_monomial σ i j), evalSer_bivσ_eq σ _ (int_derivative σ _ hint),
    evalSer_bivσ_eq σ _ (int_bivOfVec σ b hbint)]
  exact hsum.symm

end Risch.AlgC.M4
