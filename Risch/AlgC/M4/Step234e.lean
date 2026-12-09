import Risch.AlgC.M4.Step234d
import Risch.AlgC.M4.ReducedTube
import Risch.AlgC.M4.HenselZpT

/-!
# ADR 0062 PK′, steps 2–4: the tubes, Lemma 6, the CRT and step 4

* smoothness of `F̄` over `ZMod p`'s algebraic closure from H4 (over `𝓀[ℚ̄_p]`);
* the tubes: the reduced fibre `F̄(x̄_A, y)` is a product of powers of distinct monic irreducibles, lifted by Lemma 5;
  `y − yb_A` is one of them (A's tube);
* in each tube the reduced norm of `Ψ̄` has order `Nd·deg` (the zero count), so Lemma 6 gives `R̄_q ∣ ψ̄ − t^{Nd}·s_q`;
  the CRT gives `ψ̄ ≡ t^{Nd}·s (mod F̄(x̄_A + t, y))`, and step 4's degree argument gives the conclusion.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

/-- Smoothness descends along a field embedding. -/
theorem smoothProjP_of_map {L L' : Type} [Field L] [Field L'] (f : L →+* L') (n : ℕ) (P : L[X][X])
    (h : SmoothProjP n (P.map (mapRingHom f))) : SmoothProjP n P := by
  refine ⟨fun ξ η h0 => ?_, fun β hβ => ?_⟩
  · have h0' : evalAt (P.map (mapRingHom f)) (f ξ) (f η) = 0 := by rw [← evalAt_map_hom, h0, map_zero]
    rcases h.1 _ _ h0' with hx | hy
    · left; intro hz; apply hx; rw [dXL_map, ← evalAt_map_hom, hz, map_zero]
    · right; intro hz; apply hy; rw [derivative_map, ← evalAt_map_hom, hz, map_zero]
  · have hβ' : (topF n (P.map (mapRingHom f))).IsRoot (f β) := by
      rw [topF_map, IsRoot, eval_map, eval₂_at_apply, hβ.eq_zero, map_zero]
    rcases h.2 _ hβ' with hd | hs
    · left; intro hz; apply hd; rw [topF_map, derivative_map, eval_map, eval₂_at_apply, hz, map_zero]
    · right; intro hz; apply hs; rw [subTopF_map, eval_map, eval₂_at_apply, hz, map_zero]

variable {p : ℕ} [Fact p.Prime]

/-- **`F̄` is smooth over `ZMod p`'s algebraic closure.** -/
theorem smooth_redB_closure (Fb : (ZMod p)[X][X]) (n : ℕ)
    (h : SmoothProjP n (Fb.map (mapRingHom Risch.JacK.zmodK))) :
    SmoothProjP n (Fb.map (mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
  let _ : Algebra (ZMod p) (Valued.ResidueField (PadicAlgCl p)) := (Risch.JacK.zmodK (p := p)).toAlgebra
  let φ : AlgebraicClosure (ZMod p) →ₐ[ZMod p] Valued.ResidueField (PadicAlgCl p) := IsAlgClosed.lift
  refine smoothProjP_of_map φ.toRingHom n _ ?_
  rw [Polynomial.map_map, mapRingHom_comp]
  have : φ.toRingHom.comp (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = Risch.JacK.zmodK :=
    φ.comp_algebraMap
  rw [this]; exact h

/-- **The tubes.** -/
theorem exists_tubes (P : (PowerSeries ℤ_[p])[X]) (hP : P.Monic) (yb : ZMod p) (hroot : (redPT P).IsRoot yb) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), ∃ (Rf : ι → (PowerSeries ℤ_[p])[X]) (qf : ι → (ZMod p)[X])
      (e : ι → ℕ) (qA : ι),
      (∀ i, (Rf i).Monic) ∧ P = ∏ i, Rf i ∧ (∀ i, Irreducible (qf i) ∧ (qf i).Monic) ∧
      (∀ i, redPT (Rf i) = qf i ^ e i) ∧ (Pairwise fun i j => IsCoprime (redPT (Rf i)) (redPT (Rf j))) ∧
      (∀ q, q ≠ qA → IsCoprime (redPT (Rf q)) (X - Polynomial.C yb)) := by
  classical
  set P0 := redPT P
  have hP0 : P0.Monic := hP.map _
  set S := (UniqueFactorizationMonoid.normalizedFactors P0).toFinset
  obtain ⟨hfac, hmem⟩ := exists_primePow_factorization P0 hP0
  set cnt := fun q => (UniqueFactorizationMonoid.normalizedFactors P0).count q
  -- distinct members of `S` are coprime
  have hcopS : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → IsCoprime q q' := by
    intro q hq q' hq' hne
    refine ((hmem q hq).1.coprime_iff_not_dvd).2 fun hdvd => hne ?_
    exact eq_of_monic_of_associated (hmem q hq).2 (hmem q' hq').2
      ((hmem q hq).1.associated_of_dvd (hmem q' hq').1 hdvd)
  -- Lemma 5
  obtain ⟨Rf, hRm, hRred, hRprod⟩ := hensel_zpt P hP (fun q : S => q.1 ^ cnt q.1)
    (fun q => ((hmem q.1 q.2).2).pow _)
    (fun q q' hne => (hcopS q.1 q.2 q'.1 q'.2 (fun h => hne (Subtype.ext h))).pow)
    (by change P0 = _; rw [hfac]; exact (Finset.prod_coe_sort S fun q => q ^ cnt q).symm)
  -- A's tube
  have hlin : Irreducible (X - Polynomial.C yb) := irreducible_X_sub_C yb
  obtain ⟨qA, hqA, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP0.ne_zero hlin
    (dvd_iff_isRoot.2 hroot)
  have hqAeq : qA = X - Polynomial.C yb :=
    (eq_of_monic_of_associated (monic_X_sub_C yb) (hmem qA (Multiset.mem_toFinset.2 hqA)).2 hassoc).symm
  refine ⟨S, inferInstance, inferInstance, Rf, fun q => q.1, fun q => cnt q.1, ⟨qA, Multiset.mem_toFinset.2 hqA⟩,
    hRm, hRprod, fun q => hmem q.1 q.2, hRred, fun q q' hne => ?_, fun q hq => ?_⟩
  · show IsCoprime (redPT (Rf q)) (redPT (Rf q'))
    rw [hRred, hRred]
    exact (hcopS q.1 q.2 q'.1 q'.2 (fun h => hne (Subtype.ext h))).pow
  · rw [hRred, ← hqAeq]
    exact (hcopS q.1 q.2 qA (Multiset.mem_toFinset.2 hqA) (fun h => hq (Subtype.ext h))).pow_left

section Bridge

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem toZMod_toZp (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (c : K) (hc : ‖σ c‖ ≤ 1) : PadicInt.toZMod (toZp (σ c)) = R.res c := by
  rw [← hR.res_eq c hc]
  congr 1
  exact PadicInt.ext (toZp_coe _ hc)

omit [Fact (Irreducible C.toPolyK)] in
/-- The coefficients of `Ψ̄` are the reductions `resPoly R (b k)`. -/
theorem coeff_redB_bivOfVec (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (b : Fin C.n → K[X]) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (k : ℕ) (hk : k < C.n) :
    (redB (bivσ σ (bivOfVec b))).coeff k = resPoly R (b ⟨k, hk⟩) := by
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  ext j
  rw [coeff_map, coe_mapRingHom, coeff_map, coeff_bivσ, coeff_bivOfVec, dif_pos hk, coeff_resPoly R hres0,
    toZMod_toZp R σ hR _ (hb _ j)]

omit [Fact (Irreducible C.toPolyK)] in
theorem coeff_redB_bivOfVec_ge {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (b : Fin C.n → K[X]) (k : ℕ)
    (hk : C.n ≤ k) : (redB (bivσ σ (bivOfVec b))).coeff k = 0 := by
  ext j
  rw [coeff_map, coe_mapRingHom, coeff_map, coeff_bivσ, coeff_bivOfVec, dif_neg (by omega)]
  have : toZp (0 : ℚ_[p]) = (0 : ℤ_[p]) := PadicInt.ext (by rw [toZp_coe _ (by simp)]; simp)
  simp only [Polynomial.coeff_zero, map_zero, this]


theorem redPT_shiftT_eval {p : ℕ} [Fact p.Prime] (xA : ℤ_[p]) (G : Biv p) (y : ZMod p) :
    (redPT (shiftT xA G)).eval y = evalAt (redB G) (PadicInt.toZMod xA) y := by
  rw [redPT_eq, shiftT_red, shiftZ, Polynomial.map_map, evalAt]
  congr 2
  refine RingHom.ext fun q => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, coeToPowerSeries.ringHom_apply,
    coe_evalRingHom]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp

omit [DecidableEq K] [CharZero K] in
/-- `ȳ_A` is a root of the reduced fibre. -/
theorem fibre_root (C : Curve K) [Fact (Irreducible C.toPolyK)] (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (xA yA : K) (hxA : ‖σ xA‖ ≤ 1)
    (hyA : ‖σ yA‖ ≤ 1) (hA : evalAt C.toPoly xA yA = 0) :
    (redPT (shiftT (toZp (σ xA)) (bivσ σ C.toPoly))).IsRoot (PadicInt.toZMod (toZp (σ yA))) := by
  rw [IsRoot, redPT_shiftT_eval, redB, ← evR_eq_evalAt, ← evR_map]
  have h0 : evR (bivσ σ C.toPoly) (toZp (σ xA)) (toZp (σ yA)) = 0 := by
    apply jz_injective'
    rw [map_zero, evR_map, bivσ_map σ _ hint, jz_toZp σ xA hxA, jz_toZp σ yA hyA, evR_eq_evalAt,
      ← evalAt_map_hom, hA, map_zero]
  rw [h0, map_zero]

end Bridge

end Risch.AlgC.M4
