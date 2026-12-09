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
omit [DecidableEq K] [CharZero K] in
/-- The coefficients of `Ψ̄` are the reductions `resPoly R (b k)`. -/
theorem coeff_redB_bivOfVec (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (b : Fin C.n → K[X]) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (k : ℕ) (hk : k < C.n) :
    (redB (bivσ σ (bivOfVec b))).coeff k = resPoly R (b ⟨k, hk⟩) := by
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  ext j
  rw [coeff_map, coe_mapRingHom, coeff_map, coeff_bivσ, coeff_bivOfVec, dite_eq_left hk, coeff_resPoly R hres0,
    toZMod_toZp R σ hR _ (hb _ j)]

omit [Fact (Irreducible C.toPolyK)] in
omit [DecidableEq K] [CharZero K] in
theorem coeff_redB_bivOfVec_ge {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (b : Fin C.n → K[X]) (k : ℕ)
    (hk : C.n ≤ k) : (redB (bivσ σ (bivOfVec b))).coeff k = 0 := by
  ext j
  rw [coeff_map, coe_mapRingHom, coeff_map, coeff_bivσ, coeff_bivOfVec, dite_eq_right (by omega)]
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

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- `X^M ∣ q` as a power series iff as a polynomial. -/
theorem X_pow_dvd_coe {k : Type*} [Field k] (q : k[X]) (M : ℕ) :
    (PowerSeries.X : PowerSeries k) ^ M ∣ (q : PowerSeries k) ↔ (X : k[X]) ^ M ∣ q := by
  rw [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

omit [DecidableEq K] [CharZero K] in
theorem natDegree_resPoly_le (R : Risch.GC.K.DegOnePrime K) (hres0 : R.res 0 = 0) (u : K[X]) :
    (resPoly R u).natDegree ≤ u.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_resPoly R hres0, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), hres0]

omit [DecidableEq K] [CharZero K] in
theorem resPoly_zero (R : Risch.GC.K.DegOnePrime K) : resPoly R 0 = 0 := by simp [resPoly]

/-- **Steps 2–4.** -/
theorem step234_main (hC : ClassPShape C) (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true) (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (d : ℕ) (_hd : 1 ≤ d)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (N : ℕ) (_hN : 1 ≤ N) (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hdeg : ∀ k : Fin C.n, b k ≠ 0 → (b k).natDegree + k ≤ N * d) (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (hb1 : ∃ k i, R.res ((b k).coeff i) ≠ 0) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0 := by
  classical
  have hn : 3 ≤ C.n := hC.1
  have hσF : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)
  have hbσ : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1 := fun k j => (hR.isInt_iff _).1 (hbint k j)
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have hyA' : ‖σ yA‖ ≤ 1 := (hR.isInt_iff _).1 hyA
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  have hsm := smooth_of_goodRed' σ C hC hσF hgood
  have hsmCp := smoothCp_of_goodRed σ C hC hσF hgood
  set Fp := bivσ σ C.toPoly
  have hFpm : Fp.Monic := bivσ_monic σ _ (Risch.GC.K.toPoly_monic C) hσF
  set xAp := toZp (σ xA)
  set xb := PadicInt.toZMod xAp
  have hxb : xb = R.res xA := toZMod_toZp R σ hR xA hxA'
  set P := shiftT xAp Fp
  have hPm : P.Monic := hFpm.map _
  obtain ⟨ι, _, _, Rf, qf, e, qA, hRm, hPprod, hqf, hRred, hcop, hqA⟩ :=
    exists_tubes P hPm _ (fibre_root C R σ hσF xA yA hxA' hyA' hA)
  set φ : PowerSeries ℤ_[R.p] →+* PowerSeries (ZMod R.p) := PowerSeries.map PadicInt.toZMod
  set Rb : ι → (PowerSeries (ZMod R.p))[X] := fun i => (Rf i).map φ
  have hRbm : ∀ i, (Rb i).Monic := fun i => (hRm i).map φ
  set Ψ := bivσ σ (bivOfVec b)
  set ψb := shiftZ xb (redB Ψ)
  set Fsh := shiftZ xb (redB Fp)
  have hFsh : Fsh = ∏ i, Rb i := by
    show shiftZ xb (redB Fp) = ∏ i, (Rf i).map φ
    rw [← Polynomial.map_prod, ← hPprod]; exact (shiftT_red xAp Fp).symm
  -- the reduced norms are nonzero
  have hΨ0 : redB Ψ ≠ 0 := by
    obtain ⟨k, i, hki⟩ := hb1
    intro h0
    have := congrArg (fun G => (G.coeff k).coeff i) h0
    simp only [Polynomial.coeff_zero] at this
    rw [coeff_redB_bivOfVec C R σ hR b hbσ k k.2, coeff_resPoly R hres0] at this
    exact hki this
  have hFbn : (redB Fp).natDegree = C.n := by
    rw [redB, hFpm.natDegree_map, natDegree_bivσ σ _ hσF, Risch.G5.K.natDegree_toPolyK]
  have hΨdeg : (redB Ψ).natDegree < (redB Fp).natDegree := by
    rw [hFbn]
    by_contra hge
    push Not at hge
    have hc := coeff_redB_bivOfVec_ge C σ b _ hge
    exact (leadingCoeff_ne_zero.2 hΨ0) hc
  have hresF := resultant_shiftZ_ne_zero _ _ (irreducible_redB σ C hC hσF hgood) (hFpm.map _) hΨ0 hΨdeg xb
  have hredq : ∀ q, resultant (Rb q) ψb ≠ 0 := by
    have hprodres := resultant_prod_left Finset.univ Rb ψb ψb.natDegree
      (by rw [Finset.prod_eq_one fun i _ => (hRbm i).leadingCoeff]; exact one_ne_zero) le_rfl
    rw [← hFsh] at hprodres
    intro q h0
    apply hresF
    change resultant Fsh ψb Fsh.natDegree ψb.natDegree = 0
    rw [hprodres]
    exact Finset.prod_eq_zero (Finset.mem_univ q) h0
  -- the zero count, then Lemma 6, in each tube
  have hdiv : ∀ q, ∃ s, Rb q ∣ ψb - Polynomial.C (PowerSeries.X ^ (N * d)) * s := by
    intro q
    have hred : PowerSeries.map PadicInt.toZMod (tubeNorm (Rf q) xAp Ψ) ≠ 0 := by
      rw [tubeNorm_red _ (hRm q)]; exact hredq q
    have hcount := tube_count C R σ hR hC hσF hsm hsmCp xA yA hxA hyA
      (by rw [← evalAt_map_hom, hA, map_zero]) vA hvA E hE0 d N hix hiy a ha c₀ hc₀ b hb hbσ Rf hRm hPprod hcop qA
      hqA q hred
    rw [tubeNorm_red _ (hRm q)] at hcount
    have hfac : (redB Fp).map (coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C xb))) =
        Rb q * ∏ j ∈ Finset.univ.erase q, Rb j := by
      change Fsh = _; rw [hFsh, Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    have hRq : (Rb q).map PowerSeries.constantCoeff = qf q ^ e q := by rw [← redPT_eq, hRred]
    have hcopq : IsCoprime ((Rb q).map PowerSeries.constantCoeff)
        ((∏ j ∈ Finset.univ.erase q, Rb j).map PowerSeries.constantCoeff) := by
      rw [Polynomial.map_prod]
      refine IsCoprime.prod_right fun j hj => ?_
      rw [← redPT_eq, ← redPT_eq]
      exact hcop (Finset.ne_of_mem_erase hj).symm
    exact reduced_tube (redB Fp) C.n (smooth_redB_closure _ _ (by rw [redB_map_zmodK σ _ hσF]; exact hgood))
      xb (Rb q) _ (hRbm q) (monic_prod_of_monic _ _ fun j _ => hRbm j) hfac hcopq (qf q) (hqf q).1 (e q) hRq ψb
      (N * d) (by rw [hcount, (hRm q).natDegree_map φ])
  -- the CRT
  set J : Ideal (PowerSeries (ZMod R.p))[X] := Ideal.span {Polynomial.C (PowerSeries.X ^ (N * d))}
  have hmem : ψb ∈ Ideal.span {Fsh} ⊔ J := by
    rw [hFsh, ← Ideal.prod_span_singleton]
    refine mem_prod_sup J (fun i => Ideal.span {Rb i}) Finset.univ (fun i _ j _ hij => ?_) ψb fun i _ => ?_
    · rw [Ideal.isCoprime_span_singleton_iff]
      refine isCoprime_of_cc' (hRbm i) (hRbm j) ?_
      rw [← redPT_eq, ← redPT_eq]; exact hcop hij
    · obtain ⟨s, hs⟩ := hdiv i
      rw [show ψb = (ψb - Polynomial.C (PowerSeries.X ^ (N * d)) * s) +
        Polynomial.C (PowerSeries.X ^ (N * d)) * s by ring]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 hs))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  -- step 4: every coefficient of `ψ̄` is divisible by `t^{Nd}`
  have hFshm : Fsh.Monic := (hFpm.map _).map _
  have hFshn : Fsh.natDegree = C.n := by
    show ((redB Fp).map _).natDegree = C.n
    rw [(hFpm.map _).natDegree_map, hFbn]
  have hψdeg : ψb.degree < Fsh.degree := by
    rw [degree_eq_natDegree hFshm.ne_zero, hFshn]
    refine (degree_map_le).trans_lt ?_
    exact lt_of_le_of_lt degree_le_natDegree (by rw [← hFbn]; exact_mod_cast hΨdeg)
  have hψ : ψb = Polynomial.C (PowerSeries.X ^ (N * d)) * (s %ₘ Fsh) := by
    have h1 : ψb %ₘ Fsh = ψb := (modByMonic_eq_self_iff hFshm).2 hψdeg
    have h2 : (r * Fsh + s * Polynomial.C (PowerSeries.X ^ (N * d))) %ₘ Fsh =
        (Polynomial.C (PowerSeries.X ^ (N * d)) * s) %ₘ Fsh := by
      rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hFshm).2 (dvd_mul_left _ _), zero_add, mul_comm]
    rw [← h1, ← hyz, h2, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  have hcoef : ∀ k : Fin C.n, (X : (ZMod R.p)[X]) ^ (N * d) ∣ (resPoly R (b k)).comp (X + Polynomial.C xb) := by
    intro k
    rw [← X_pow_dvd_coe, ← coeff_redB_bivOfVec C R σ hR b hbσ k k.2]
    have := congrArg (fun G => G.coeff k) hψ
    simp only [coeff_C_mul] at this
    have hcψ : ψb.coeff k = (((redB Ψ).coeff k).comp (X + Polynomial.C xb) : PowerSeries (ZMod R.p)) := by
      simp only [ψb, shiftZ, coeff_map, RingHom.coe_comp, Function.comp_apply, coe_compRingHom,
        coeToPowerSeries.ringHom_apply]
    rw [← hcψ, this]
    exact dvd_mul_right _ _
  -- the degree argument
  have hk1 : ∀ k : Fin C.n, (k : ℕ) ≠ 0 → resPoly R (b k) = 0 := by
    intro k hk
    by_cases hbk : b k = 0
    · rw [hbk, resPoly_zero]
    · refine eq_zero_of_dvd_comp _ xb (N * d) ?_ (hcoef k)
      have := natDegree_resPoly_le R hres0 (b k)
      have := hdeg k hbk
      omega
  obtain ⟨cbar, hc⟩ := eq_C_mul_of_dvd_comp (resPoly R (b ⟨0, by omega⟩)) xb (N * d) (by
    by_cases hbk : b ⟨0, by omega⟩ = 0
    · rw [hbk, resPoly_zero, natDegree_zero]; exact Nat.zero_le _
    · exact (natDegree_resPoly_le R hres0 _).trans (by have := hdeg _ hbk; simpa using this))
    (hcoef ⟨0, by omega⟩)
  refine ⟨cbar, fun h0 => ?_, fun k => ?_⟩
  · obtain ⟨k, i, hki⟩ := hb1
    apply hki
    rw [← coeff_resPoly R hres0]
    by_cases hk : (k : ℕ) = 0
    · have : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [this, hc, h0, map_zero, zero_mul, Polynomial.coeff_zero]
    · rw [hk1 k hk, Polynomial.coeff_zero]
  · split_ifs with hk
    · have : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [this, hc, hxb]
    · exact hk1 k hk

end Main

end Risch.AlgC.M4
