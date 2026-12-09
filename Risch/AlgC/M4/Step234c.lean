import Risch.AlgC.M4.Step234b
import Risch.AlgC.M4.Weierstrass

/-!
# ADR 0062 PK′, steps 2–4: the zero count in each tube

For each tube `R_q` of `F(x_A + t, y)`, the order of `N_q(Ψ) mod p` is `Nd·deg R_q`: by the Weierstrass count it is the
number of zeros of `N_q(Ψ)` in the disc; by Lemma 6′ that is `Σ_{P ∈ T_q} ord_P(Ψ)`; and the identity at each point
together with the counts of the points of `A` and of `E` gives `Nd·deg R_q`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K

namespace Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- A parametrization at each point of the curve (`0` off it). -/
noncomputable def parXY (F : Biv p) (hF : SmoothCp F) (x₀ η : ℂ_[p]) : PowerSeries ℂ_[p] × PowerSeries ℂ_[p] :=
  if h : evalPt F x₀ η = 0 then ((exists_parAt F hF x₀ η h).choose, (exists_parAt F hF x₀ η h).choose_spec.choose)
  else (0, 0)

theorem parXY_spec (F : Biv p) (hF : SmoothCp F) (x₀ η : ℂ_[p]) (h : evalPt F x₀ η = 0) :
    ParAt F x₀ η (parXY F hF x₀ η).1 (parXY F hF x₀ η).2 := by
  simp only [parXY, h, ↓reduceDIte]
  exact (exists_parAt F hF x₀ η h).choose_spec.choose_spec

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
  (σ : K →+* ℚ_[p])

omit [DecidableEq K] [CharZero K] [Fact (Irreducible C.toPolyK)] in
theorem bivOfVec_bXA (hn : 1 ≤ C.n) (xA : K) : bivOfVec (bXA C xA) = Polynomial.C (X - Polynomial.C xA) := by
  rw [bivOfVec, Finset.sum_eq_single (⟨0, by omega⟩ : Fin C.n)]
  · simp [bXA]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [bXA, this]
  · simp

omit [DecidableEq K] [Fact (Irreducible C.toPolyK)] in
/-- `x − x_A` through `σ` is `C(X − x_A)`. -/
theorem bivσ_bXA (hn : 1 ≤ C.n) (xA : K) (hxA : ‖σ xA‖ ≤ 1) :
    bivσ σ (bivOfVec (bXA C xA)) = Polynomial.C (X - Polynomial.C (toZp (σ xA))) := by
  apply Polynomial.map_injective (mapRingHom jz) (Polynomial.map_injective jz jz_injective')
  rw [bivσ_map σ _ (int_bivOfVec σ _ (int_bXA C σ xA hxA)), bivOfVec_bXA C hn]
  simp [jz_toZp σ xA hxA]

omit [DecidableEq K] [Fact (Irreducible C.toPolyK)] in
/-- The tube norm of `x − x_A` is `t^{deg R}`. -/
theorem tubeNorm_bXA (hn : 1 ≤ C.n) (xA : K) (hxA : ‖σ xA‖ ≤ 1) (R : (PowerSeries ℤ_[p])[X]) :
    tubeNorm R (toZp (σ xA)) (bivσ σ (bivOfVec (bXA C xA))) = PowerSeries.X ^ R.natDegree := by
  rw [tubeNorm, bivσ_bXA C σ hn xA hxA, shiftT, Polynomial.map_C]
  have : (coeToPowerSeries.ringHom.comp (compRingHom (X + Polynomial.C (toZp (σ xA)))))
      (X - Polynomial.C (toZp (σ xA))) = PowerSeries.X := by
    simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom, sub_comp, X_comp, C_comp,
      add_sub_cancel_right, coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [this, show resultant R (Polynomial.C PowerSeries.X) = resultant R (Polynomial.C PowerSeries.X) R.natDegree 0
    by rw [natDegree_C], resultant_C_zero_right]

omit [DecidableEq K] [Fact (Irreducible C.toPolyK)] in
theorem order_tubeNorm_bXA (hn : 1 ≤ C.n) (xA : K) (hxA : ‖σ xA‖ ≤ 1) (R : (PowerSeries ℤ_[p])[X]) :
    (PowerSeries.map PadicInt.toZMod (tubeNorm R (toZp (σ xA)) (bivσ σ (bivOfVec (bXA C xA))))).order =
      R.natDegree ∧
    PowerSeries.map PadicInt.toZMod (tubeNorm R (toZp (σ xA)) (bivσ σ (bivOfVec (bXA C xA)))) ≠ 0 := by
  rw [tubeNorm_bXA C σ hn xA hxA, map_pow, PowerSeries.map_X]
  exact ⟨by rw [PowerSeries.order_X_pow], pow_ne_zero _ PowerSeries.X_ne_zero⟩

omit [DecidableEq K] [CharZero K] in
theorem bivσ_monic (F : K[X][X]) (hF : F.Monic) (hint : ∀ i j, ‖σ ((F.coeff i).coeff j)‖ ≤ 1) :
    (bivσ σ F).Monic := by
  have hinj : Function.Injective (mapRingHom (jz (p := p))) := Polynomial.map_injective _ jz_injective'
  have hmap := bivσ_map σ F hint
  have hm : ((bivσ σ F).map (mapRingHom jz)).Monic := by rw [hmap]; exact hF.map _
  rw [Monic, ← (map_eq_one_iff (mapRingHom (jz (p := p))) hinj), ← leadingCoeff_map_of_injective hinj]
  exact hm

open Classical in
/-- **The zero count in tube `q`.** -/
theorem tube_count (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hC : ClassPShape C) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsmCp : SmoothCp (bivσ σ C.toPoly))
    (xA yA : K) (hxA : R.isInt xA = true) (hyA : R.isInt yA = true)
    (hAc : evalAt (C.toPoly.map (mapRingHom (embC σ))) (embC σ xA) (embC σ yA) = 0)
    (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (d N : ℕ)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 a) (c₀ : K) (hc₀ : c₀ ≠ 0)
    (b : Fin C.n → K[X])
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hbint : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1)
    {ι : Type} [Fintype ι] (Rf : ι → (PowerSeries ℤ_[R.p])[X]) (hmon : ∀ i, (Rf i).Monic)
    (hprod : shiftT (toZp (σ xA)) (bivσ σ C.toPoly) = ∏ i, Rf i)
    (hcop : Pairwise fun i j => IsCoprime (redPT (Rf i)) (redPT (Rf j)))
    (qA : ι) (hqA : ∀ q, q ≠ qA → IsCoprime (redPT (Rf q)) (X - Polynomial.C (PadicInt.toZMod (toZp (σ yA)))))
    (q : ι) (hred : PowerSeries.map PadicInt.toZMod (tubeNorm (Rf q) (toZp (σ xA)) (bivσ σ (bivOfVec b))) ≠ 0) :
    (PowerSeries.map PadicInt.toZMod (tubeNorm (Rf q) (toZp (σ xA)) (bivσ σ (bivOfVec b)))).order =
      ((N * d * (Rf q).natDegree : ℕ) : ℕ∞) := by
  have hn : 2 ≤ C.n := by have := hC.1; omega
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have hyA' : ‖σ yA‖ ≤ 1 := (hR.isInt_iff _).1 hyA
  set Fp := bivσ σ C.toPoly
  have hFm : Fp.Monic := bivσ_monic σ _ (Risch.GC.K.toPoly_monic C) hint
  set xAp := toZp (σ xA)
  set x₀ := jz xAp
  have hx₀ : x₀ = embC σ xA := jz_toZp σ xA hxA'
  have hy₀ : jz (toZp (σ yA)) = embC σ yA := jz_toZp σ yA hyA'
  set Ψ := bivσ σ (bivOfVec b)
  set ΨX := bivσ σ (bivOfVec (bXA C xA))
  set Rts : {t : ℂ_[R.p] // ‖t‖ < 1} → Finset ℂ_[R.p] := fun t₀ => (evalP t₀.1 (Rf q)).roots.toFinset
  set fA : ℂ_[R.p] × ℂ_[R.p] → ℕ∞ := fun P => if OverPlC σ C vA P.1 P.2 then 1 else 0
  set fE : ℂ_[R.p] × ℂ_[R.p] → ℕ∞ := fun P => ∑ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn,
    (((E (.inl v)).toNat : ℕ) : ℕ∞) * (if OverPlC σ C v P.1 P.2 then 1 else 0)
  -- curve points
  have hpt : ∀ ξ η : ℂ_[R.p], evalPt Fp ξ η = evalAt (C.toPoly.map (mapRingHom (embC σ))) ξ η := fun ξ η => by
    rw [evalPt_eq_evalAt, bivσ_map σ _ hint]
  -- the tube of a point near `A`
  have htubeA : ∀ ξ η : ℂ_[R.p], evalAt (C.toPoly.map (mapRingHom (embC σ))) ξ η = 0 → ‖ξ - x₀‖ < 1 →
      ‖η - embC σ yA‖ < 1 → ∀ j, (evalP (ξ - x₀) (Rf j)).IsRoot η ↔ j = qA := by
    intro ξ η hξη hξ hη j
    constructor
    · intro hj
      by_contra hne
      exact not_root_of_coprime (Rf j) (hmon j) _ (hqA j hne) _ hξ η (by rw [hy₀]; exact hη) hj
    · intro hjq
      subst hjq
      obtain ⟨j', hj'⟩ := exists_tube_root Fp xAp Rf hprod (ξ - x₀) hξ η
        (by rw [show x₀ + (ξ - x₀) = ξ by ring, hpt]; exact hξη)
      by_cases hjq' : j' = j
      · exact hjq' ▸ hj'
      · exact absurd hj' (not_root_of_coprime (Rf j') (hmon j') _ (hqA j' hjq') _ hξ η (by rw [hy₀]; exact hη))
  -- Lemma 6′ with chosen parametrizations
  have hL6 : ∀ (t₀ : {t : ℂ_[R.p] // ‖t‖ < 1}) (a' : Biv R.p), orderAt t₀.1 (tubeNorm (Rf q) xAp a') =
      ∑ η ∈ Rts t₀, (evalSer a' (parXY Fp hsmCp (x₀ + t₀.1) η).1 (parXY Fp hsmCp (x₀ + t₀.1) η).2).order := by
    intro t₀ a'
    refine lemma6' Fp hFm hsmCp xAp Rf hmon hprod hcop t₀.1 t₀.2 q _ _ (fun η hη => ?_) a'
    exact parXY_spec Fp hsmCp _ η (evalPt_of_root Fp xAp Rf hprod t₀.1 t₀.2 q η ((mem_roots'.1 hη).2))
  -- the identity, summed over the roots at each `t₀`
  have hsum : ∀ t₀ : {t : ℂ_[R.p] // ‖t‖ < 1},
      orderAt t₀.1 (tubeNorm (Rf q) xAp Ψ) + ((N * d : ℕ) : ℕ∞) * ∑ η ∈ Rts t₀, fA (x₀ + t₀.1, η) =
        ((N * d : ℕ) : ℕ∞) * orderAt t₀.1 (tubeNorm (Rf q) xAp ΨX) + (N : ℕ∞) * ∑ η ∈ Rts t₀, fE (x₀ + t₀.1, η) := by
    intro t₀
    rw [hL6, hL6, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η hη => ?_
    have hon := evalPt_of_root Fp xAp Rf hprod t₀.1 t₀.2 q η ((mem_roots'.1 (Multiset.mem_toFinset.1 hη)).2)
    exact point_identity C σ hint hsm hsmCp (by omega) xA yA hxA' vA hvA E hE0 d N a ha c₀ hc₀ b hb hbint
      (x₀ + t₀.1) η _ _ (parXY_spec Fp hsmCp _ η hon)
  have hne : ∀ j (t₀ : ℂ_[R.p]) (ht : ‖t₀‖ < 1), evalP t₀ (Rf j) ≠ 0 := fun j t₀ ht => by
    rw [evalP_eq_hom t₀ ht, evalPHom, coe_mapRingHom]; exact ((hmon j).map _).ne_zero
  -- the four sums
  have hfinΨ := orderAt_support_finite _ hred
  have hX := order_tubeNorm_bXA C σ (by omega) xA hxA' (Rf q)
  have hfinX := orderAt_support_finite _ hX.2
  set SA : Finset (ℂ_[R.p] × ℂ_[R.p]) := {(embC σ xA, embC σ yA)}
  have hfA : ∀ P, P ∉ SA → fA P = 0 := by
    intro P hP
    simp only [fA]
    rw [ite_eq_right]
    intro hov
    obtain ⟨h1, h2⟩ := pt_of_overA C σ hn xA yA vA hvA P.1 P.2 hov
    exact hP (by simp [SA, Prod.ext_iff, h1, h2])
  have hfE : ∀ P, P ∉ ptsE C σ hsm E → fE P = 0 := by
    intro P hP
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [ite_eq_right, mul_zero]
    intro hov
    apply hP
    simp only [ptsE, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨v, hv, hov⟩
  have hfinA := tube_support_finite x₀ Rts fA SA hfA
  have hfinE := tube_support_finite x₀ Rts fE (ptsE C σ hsm E) hfE
  have hsumA : ∑ᶠ t₀ : {t : ℂ_[R.p] // ‖t‖ < 1}, ∑ η ∈ Rts t₀, fA (x₀ + t₀.1, η) = if q = qA then 1 else 0 := by
    split_ifs with hq
    · rw [finsum_tube_eq x₀ Rts fA SA hfA]
      · simp only [SA, Finset.sum_singleton, fA, overA C σ hsm hn xA yA vA hvA, ↓reduceIte]
      · intro P hP
        simp only [SA, Finset.mem_singleton] at hP
        subst hP
        refine ⟨by simp [hx₀], ?_⟩
        rw [Multiset.mem_toFinset, mem_roots', hq]
        exact ⟨hne _ _ (by simp [hx₀]), (htubeA _ _ hAc (by simp [hx₀]) (by simp) qA).2 rfl⟩
    · refine finsum_tube_eq_zero x₀ Rts fA SA hfA fun P hP h => ?_
      simp only [SA, Finset.mem_singleton] at hP
      subst hP
      rw [Multiset.mem_toFinset, mem_roots']
      exact fun hr => hq ((htubeA _ _ hAc h (by simp) q).1 hr.2)
  have hsumE : ∑ᶠ t₀ : {t : ℂ_[R.p] // ‖t‖ < 1}, ∑ η ∈ Rts t₀, fE (x₀ + t₀.1, η) = if q = qA then (d : ℕ∞) else 0 := by
    have hB2 : ∀ P ∈ ptsE C σ hsm E, evalAt (C.toPoly.map (mapRingHom (embC σ))) P.1 P.2 = 0 ∧
        ‖P.1 - x₀‖ < 1 ∧ ‖P.2 - embC σ yA‖ < 1 := by
      intro P hP
      obtain ⟨v, hv, hov⟩ := ptsE_over C σ hsm E P hP
      obtain ⟨h1, h2⟩ := b2_main C R σ hR E hE0 xA yA hxA hyA d hix hiy v hv P.1 P.2 hov
      exact ⟨hov.1, by rw [hx₀]; exact h1, h2⟩
    split_ifs with hq
    · rw [finsum_tube_eq x₀ Rts fE (ptsE C σ hsm E) hfE]
      · have := sum_ptsE C σ hsm E
        rw [d_eq C R σ hR E xA d hix]
        simp only [fE]
        exact_mod_cast this
      · intro P hP
        obtain ⟨hon, h1, h2⟩ := hB2 P hP
        refine ⟨h1, ?_⟩
        rw [Multiset.mem_toFinset, mem_roots', hq]
        exact ⟨hne _ _ h1, (htubeA _ _ hon h1 h2 qA).2 rfl⟩
    · refine finsum_tube_eq_zero x₀ Rts fE (ptsE C σ hsm E) hfE fun P hP h => ?_
      obtain ⟨hon, -, h2⟩ := hB2 P hP
      rw [Multiset.mem_toFinset, mem_roots']
      exact fun hr => hq ((htubeA _ _ hon h h2 q).1 hr.2)
  -- sum the identity over the disc
  have htot := congrArg (fun g : {t : ℂ_[R.p] // ‖t‖ < 1} → ℕ∞ => ∑ᶠ t₀, g t₀) (funext hsum)
  rw [finsum_add_distrib hfinΨ (hfinA.subset (Function.support_mul_subset_right _ _)),
    finsum_add_distrib (hfinX.subset (Function.support_mul_subset_right _ _))
      (hfinE.subset (Function.support_mul_subset_right _ _)),
    ← mul_finsum, ← mul_finsum, ← mul_finsum, hsumA, hsumE,
    ← weierstrass_count' _ hred, ← weierstrass_count' _ hX.2, hX.1] at htot
  -- cancel
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (PowerSeries.map PadicInt.toZMod (tubeNorm (Rf q) xAp Ψ)).order = w :=
    ⟨_, (ENat.natCast_toNat (PowerSeries.order_eq_top.not.2 hred)).symm⟩
  rw [hw] at htot ⊢
  split_ifs at htot with hq
  · have : w + N * d * 1 = N * d * (Rf q).natDegree + N * d := by exact_mod_cast htot
    exact_mod_cast (by omega : w = N * d * (Rf q).natDegree)
  · have : w = N * d * (Rf q).natDegree := by
      simp only [mul_zero, add_zero] at htot; exact_mod_cast htot
    exact_mod_cast this

end Risch.AlgC.M4
