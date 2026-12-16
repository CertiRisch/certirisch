import Risch.GC.C5c.RedL4C2
import Risch.GC.C5c.RedTors

/-!
# ADR 0065 C5c-4, L4-C (part 3): the tube on `C̄` and `eq_dA_red`

C5b's idempotent `ε₀ ∈ Ô` (`tubeA_C`) reduced by `ψ = ζ ∘ toZMod` is a rank-one tube on `C̄` at `Ā = (x̄_A, ā)`
(`tube_red`); `taylorC`'s reduction is its Taylor matrix (`map_taylorSer`), so `leftInvPK` gives L4's rank condition
over `K̄` (`rank_red`), and L4 gives `Ē = d·Ā` (`eq_dA_red`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Lam

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ}
  {D' : Curve (Kbar q)} [Fact (Irreducible D'.toPolyK)] (B' : OrderBasis (Kbar q))

lemma LamF_single (i0 : Fin C.n) (g : ℚ[X]) :
    LamF C B (fun i => if i = i0 then g else 0) = algebraMap ℚ[X] (FF C) g * B.elemR C i0 := by
  rw [LamF, Finset.sum_eq_single i0 (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

lemma LamK_single (hn : D'.n = C.n) (i0 : Fin C.n) (g : ℚ[X]) :
    LamK C D' B' (fun i => if i = i0 then g else 0) =
      algebraMap (Kbar q)[X] (FF D') (redK q g) * B'.elemR D' (Fin.cast hn.symm i0) := by
  have hz : redK q (0 : ℚ[X]) = 0 := by ext k; rw [coeff_redK]; simp
  rw [LamK, Finset.sum_eq_single i0 (fun b _ hb => by
      split_ifs with h
      · simp only [if_neg hb, hz, map_zero, zero_mul]
      · rfl) (fun h => absurd (Finset.mem_univ _) h), dif_pos (by rw [hn]; exact i0.2), if_pos rfl]
  rfl

lemma redK_C' (γ : ℚ) : redK q (Polynomial.C γ) = Polynomial.C (algebraMap (ZMod q) (Kbar q) (γ : ZMod q)) := by
  ext k; rw [coeff_redK, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs <;> simp

end Lam

lemma algebraMap_C_eq {F L : Type*} [Field F] [CommRing L] [Algebra F[X] L] [Algebra F L] [IsScalarTower F F[X] L]
    (c : F) : algebraMap F[X] L (Polynomial.C c) = algebraMap F L c := by
  rw [IsScalarTower.algebraMap_apply F F[X] L, Polynomial.algebraMap_eq]

section Tube

variable {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  {R : DegOnePrime ℚ} [Fact R.p.Prime] {σ : ℚ →+* ℚ_[R.p]}
  [Fact (Irreducible (redCurve R.p C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]

lemma normσ_of_pInt (hR : R.Realizes σ) {x : ℚ} (hx : pIntK R x = true) : ‖σ x‖ ≤ 1 := by
  rw [σ_eq_cast]; exact (norm_le_one_iff_Zq _).2 ((isInt_iff_Zq hR _).1 hx)

lemma res_eq_cast (hR : R.Realizes σ) {x : ℚ} (hx : pIntK R x = true) : R.res x = (x : ZMod R.p) := by
  rw [res_eq_σq hR ((isInt_iff_Zq hR _).1 hx)]; rfl

lemma sum_cast {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m = n) (f : Fin n → M) :
    ∑ i : Fin m, f (Fin.cast h i) = ∑ i : Fin n, f i :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

/-- **The tube on `C̄`.** -/
theorem tube_red (hR : R.Realizes σ) (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hgood : goodRedC R.p C B mc Bi mci δ = true) {mc' mci' : MaxCert (Kbar R.p)}
    (hA' : AC.checkAccept (redCurve R.p C) (redBasis R.p B) mc' (redBasis R.p Bi) mci' δ = true)
    (hm3 : ∀ i j k : ℕ, tp (m3 mc' i j k) = redK R.p (tp (m3 mc i j k)))
    (hn : (redCurve R.p C).n = C.n) (xA : ℚ) (hxA : pIntK R xA = true) (hxAn : ‖σ xA‖ ≤ 1) (a : List ℚ)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (vA : HeightOneSpectrum (K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (wA : HeightOneSpectrum (K.OC (redCurve R.p C))) (hwA : redPlace R.p C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (ε₀ : TabAlg (tabZp hA hgood σ xA hxAn)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = Risch.GC.C5b.ofL R σ hA hgood xA hxAn ε) :
    TubeAt (redCurve R.p C) (redBasis R.p B) mc' wA (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA))
      (fun i => algebraMap (ZMod R.p) (Kbar R.p) (R.res (a.getD i 0)))
      (fun i => PowerSeries.map (psiK R.p) (TabAlg.coord ε₀ (Fin.cast hn i))) := by
  classical
  have hI := goodRedC_integral R.p hgood
  have hxZ : xA ∈ Zq R.p := (isInt_iff_Zq hR _).1 hxA
  have h0 := elemR_zero_of_accept hA
  have h0' := elemR_zero_of_accept hA'
  have hpos : 0 < C.n := n_pos_of_acceptF hA
  obtain ⟨hT1, hT2, hT3⟩ := tube_of_check R σ hR hA hgood xA hxAn a ε hε
  have hint0 : IntP R.p (0 : ℚ[X]) := by have := IntP_C R.p (Zq R.p).zero_mem; rwa [map_zero] at this
  have hint1 : IntP R.p (1 : ℚ[X]) := by have := IntP_C R.p (Zq R.p).one_mem; rwa [map_one] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `x̄ − x̄_A ∈ w_A`
    have hw := red_mem_wA R.p hA hgood vA wA hwA (u := fun i => if i = ⟨0, hpos⟩ then X else 0)
      (fun i => by split_ifs; exacts [IntP_X R.p, hint0]) xA hxZ (fun z hz => by
        have : z = algebraMap ℚ[X] (K.OC C) (X - Polynomial.C xA) := by
          apply Subtype.ext
          rw [hz, LamF_single, h0, mul_one, ← map_sub]
          exact IsScalarTower.algebraMap_apply ℚ[X] (K.OC C) (FF C) _
        rw [this]; exact hvA.1)
    apply hw
    rw [LamK_single R.p _ hn, redK_X, redK_C', ← res_eq_cast hR hxA]
    rw [show (Fin.cast hn.symm ⟨0, hpos⟩ : Fin (redCurve R.p C).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, h0', mul_one,
      ← map_sub]
    exact (IsScalarTower.algebraMap_apply (Kbar R.p)[X] (K.OC (redCurve R.p C)) (FF (redCurve R.p C)) _).symm
  · -- `w̄ᵢ − āᵢ ∈ w_A`
    intro i z hz
    have hiZ : a.getD i 0 ∈ Zq R.p := (isInt_iff_Zq hR _).1 (ha i)
    have hw := red_mem_wA R.p hA hgood vA wA hwA (u := fun j => if j = Fin.cast hn i then 1 else 0)
      (fun j => by split_ifs; exacts [hint1, hint0]) (a.getD i 0) hiZ (fun z hz => by
        apply hvA.2 (Fin.cast hn i) z
        rw [hz, LamF_single, map_one, one_mul, algebraMap_C_eq]; rfl)
    apply hw
    rw [hz, LamK_single R.p _ hn, redK_one', map_one, one_mul, redK_C', ← res_eq_cast hR (ha i), algebraMap_C_eq]
    rfl
  · -- idempotent
    intro k
    have h := congrArg (fun u => PowerSeries.map (psiK R.p) (TabAlg.coord u (Fin.cast hn k))) hidem
    simp only [TabAlg.coord_mul, map_sum, map_mul] at h
    rw [← h, ← sum_cast hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_cast hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [hm3]
    exact (map_psi_shiftZp hR xA hxAn _ (IntP_m3 R.p hI.2.2.2.1 i j k)).symm
  · -- nonzero
    by_contra hall
    push_neg at hall
    apply hT2
    refine TabAlg.ext fun k => ?_
    rw [← hred, TabAlg.coord_map, TabAlg.coord_zero]
    have := hall (Fin.cast hn.symm k)
    have h2 : PowerSeries.constantCoeff (PowerSeries.map (psiK R.p) (TabAlg.coord ε₀ k)) =
        algebraMap (ZMod R.p) (Kbar R.p) (Risch.AlgC.M4.redPS (p := R.p) (TabAlg.coord ε₀ k)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl
    have h3 : algebraMap (ZMod R.p) (Kbar R.p) (Risch.AlgC.M4.redPS (p := R.p) (TabAlg.coord ε₀ k)) =
        algebraMap (ZMod R.p) (Kbar R.p) 0 := by rw [← h2, map_zero]; exact this
    exact FaithfulSMul.algebraMap_injective (ZMod R.p) (Kbar R.p) h3
  · -- rank one
    intro i k
    have h := congrArg (fun u => TabAlg.coord u (Fin.cast hn k)) (hT3 (Fin.cast hn i))
    simp only [TabAlg.coord_mul, TabAlg.coord_smul] at h
    rw [Finset.sum_eq_single (Fin.cast hn i) (fun b _ hb => by
      simp only [TabAlg.coord_basis, if_neg hb, zero_mul, Finset.sum_const_zero]) (by simp)] at h
    simp only [TabAlg.coord_basis, if_pos rfl, one_mul] at h
    have hcc : ∀ j : Fin C.n, PowerSeries.constantCoeff (PowerSeries.map (psiK R.p) (TabAlg.coord ε₀ j)) =
        algebraMap (ZMod R.p) (Kbar R.p) (TabAlg.coord (Risch.GC.C5b.ofL R σ hA hgood xA hxAn ε) j) := fun j => by
      rw [← hred, TabAlg.coord_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl
    simp only [hcc]
    have h' := congrArg (algebraMap (ZMod R.p) (Kbar R.p)) h
    rw [map_sum, map_mul, Fin.coe_cast] at h'
    rw [← h', ← sum_cast hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm, tabFib_T R σ hR hA hgood xA hxAn, CPolynomial.eval_toPoly,
      ← eval_redK_res hR (IntP_m3 R.p hI.2.2.2.1 _ _ _) hxZ, ← hm3]
    simp only [if_true, one_mul, Fin.coe_cast]

/-- **The rank condition over `K̄`**: the reduction of `taylorC` is the Taylor matrix of the reduced tube, so
`leftInvPK` gives L4's `hrank`. -/
theorem rank_red (hR : R.Realizes σ) (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hgood : goodRedC R.p C B mc Bi mci δ = true) (hn : (redCurve R.p C).n = C.n)
    (xA : ℚ) (hxAn : ‖σ xA‖ ≤ 1) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (han : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (ε₀ : TabAlg (tabZp hA hgood σ xA hxAn)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = Risch.GC.C5b.ofL R σ hA hgood xA hxAn ε)
    (ι₀ : TabAlg (tabZp hA hgood σ xA hxAn) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (d : ℕ) (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true) :
    ∀ c : Fin d → Kbar R.p, (∀ ia ∈ holoIdxC (redCurve R.p C).n δ, ∀ hi : ia.1 < (redCurve R.p C).n,
      ∑ k : Fin d, PowerSeries.coeff (k : ℕ)
        ((PowerSeries.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA)) + PowerSeries.X) ^ ia.2 *
          PowerSeries.map (psiK R.p) (TabAlg.coord ε₀ (Fin.cast hn ⟨ia.1, hi⟩))) * c k = 0) → c = 0 := by
  classical
  intro c hc
  apply ker_of_leftInvPK_Kbar hR L _ d hL c
  intro j
  have hlen : (taylorC C.n mc xA a δ d).length = (holoIdxC C.n δ).length := by rw [taylorC_eq, List.length_map]
  have hentry : ∀ (j : Fin (taylorC C.n mc xA a δ d).length) (k : Fin d),
      Risch.GC.K.sgetK (taylorC C.n mc xA a δ d)[j] k =
        PowerSeries.coeff (k : ℕ) (taylorSer C.n mc xA a (holoIdxC C.n δ)[(Fin.cast hlen j : ℕ)]) := by
    intro j k
    have hrow : ∀ (m : ℕ) (hm : m < (taylorC C.n mc xA a δ d).length), (taylorC C.n mc xA a δ d)[m] =
        (List.range d).map fun k => PowerSeries.coeff k (taylorSer C.n mc xA a ((holoIdxC C.n δ)[m]'(hlen ▸ hm))) :=
      fun m hm => by simp only [taylorC_eq, List.getElem_map]
    rw [Risch.GC.K.sgetK, Fin.getElem_fin, hrow, getD_map_range _ _ k.2]
    rfl
  have hres0 : R.res 0 = 0 := by rw [res_eq_σq hR (Zq R.p).zero_mem]; exact map_zero _
  simp only [hentry]
  obtain ⟨ia, hia_def⟩ : ∃ ia, ia = (holoIdxC C.n δ)[(Fin.cast hlen j : ℕ)] := ⟨_, rfl⟩
  rw [← hia_def]
  have hmem : ia ∈ holoIdxC C.n δ := by rw [hia_def]; exact List.getElem_mem _
  have hia : ia.1 < C.n := (mem_holoIdxC hmem).1
  by_cases hex : ∃ W, BranchSpec xA (C := C) (mc := mc) a W
  · have hmt := map_taylorSer R σ hR hA hgood xA hxAn a hPA han hD ε hε ε₀ hidem hred ι₀ hι hex ia hia
    rw [omegaC, dif_pos hia] at hmt
    have hia' : ia.1 < (redCurve R.p C).n := by rw [hn]; exact hia
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (hc ia (by rw [hn]; exact hmem) hia')
    congr 1
    set P := (PowerSeries.C (Risch.AlgC.M4.toZp (σ xA)) + PowerSeries.X) ^ ia.2 * TabAlg.coord ε₀ ⟨ia.1, hia⟩
    have hσ : σ (PowerSeries.coeff (k : ℕ) (taylorSer C.n mc xA a ia)) = ((PowerSeries.coeff (k : ℕ) P : ℤ_[R.p]) : ℚ_[R.p]) := by
      rw [← PowerSeries.coeff_map, hmt, PowerSeries.coeff_map]; rfl
    have hle : ‖σ (PowerSeries.coeff (k : ℕ) (taylorSer C.n mc xA a ia))‖ ≤ 1 := by
      rw [hσ]; exact PadicInt.norm_le_one _
    rw [← hR.res_eq _ hle, show (⟨_, hle⟩ : ℤ_[R.p]) = PowerSeries.coeff (k : ℕ) P from Subtype.ext hσ]
    have hxr : psiK R.p (Risch.AlgC.M4.toZp (σ xA)) = algebraMap (ZMod R.p) (Kbar R.p) (R.res xA) := by
      rw [← hR.res_eq _ hxAn, psiK, RingHom.comp_apply]
      congr 2
      exact Subtype.ext (Risch.AlgC.M4.toZp_coe _ hxAn)
    have hmap : PowerSeries.map (psiK R.p) P = (PowerSeries.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA)) +
        PowerSeries.X) ^ ia.2 * PowerSeries.map (psiK R.p) (TabAlg.coord ε₀ ⟨ia.1, hia⟩) := by
      simp only [P, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, hxr]
    have hcast : (Fin.cast hn ⟨ia.1, hia'⟩ : Fin C.n) = ⟨ia.1, hia⟩ := rfl
    rw [hcast, ← hmap, PowerSeries.coeff_map]
    rfl
  · have hbr : branchC C.n mc xA a = 0 := by
      unfold branchC; split_ifs with h
      · exact absurd h hex
      · rfl
    have h0 : taylorSer C.n mc xA a ia = 0 := by simp [taylorSer, hbr]
    simp only [h0, map_zero, hres0, zero_mul, Finset.sum_const_zero]

end Tube

/-- **L4-C (`eq_dA_red`)**: on `C̄`, at the reduction `Ā` of a rational place `A` with C5b's tube data, every
`Ē ≥ 0` with `Ē ∼ d·Ā` is `d·Ā`, given `leftInvPK` for `taylorC` at `d`. -/
theorem eq_dA_red (C : Curve ℚ) [Fact (Irreducible C.toPolyK)]
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgood : goodRedC R.p C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurve R.p C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (θ : List (Poly ℚ)) (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (wA : HeightOneSpectrum (K.OC (redCurve R.p C)))
    (hwA : redPlace R.p C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    (d : ℕ) (L : List (List ℚ)) (hL : Risch.GC.K.leftInvPK R L (taylorC C.n mc xA a δ d) d = true)
    (E : K.Divisor (redCurve R.p C)) (hE0 : 0 ≤ E) (φ : FF (redCurve R.p C))
    (hφ : K.PrincipalRel (redCurve R.p C) E ((d : ℤ) • Finsupp.single (.inl wA) 1) φ) :
    E = (d : ℤ) • Finsupp.single (.inl wA) 1 := by
  obtain ⟨mc', ⟨mci', hA'⟩, hm3⟩ := red_cert R.p hgood
  have hn := redCurve_n R.p C hgood
  have hxAn := normσ_of_pInt hR hxA
  have han : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => normσ_of_pInt hR (ha i)
  obtain ⟨ε₀, ι₀, -, hidem, hred, -, -, hι, -⟩ := tubeA_C R σ hR hA hgood xA hxAn a han ε θ η hε hsep
  have hT := tube_red hR hA hgood hA' hm3 hn xA hxA hxAn a ha vA hvA wA hwA ε hε ε₀ hidem hred
  exact eq_dA_of_rank hA' wA _ _ _ hT d
    (rank_red hR hA hgood hn xA hxAn a hPA han hD ε hε ε₀ hidem hred ι₀ hι d L hL) E hE0 φ hφ

end Risch.GC.C5c
