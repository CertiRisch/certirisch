import Risch.GC.C5c.RedL4C3
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedL4C2
import Risch.GC.C6.C5c.RedTors

/-!
# ADR 0065 C5c-4, L4-C (part 3): the tube on `C̄` and `eq_dA_red hR`

C5b's idempotent `ε₀ ∈ Ô` (`tubeA_C`) reduced by `ψ = ζ ∘ toZMod` is a rank-one tube on `C̄` at `Ā = (x̄_A, ā)`
(`tube_red hR`); `taylorCK`'s reduction is its Taylor matrix (`map_taylorSer`), so `leftInvPK` gives L4's rank condition
over `K̄` (`rank_red hR`), and L4 gives `Ē = d·Ā` (`eq_dA_red hR`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Lam

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
  {D' : Curve (Kbar R.p)} [Fact (Irreducible D'.toPolyK)] (B' : OrderBasis (Kbar R.p))

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

lemma LamF_single (i0 : Fin C.n) (g : K[X]) :
    LamF C B (fun i => if i = i0 then g else 0) = algebraMap K[X] (FF C) g * B.elemR C i0 := by
  rw [LamF, Finset.sum_eq_single i0 (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

include hR in
lemma LamK_single (hn : D'.n = C.n) (i0 : Fin C.n) (g : K[X]) :
    LamK C D' B' (fun i => if i = i0 then g else 0) =
      algebraMap (Kbar R.p)[X] (FF D') (redK R g) * B'.elemR D' (Fin.cast hn.symm i0) := by
  have hz : redK R (0 : K[X]) = 0 := redK_zero hR
  rw [LamK, Finset.sum_eq_single i0 (fun b _ hb => by
      split_ifs with h
      · simp only [if_neg hb, hz, map_zero, zero_mul]
      · rfl) (fun h => absurd (Finset.mem_univ _) h), dif_pos (by rw [hn]; exact i0.2), if_pos rfl]
  rfl

include hR in
lemma redK_C' (γ : K) : redK R (Polynomial.C γ) = Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res γ)) := by
  ext k; rw [coeff_redK hR, Polynomial.coeff_C, Polynomial.coeff_C]; split_ifs
  · rfl
  · rw [res_zero hR, map_zero]

end Lam

lemma algebraMap_C_eq {F L : Type*} [Field F] [CommRing L] [Algebra F[X] L] [Algebra F L] [IsScalarTower F F[X] L]
    (c : F) : algebraMap F[X] L (Polynomial.C c) = algebraMap F L c := by
  rw [IsScalarTower.algebraMap_apply F F[X] L, Polynomial.algebraMap_eq]

section Tube

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  {R : DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

lemma normσ_of_pInt (hR : R.Realizes σ) {x : K} (hx : pIntK R x = true) : ‖σ x‖ ≤ 1 := by
  exact (mem_ZS hR).1 ((isInt_iff_Zq hR _).1 hx)

lemma res_eq_cast (hR : R.Realizes σ) {x : K} (hx : pIntK R x = true) : R.res x = R.res x := rfl

lemma sum_cast {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m = n) (f : Fin n → M) :
    ∑ i : Fin m, f (Fin.cast h i) = ∑ i : Fin n, f i :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

/-- **The tube on `C̄`.** -/
theorem tube_red (hR : R.Realizes σ) (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hgood : goodRedCK R C B mc Bi mci δ = true) {mc' mci' : MaxCert (Kbar R.p)}
    (hA' : AC.checkAccept (redCurveK R C) (redBasisK R B) mc' (redBasisK R Bi) mci' δ = true)
    (hm3 : ∀ i j k : ℕ, tp (m3 mc' i j k) = redK R (tp (m3 mc i j k)))
    (hn : (redCurveK R C).n = C.n) (xA : K) (hxA : pIntK R xA = true) (hxAn : ‖σ xA‖ ≤ 1) (a : List K)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (wA : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C))) (hwA : redPlaceK R C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (ε₀ : Risch.GC.C5b.TabAlg (tabZp hA hgood σ hR xA hxAn)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : Risch.GC.C5b.TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxAn ε) :
    TubeAt (redCurveK R C) (redBasisK R B) mc' wA (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA))
      (fun i => algebraMap (ZMod R.p) (Kbar R.p) (R.res (a.getD i 0)))
      (fun i => PowerSeries.map (psiK R.p) (Risch.GC.C5b.TabAlg.coord ε₀ (Fin.cast hn i))) := by
  classical
  have hI := goodRedC_integral hR hgood
  have hxZ : xA ∈ ZS hR := (isInt_iff_Zq hR _).1 hxA
  have h0 := elemR_zero_of_accept hA
  have h0' := elemR_zero_of_accept hA'
  have hpos : 0 < C.n := n_pos_of_acceptF hA
  obtain ⟨hT1, hT2, hT3⟩ := tube_of_check R σ hR hA hgood xA hxAn a ε hε
  have hint0 : IntP hR (0 : K[X]) := by have := IntP_C hR (ZS hR).zero_mem; rwa [map_zero] at this
  have hint1 : IntP hR (1 : K[X]) := by have := IntP_C hR (ZS hR).one_mem; rwa [map_one] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `x̄ − x̄_A ∈ w_A`
    have hw := red_mem_wA hR hA hgood vA wA hwA (u := fun i => if i = ⟨0, hpos⟩ then X else 0)
      (fun i => by split_ifs; exacts [IntP_X hR, hint0]) xA hxZ (fun z hz => by
        have : z = algebraMap K[X] (Risch.GC.K.OC C) (X - Polynomial.C xA) := by
          apply Subtype.ext
          rw [hz, LamF_single, h0, mul_one, ← map_sub]
          exact IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C) _
        rw [this]; exact hvA.1)
    apply hw
    rw [LamK_single hR _ hn, redK_X hR, redK_C' hR, ← res_eq_cast hR hxA]
    rw [show (Fin.cast hn.symm ⟨0, hpos⟩ : Fin (redCurveK R C).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, h0', mul_one,
      ← map_sub]
    exact (IsScalarTower.algebraMap_apply (Kbar R.p)[X] (Risch.GC.K.OC (redCurveK R C)) (FF (redCurveK R C)) _).symm
  · -- `w̄ᵢ − āᵢ ∈ w_A`
    intro i z hz
    have hiZ : a.getD i 0 ∈ ZS hR := (isInt_iff_Zq hR _).1 (ha i)
    have hw := red_mem_wA hR hA hgood vA wA hwA (u := fun j => if j = Fin.cast hn i then 1 else 0)
      (fun j => by split_ifs; exacts [hint1, hint0]) (a.getD i 0) hiZ (fun z hz => by
        apply hvA.2 (Fin.cast hn i) z
        rw [hz, LamF_single, map_one, one_mul, algebraMap_C_eq]; rfl)
    apply hw
    rw [hz, LamK_single hR _ hn, redK_one' hR, map_one, one_mul, redK_C' hR, ← res_eq_cast hR (ha i), algebraMap_C_eq]
    rfl
  · -- idempotent
    intro k
    have h := congrArg (fun u => PowerSeries.map (psiK R.p) (Risch.GC.C5b.TabAlg.coord u (Fin.cast hn k))) hidem
    simp only [Risch.GC.C5b.TabAlg.coord_mul, map_sum, map_mul] at h
    rw [← h, ← sum_cast hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_cast hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [hm3]
    exact (map_psi_shiftZp hR xA hxAn _ (IntP_m3 hR hI.2.2.2.1 i j k)).symm
  · -- nonzero
    by_contra hall
    push_neg at hall
    apply hT2
    refine Risch.GC.C5b.TabAlg.ext fun k => ?_
    rw [← hred, Risch.GC.C5b.TabAlg.coord_map, Risch.GC.C5b.TabAlg.coord_zero]
    have := hall (Fin.cast hn.symm k)
    have h2 : PowerSeries.constantCoeff (PowerSeries.map (psiK R.p) (Risch.GC.C5b.TabAlg.coord ε₀ k)) =
        algebraMap (ZMod R.p) (Kbar R.p) (Risch.AlgC.M4.redPS (p := R.p) (Risch.GC.C5b.TabAlg.coord ε₀ k)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl
    have h3 : algebraMap (ZMod R.p) (Kbar R.p) (Risch.AlgC.M4.redPS (p := R.p) (Risch.GC.C5b.TabAlg.coord ε₀ k)) =
        algebraMap (ZMod R.p) (Kbar R.p) 0 := by rw [← h2, map_zero]; exact this
    exact FaithfulSMul.algebraMap_injective (ZMod R.p) (Kbar R.p) h3
  · -- rank one
    intro i k
    have h := congrArg (fun u => Risch.GC.C5b.TabAlg.coord u (Fin.cast hn k)) (hT3 (Fin.cast hn i))
    simp only [Risch.GC.C5b.TabAlg.coord_mul, Risch.GC.C5b.TabAlg.coord_smul] at h
    rw [Finset.sum_eq_single (Fin.cast hn i) (fun b _ hb => by
      simp only [Risch.GC.C5b.TabAlg.coord_basis, if_neg hb, zero_mul, Finset.sum_const_zero]) (by simp)] at h
    simp only [Risch.GC.C5b.TabAlg.coord_basis, if_pos rfl, one_mul] at h
    have hcc : ∀ j : Fin C.n, PowerSeries.constantCoeff (PowerSeries.map (psiK R.p) (Risch.GC.C5b.TabAlg.coord ε₀ j)) =
        algebraMap (ZMod R.p) (Kbar R.p) (Risch.GC.C5b.TabAlg.coord (Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxAn ε) j) := fun j => by
      rw [← hred, Risch.GC.C5b.TabAlg.coord_map, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl
    simp only [hcc]
    have h' := congrArg (algebraMap (ZMod R.p) (Kbar R.p)) h
    rw [map_sum, map_mul, Fin.coe_cast] at h'
    rw [← h', ← sum_cast hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_comm, tabFib_T R σ hR hA hgood xA hxAn, CPolynomial.eval_toPoly,
      ← eval_redK_res hR (IntP_m3 hR hI.2.2.2.1 _ _ _) hxZ, ← hm3]
    simp only [if_true, one_mul, Fin.coe_cast]

/-- **The rank condition over `K̄`**: the reduction of `taylorCK` is the Taylor matrix of the reduced tube, so
`leftInvPK` gives L4's `hrank`. -/
theorem rank_red (hR : R.Realizes σ) (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hgood : goodRedCK R C B mc Bi mci δ = true) (hn : (redCurveK R C).n = C.n)
    (xA : K) (hxAn : ‖σ xA‖ ≤ 1) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (han : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (ε₀ : Risch.GC.C5b.TabAlg (tabZp hA hgood σ hR xA hxAn)) (hidem : ε₀ * ε₀ = ε₀)
    (hred : Risch.GC.C5b.TabAlg.map (Risch.AlgC.M4.redPS (p := R.p)) ε₀ = Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxAn ε)
    (ι₀ : Risch.GC.C5b.TabAlg (tabZp hA hgood σ hR xA hxAn) →+* PowerSeries ℤ_[R.p]) (hι : ∀ u, u * ε₀ = ι₀ u • ε₀)
    (d : ℕ) (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true) :
    ∀ c : Fin d → Kbar R.p, (∀ ia ∈ Risch.GC.C5b.holoIdxC (redCurveK R C).n δ, ∀ hi : ia.1 < (redCurveK R C).n,
      ∑ k : Fin d, PowerSeries.coeff (k : ℕ)
        ((PowerSeries.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA)) + PowerSeries.X) ^ ia.2 *
          PowerSeries.map (psiK R.p) (Risch.GC.C5b.TabAlg.coord ε₀ (Fin.cast hn ⟨ia.1, hi⟩))) * c k = 0) → c = 0 := by
  classical
  intro c hc
  apply ker_of_leftInvPK_Kbar hR L _ d hL c
  intro j
  have hlen : (taylorCK C.n mc xA a δ d).length = (Risch.GC.C5b.holoIdxC C.n δ).length := by rw [taylorC_eq, List.length_map]
  have hentry : ∀ (j : Fin (taylorCK C.n mc xA a δ d).length) (k : Fin d),
      Risch.GC.K.sgetK (taylorCK C.n mc xA a δ d)[j] k =
        PowerSeries.coeff (k : ℕ) (taylorSerK C.n mc xA a (Risch.GC.C5b.holoIdxC C.n δ)[(Fin.cast hlen j : ℕ)]) := by
    intro j k
    have hrow : ∀ (m : ℕ) (hm : m < (taylorCK C.n mc xA a δ d).length), (taylorCK C.n mc xA a δ d)[m] =
        (List.range d).map fun k => PowerSeries.coeff k (taylorSerK C.n mc xA a ((Risch.GC.C5b.holoIdxC C.n δ)[m]'(hlen ▸ hm))) :=
      fun m hm => by simp only [taylorC_eq, List.getElem_map]
    rw [Risch.GC.K.sgetK, Fin.getElem_fin, hrow, getD_map_range _ _ k.2]
    rfl
  have hres0 : R.res 0 = 0 := by rw [res_eq_σq hR (ZS hR).zero_mem]; exact map_zero _
  simp only [hentry]
  obtain ⟨ia, hia_def⟩ : ∃ ia, ia = (Risch.GC.C5b.holoIdxC C.n δ)[(Fin.cast hlen j : ℕ)] := ⟨_, rfl⟩
  rw [← hia_def]
  have hmem : ia ∈ Risch.GC.C5b.holoIdxC C.n δ := by rw [hia_def]; exact List.getElem_mem _
  have hia : ia.1 < C.n := (mem_holoIdxC hmem).1
  by_cases hex : ∃ W, BranchSpec xA (C := C) (mc := mc) a W
  · have hmt := map_taylorSer R σ hR hA hgood xA hxAn a hPA han hD ε hε ε₀ hidem hred ι₀ hι hex ia hia
    rw [omegaC, dif_pos hia] at hmt
    have hia' : ia.1 < (redCurveK R C).n := by rw [hn]; exact hia
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (hc ia (by rw [hn]; exact hmem) hia')
    congr 1
    set P := (PowerSeries.C (Risch.AlgC.M4.toZp (σ xA)) + PowerSeries.X) ^ ia.2 * Risch.GC.C5b.TabAlg.coord ε₀ ⟨ia.1, hia⟩
    have hσ : σ (PowerSeries.coeff (k : ℕ) (taylorSerK C.n mc xA a ia)) = ((PowerSeries.coeff (k : ℕ) P : ℤ_[R.p]) : ℚ_[R.p]) := by
      rw [← PowerSeries.coeff_map, hmt, PowerSeries.coeff_map]; rfl
    have hle : ‖σ (PowerSeries.coeff (k : ℕ) (taylorSerK C.n mc xA a ia))‖ ≤ 1 := by
      rw [hσ]; exact PadicInt.norm_le_one _
    rw [← hR.res_eq _ hle, show (⟨_, hle⟩ : ℤ_[R.p]) = PowerSeries.coeff (k : ℕ) P from Subtype.ext hσ]
    have hxr : psiK R.p (Risch.AlgC.M4.toZp (σ xA)) = algebraMap (ZMod R.p) (Kbar R.p) (R.res xA) := by
      rw [← hR.res_eq _ hxAn, psiK, RingHom.comp_apply]
      congr 2
      exact Subtype.ext (Risch.AlgC.M4.toZp_coe _ hxAn)
    have hmap : PowerSeries.map (psiK R.p) P = (PowerSeries.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res xA)) +
        PowerSeries.X) ^ ia.2 * PowerSeries.map (psiK R.p) (Risch.GC.C5b.TabAlg.coord ε₀ ⟨ia.1, hia⟩) := by
      simp only [P, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, hxr]
    have hcast : (Fin.cast hn ⟨ia.1, hia'⟩ : Fin C.n) = ⟨ia.1, hia⟩ := rfl
    rw [hcast, ← hmap, PowerSeries.coeff_map]
    rfl
  · have hbr : branchCK C.n mc xA a = 0 := by
      unfold branchCK; split_ifs with h
      · exact absurd h hex
      · rfl
    have h0 : taylorSerK C.n mc xA a ia = 0 := by simp [taylorSerK, hbr]
    simp only [h0, map_zero, hres0, zero_mul, Finset.sum_const_zero]

end Tube

/-- **L4-C (`eq_dA_red hR`)**: on `C̄`, at the reduction `Ā` of a rational place `A` with C5b's tube data, every
`Ē ≥ 0` with `Ē ∼ d·Ā` is `d·Ā`, given `leftInvPK` for `taylorCK` at `d`. -/
theorem eq_dA_red (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgood : goodRedCK R C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (θ : List (Poly K)) (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (wA : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C)))
    (hwA : redPlaceK R C B Bi (.inl vA) = Finsupp.single (.inl wA) 1)
    (d : ℕ) (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
    (E : Risch.GC.K.Divisor (redCurveK R C)) (hE0 : 0 ≤ E) (φ : FF (redCurveK R C))
    (hφ : Risch.GC.K.PrincipalRel (redCurveK R C) E ((d : ℤ) • Finsupp.single (.inl wA) 1) φ) :
    E = (d : ℤ) • Finsupp.single (.inl wA) 1 := by
  obtain ⟨mc', ⟨mci', hA'⟩, hm3⟩ := red_cert hR hgood
  have hn := redCurveK_n R C hgood
  have hxAn := normσ_of_pInt hR hxA
  have han : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => normσ_of_pInt hR (ha i)
  obtain ⟨ε₀, ι₀, -, hidem, hred, -, -, hι, -⟩ := tubeA_C R σ hR hA hgood xA hxAn a han ε θ η hε hsep
  have hT := tube_red hR hA hgood hA' hm3 hn xA hxA hxAn a ha vA hvA wA hwA ε hε ε₀ hidem hred
  exact eq_dA_of_rank hA' wA _ _ _ hT d
    (rank_red hR hA hgood hn xA hxAn a hPA han hD ε hε ε₀ hidem hred ι₀ hι d L hL) E hE0 φ hφ

end Risch.GC.C5c.OverK
