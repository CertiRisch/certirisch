import Risch.AlgC.M2.B3
import Risch.AlgC.M3.Fibre3
import Risch.AlgC.M3.K1Texts3
import Risch.AlgC.M3.ResRoot3
import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M3.BridgeQ3

/-!
# ADR 0060 stage S4: the base change of `redDiv3` (Bridge B3 on the K1 model)

`redDivσ3 σ (C ⊗ K) (mapP f) (divBC D) = redDiv3 C f D` for `kumSqf C` (no `gcd = 1`):
* finite places: milestone 2's `b3_fin_sets` with the K1 lemmas (`fibreOf_places3`, `checkC01_mcPow3`,
  the `_of` forms of `lb_*`), transported to `PtK3`;
* places at infinity (new): the points `.inr u` over `w₀` are the disjoint union of those over the places
  of `C ⊗ K` above `w₀`, each of index `1` (the producer's branch, `over_inr_exists`/`_unique`, and
  `log v(x) = n/g` on both sides).
All point sets are over `𝕂` (characteristic `0`): M3-S13K1 is not applied over the residue field, so
`redEq_baseChange3` needs no `p ∤ n` (§11d's check).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
open IsDedekindDomain

section Fin

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

lemma b3_exists_witness3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    (P : HeightOneSpectrum (OC C)) :
    ∃ (π : PQ) (w : Risch.GC.K.PlaceWK ℚ (IrrCert × Option Risch.NumField.ZCert)),
      Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ C (powB C.n) π w = true ∧
      Risch.GC.K.PlaceIs C w P.asIdeal := by
  obtain ⟨π, hπ, hirr, hlo⟩ := b3_exists_pi C P
  obtain ⟨Pf, -, hexp, -, hcomp⟩ := Risch.AlgC.M1.fibreOf_places3 Risch.AlgC.F2.factorSystemNF C h π hπ hirr
  obtain ⟨i, hi⟩ := hcomp P.asIdeal P.isPrime hlo
  have hcf := Risch.AlgC.M1.checkFibre_fibreOf3 Risch.AlgC.F2.factorSystemNF C h π hπ hirr
  unfold checkFibre at hcf
  simp only [Bool.and_eq_true, List.all_eq_true] at hcf
  have hwc := (hcf.1.1.1 _ (List.get_mem _ i)).1
  rw [fibreOf_π] at hwc
  refine ⟨π, Risch.GC.K.PlaceW.toK ((fibreOf Risch.AlgC.F2.factorSystemNF C π).places.get i), ?_, ?_⟩
  · rw [← Risch.GC.K.checkPlace_toK]; exact hwc
  · rw [Risch.K0.Wrap.placeIs_iff, hi]
    obtain ⟨ε, h1, h2⟩ := hexp i
    exact ⟨ε, h1, h2⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **A finite place, the sets** (`b3_fin`'s content; ADR 0058 part B, B5, reads it for M2-S7Kb).
Every place of the base change over a finite place `P` of `C` has index 1, and the points over `P`
(finitely many) are the disjoint union of the points over the places above it. -/
theorem b3_fin_sets3 (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (P : HeightOneSpectrum (OC C)) :
    (∀ Q e, LiesOver C K Q (.inl P) e → e = 1) ∧
      {pt | OverPl (p := p) C f (.inl P) pt}.Finite ∧
      (∀ pt, pt ∈ {pt | OverPl (p := p) C f (.inl P) pt} ↔
        ∃ Q ∈ (finite_liesOver C K (.inl P)).toFinset,
          pt ∈ {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q pt}) ∧
      (∀ Q₁ ∈ (finite_liesOver C K (.inl P)).toFinset, ∀ Q₂ ∈ (finite_liesOver C K (.inl P)).toFinset,
        ∀ pt, pt ∈ {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q₁ pt} →
          pt ∈ {pt | Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q₂ pt} →
          Q₁ = Q₂) := by
  obtain ⟨π, w, hw, hP⟩ := b3_exists_witness3 C h P
  have hsq0 : Squarefree (CPolynomial.toPoly f) := by
    obtain ⟨f1, hf1, hsq1⟩ := squarefree_of_kumSqf h
    rw [Option.some.inj (hf1.symm.trans hf)] at hsq1; exact hsq1
  have pc0 := Risch.GC.K.placeCheck_of hw
  have hμirr : Irreducible (CPolynomial.toPoly w.μ) := Risch.GC.K.irrQZ.sound _ _ pc0.μIrr
  set μs := (Fs.factor (mapP (K := K) w.μ)).map (·.1) with hμs
  have hprod : CPolynomial.toPoly (mapP (K := K) w.μ) = (μs.map CPolynomial.toPoly).prod :=
    fd_prod (K := K) Fs pc0.μlc hμirr
  have hmi := fd_monic_irr Fs (fd_mapP_ne_zero (K := K) pc0.μlc)
  have hπmi := fd_monic_irr Fs (fd_mapP_ne_zero (K := K) pc0.πlc)
  have hroot0 := fd_root (K := K) Fs Risch.GC.K.irrQZ C (powB C.n) π w hw
  choose! πj hπjmem hπjroot using hroot0
  have hdvd : ∀ μk ∈ μs, CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP (K := K) w.μ) :=
    fun μk hm => hprod ▸ List.dvd_prod (List.mem_map_of_mem hm)
  have hexQ : ∀ μk ∈ μs, ∃ Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
      Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q.asIdeal ∧
      LiesOver C K (.inl Q) (.inl P) 1 := fun μk hm =>
    lb_exists_place_bc_powB_of Risch.GC.K.irrQZ S C (Risch.AlgC.M1.checkC01_mcPow3 C h) π w hw P hP μk (πj μk) (hmi μk hm).1 (hmi μk hm).2
      (hdvd μk hm) (hπmi _ (hπjmem μk hm)).1 (hπmi _ (hπjmem μk hm)).2 (hπjroot μk hm)
  have hne : μs ≠ [] := by
    intro h0
    rw [h0, List.map_nil, List.prod_nil] at hprod
    have h1 := congrArg Polynomial.natDegree hprod
    rw [ebc_toPoly_mapP, Polynomial.natDegree_map, Polynomial.natDegree_one] at h1
    exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hμirr)).ne' h1
  obtain ⟨μ0, hμ0⟩ := List.exists_mem_of_ne_nil μs hne
  have : Nonempty (HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) := ⟨(hexQ μ0 hμ0).choose⟩
  choose! Q hQpl hQlo using hexQ
  have hcomplete : ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
      LiesOver C K (.inl Q') (.inl P) e → ∃ μk ∈ μs, Q' = Q μk := fun Q' e hlo =>
    lb_place_complete_powB_of hK Risch.GC.K.irrQZ S C (Risch.AlgC.M1.checkC01_mcPow3 C h) hf hsq0 π w hw P hP μs hprod πj
      (fun μk hm => (hmi μk hm).1) (fun μk hm => (hmi μk hm).2)
      (fun μk hm => (hπmi _ (hπjmem μk hm)).1) (fun μk hm => (hπmi _ (hπjmem μk hm)).2)
      hπjroot Q hQpl Q' hlo
  -- (a)
  have hinl : ∀ Q' e, LiesOver C K Q' (.inl P) e → ∃ μk ∈ μs, Q' = .inl (Q μk) := by
    intro Q' e hlo
    rcases Q' with v | v
    · obtain ⟨μk, hm, rfl⟩ := hcomplete v e hlo
      exact ⟨μk, hm, rfl⟩
    · exact absurd hlo (b3_inr_not_over_inl C v P e)
  refine ⟨fun Q' e hlo => ?_, ?_⟩
  · obtain ⟨μk, hm, rfl⟩ := hinl Q' e hlo
    exact (liesOver_unique hlo (hQlo μk hm)).2
  -- (b): the points
  obtain ⟨f0, hf0, hsq⟩ := squarefree_of_kumSqf h
  have hff : f0 = f := Option.some.inj (hf0.symm.trans hf)
  subst hff
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have hfQ : Risch.GC.K.superF C = some f0 := hf
  have hfK := cb_superF_bc K C hf
  have hmax := Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (Risch.AlgC.M1.checkC01_mcPow3 C h))
  have hmaxK := cb_basisFacts_powB_of K C (Risch.AlgC.M1.checkC01_mcPow3 C h)
  set τ : K →+* PadicAlgCl p := Risch.G5.K.embσ σ with hτ
  set σ' : ℚ →+* PadicAlgCl p := τ.comp (Rat.castHom K) with hσ'
  have hσa : σ' = Risch.G5.K.embσ (algebraMap ℚ ℚ_[p]) := RingHom.ext_rat _ _
  let mk : PadicAlgCl p → PtK (PadicAlgCl p) := fun θ =>
    some ((CPolynomial.toPoly w.α).eval₂ σ' θ, (CPolynomial.toPoly (lget w.ys 0)).eval₂ σ' θ)
  have hA : ∀ pt, OverPl (p := p) C f0 (.inl P) pt ↔
      ∃ θ, (CPolynomial.toPoly w.μ).eval₂ σ' θ = 0 ∧ pt = mk θ := by
    intro pt
    rw [← Risch.K0.G5C.overPlσ_iff, ← hσa]
    exact Risch.G5.K.overPl_iff_root_ofσ' (S := Risch.GC.K.irrQZ) σ' C f0 hfQ gw hgw (powB C.n)
      (M1.mcPow C) hmax π w pc0 P hP pt
  have hB : ∀ μk ∈ μs, ∀ pt, Risch.G5.K.OverPlσ τ (C.baseChange K) (mapP f0) (.inl (Q μk)) pt ↔
      ∃ θ, (CPolynomial.toPoly μk).eval₂ τ θ = 0 ∧ pt = mk θ := by
    intro μk hm pt
    have hwk := checkPlaceK_bcAt Risch.GC.K.irrQZ S C (powB C.n) π w hw μk (πj μk) (hmi μk hm).1
      (hmi μk hm).2 (hdvd μk hm) (hπmi _ (hπjmem μk hm)).1 (hπmi _ (hπjmem μk hm)).2 (hπjroot μk hm)
    rw [Risch.G5.K.overPl_iff_root_ofσ' (S := S) τ (C.baseChange K) (mapP f0) hfK gwK hgwK
      (OrderBasis.bc (powB C.n)) (MaxCert.bc (M1.mcPow C)) hmaxK (πj μk) (PlaceWK.bcAt S w μk (πj μk))
      (Risch.GC.K.placeCheck_of hwk) (Q μk) (hQpl μk hm) pt]
    show (∃ θ, _ ∧ pt = some ((CPolynomial.toPoly (mapP w.α)).eval₂ τ θ,
      (CPolynomial.toPoly (lget (w.ys.map mapP) 0)).eval₂ τ θ)) ↔ _
    simp only [cbc_lget_map, b3_eval₂_mapP]
    rfl
  have hμroot : ∀ μk ∈ μs, ∀ θ, (CPolynomial.toPoly μk).eval₂ τ θ = 0 →
      (CPolynomial.toPoly w.μ).eval₂ σ' θ = 0 := fun μk hm θ hθ => by
    obtain ⟨g, hg⟩ := hdvd μk hm
    rw [← b3_eval₂_mapP, hg, Polynomial.eval₂_mul, hθ, zero_mul]
  have hFmem : ∀ Q', Q' ∈ (finite_liesOver C K (.inl P)).toFinset ↔ ∃ e, LiesOver C K Q' (.inl P) e :=
    fun Q' => by rw [Set.Finite.mem_toFinset]; rfl
  have hfin : {pt | OverPl (p := p) C f0 (.inl P) pt}.Finite := by
    have hr : {θ : PadicAlgCl p | (CPolynomial.toPoly w.μ).eval₂ σ' θ = 0}.Finite := by
      classical
      refine ((CPolynomial.toPoly w.μ).map σ').roots.toFinset.finite_toSet.subset fun θ hθ => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots_map hμirr.ne_zero).2 hθ
    refine (hr.image mk).subset fun pt hpt => ?_
    obtain ⟨θ, hθ, rfl⟩ := (hA pt).1 hpt
    exact ⟨θ, hθ, rfl⟩
  refine ⟨hfin, fun pt => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    constructor
    · intro hpt
      obtain ⟨θ, hθ, rfl⟩ := (hA pt).1 hpt
      have hθK : ((μs.map CPolynomial.toPoly).prod).eval₂ τ θ = 0 := by
        rw [← hprod, b3_eval₂_mapP]; exact hθ
      obtain ⟨μk, hm, hθμ⟩ := b3_root_factor τ μs θ hθK
      exact ⟨.inl (Q μk), (hFmem _).2 ⟨1, hQlo μk hm⟩, (hB μk hm _).2 ⟨θ, hθμ, rfl⟩⟩
    · rintro ⟨Q', hQ', hpt⟩
      obtain ⟨e, hlo⟩ := (hFmem Q').1 hQ'
      obtain ⟨μk, hm, rfl⟩ := hinl Q' e hlo
      obtain ⟨θ, hθ, rfl⟩ := (hB μk hm _).1 hpt
      exact (hA _).2 ⟨θ, hμroot μk hm θ hθ, rfl⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ pt h₁ h₂
    obtain ⟨e₁, hlo₁⟩ := (hFmem Q₁).1 hQ₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem Q₂).1 hQ₂
    obtain ⟨μ₁, hm₁, rfl⟩ := hinl Q₁ e₁ hlo₁
    obtain ⟨μ₂, hm₂, rfl⟩ := hinl Q₂ e₂ hlo₂
    obtain ⟨θ, -, rfl⟩ := (hB μ₁ hm₁ _).1 h₁
    rw [pt_place_unique (C.baseChange K) (mapP f0) hfK gwK hgwK τ (Q μ₁) (Q μ₂) _ _ h₁ h₂]


end Fin

section Inf

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `R` of the producer commutes with a field map. -/
lemma infDatumK1_R_map {L M : Type*} [Field L] [Field M] (φ : L →+* M) (n : ℕ) (G : Polynomial L) :
    (infDatumK1 n (G.map φ)).R = (infDatumK1 n G).R.map φ := by
  show Polynomial.X ^ Nat.gcd n (G.map φ).natDegree - Polynomial.C (G.map φ).leadingCoeff =
    (Polynomial.X ^ Nat.gcd n G.natDegree - Polynomial.C G.leadingCoeff).map φ
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.natDegree_map_eq_of_injective φ.injective, Polynomial.leadingCoeff_map_of_injective φ.injective]

variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- `z₀` commutes with the base change. -/
lemma bcMap_z0 (f : PQ) : bcMap K C (z0F C f) = z0FK (C.baseChange K) (mapP (K := K) f) := by
  rw [z0F, z0FK, map_div₀, map_pow, map_pow, bcMap_x, bcMap_y, natDegree_mapRingHom]; rfl

lemma bcMap_aeval_z0 (f : PQ) (P : Polynomial ℚ) :
    bcMap K C (Polynomial.aeval (z0F C f) P) =
      Polynomial.aeval (z0FK (C.baseChange K) (mapP (K := K) f)) (P.map (Rat.castHom K)) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, bcMap_z0]
  congr 1
  exact RingHom.ext_rat _ _

set_option synthInstance.maxHeartbeats 200000 in
/-- **The places at infinity** (K1): every place of `C ⊗ K` over an infinite place `w₀` of `C` has index
`1`, and the points over `w₀` are the disjoint union of the points over the places above it. -/
theorem b3_inf3 (hK : Algebra.IsAlgebraic ℚ K) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (w0 : InfPlace C) :
    (∀ Q e, LiesOver C K Q (.inr w0) e → e = 1) ∧
      ptsRed3 (p := p) C f (.inr w0) =
        ∑ Q ∈ (finite_liesOver C K (.inr w0)).toFinset, ptsRedσ3 σ (C.baseChange K) (mapP f) Q := by
  classical
  obtain ⟨f1, hf1, hsq⟩ := squarefree_of_kumSqf h
  have hff : f1 = f := Option.some.inj (hf1.symm.trans hf)
  subst hff
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨gwK, hgwK⟩ := lb_goodW K gw hgw
  have hfQ : Risch.GC.K.superF C = some f1 := hf
  have hfK := cb_superF_bc K C hf
  have hf0 : f1 ≠ 0 := by
    rintro rfl
    rw [mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  have hf0K : mapP (K := K) f1 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgwK
    exact zero_ne_one hgwK
  set τ : K →+* PadicAlgCl p := Risch.G5.K.embσ σ with hτ
  set τ0 : ℚ →+* PadicAlgCl p := Risch.G5.K.embσ (algebraMap ℚ ℚ_[p]) with hτ0
  have hcast : τ.comp (Rat.castHom K) = algebraMap ℚ (PadicAlgCl p) := RingHom.ext_rat _ _
  have hn : (C.baseChange K).n = C.n := rfl
  -- `R` on the two sides
  have hRK : ((infDatumK1 C.n (CPolynomial.toPoly (mapP (K := K) f1))).R.map τ) =
      (infDatumK1 C.n (toKK (p := p) (CPolynomial.toPoly f1))).R := by
    rw [ebc_toPoly_mapP, infDatumK1_R_map, Polynomial.map_map, hcast, toKK, infDatumK1_R_map]
  -- a point over a place above `w'` lies over `w'`
  have hdown : ∀ (q : Risch.GC.K.InfPlace (C.baseChange K)) (w' : InfPlace C) (e : ℕ) (u : PadicAlgCl p),
      LiesOver C K (.inr q) (.inr w') e → OverPlσ3 τ (C.baseChange K) (mapP f1) (.inr q) (.inr u) →
        OverPl3 (p := p) C f1 (.inr w') (.inr u) := by
    intro q w' e u hlo hq
    refine ⟨?_, fun P hP => ?_⟩
    · show (infDatumK1 C.n (toKK (p := p) (CPolynomial.toPoly f1))).R.IsRoot u
      rw [← hRK]; exact hq.1
    have h1 := hlo.2 (Polynomial.aeval (z0F C f1) P)
    rw [bcMap_aeval_z0] at h1
    have hlt : Risch.GC.K.Place.val (C.baseChange K) (.inr q)
        (Polynomial.aeval (z0FK (C.baseChange K) (mapP (K := K) f1)) (P.map (Rat.castHom K))) < 1 := by
      rw [h1]; exact pow_lt_one₀ zero_le hP (by have := hlo.1; omega)
    have := hq.2 _ hlt
    rw [Polynomial.eval₂_map, hcast] at this
    rw [Polynomial.eval_map]; exact this
  -- uniqueness on `C`
  have huniqQ : ∀ (w₁ w₂ : InfPlace C) (u : PadicAlgCl p), OverPl3 (p := p) C f1 (.inr w₁) (.inr u) →
      OverPl3 (p := p) C f1 (.inr w₂) (.inr u) → w₁ = w₂ := fun w₁ w₂ u h₁ h₂ =>
    over_inr_unique hfQ hf0 τ0 u w₁ w₂ ((overPlσ3_iff C f1 (.inr w₁) (.inr u)).2 h₁)
      ((overPlσ3_iff C f1 (.inr w₂) (.inr u)).2 h₂)
  have hFmem : ∀ Q', Q' ∈ (finite_liesOver C K (.inr w0)).toFinset ↔ ∃ e, LiesOver C K Q' (.inr w0) e :=
    fun Q' => by rw [Set.Finite.mem_toFinset]; rfl
  have hinr : ∀ Q' e, LiesOver C K Q' (.inr w0) e → ∃ q, Q' = .inr q := by
    intro Q' e hlo
    rcases Q' with v | q
    · exact absurd hlo (b3_inl_not_over_inr C v w0 e)
    · exact ⟨q, rfl⟩
  -- (a) index `1`
  have hidx : ∀ Q e, LiesOver C K Q (.inr w0) e → e = 1 := by
    intro Q e hlo
    obtain ⟨q, rfl⟩ := hinr Q e hlo
    obtain ⟨u, hu⟩ := exists_over_inr τ hfK q
    have hl1 := log_val_x_of_over hfK hf0K τ u q hu
    have hl0 := log_val_x_of_over hfQ hf0 τ0 u w0
      ((overPlσ3_iff C f1 (.inr w0) (.inr u)).2 (hdown q w0 e u hlo hu))
    have hx := hlo.2 (xF C)
    rw [bcMap_x, ← Risch.K0.Wrap.placeVal_eq] at hx
    rw [hx, WithZero.log_pow] at hl1
    erw [hl0] at hl1
    rw [natDegree_mapRingHom, hn] at hl1
    obtain ⟨-, -, -, -, he, -, -, -⟩ := infK_arith hfQ
    have he' : (0 : ℤ) < ((C.n / Nat.gcd C.n f1.natDegree : ℕ) : ℤ) := by exact_mod_cast he
    have : ((e : ℤ) - 1) * ((C.n / Nat.gcd C.n f1.natDegree : ℕ) : ℤ) = 0 := by
      rw [sub_mul, one_mul, ← nsmul_eq_mul, hl1, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · omega
    · omega
  refine ⟨hidx, ?_⟩
  -- (b) the points
  set A : Set (PtK3 (PadicAlgCl p)) := {pt | OverPl3 (p := p) C f1 (.inr w0) pt}
  set B : Risch.GC.K.Place (C.baseChange K) → Set (PtK3 (PadicAlgCl p)) :=
    fun Q => {pt | OverPlσ3 τ (C.baseChange K) (mapP f1) Q pt}
  have hR0 : (infDatumK1 C.n (toKK (p := p) (CPolynomial.toPoly f1))).R ≠ 0 := by
    obtain ⟨hg, -⟩ := infK_arith hfQ
    show Polynomial.X ^ _ - Polynomial.C _ ≠ 0
    rw [toKK, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (PadicAlgCl p)).injective,
      ← CPolynomial.natDegree_toPoly]
    exact Polynomial.X_pow_sub_C_ne_zero hg _
  have hfin : A.Finite := by
    refine ((((infDatumK1 C.n (toKK (p := p) (CPolynomial.toPoly f1))).R.roots.toFinset).image
      (Sum.inr : PadicAlgCl p → PtK3 (PadicAlgCl p))).finite_toSet.subset fun pt hpt => ?_)
    rcases pt with x | u
    · exact absurd hpt (by simp [A, OverPl3])
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
      exact ⟨u, (Polynomial.mem_roots hR0).2 hpt.1, rfl⟩
  have hcov : ∀ pt, pt ∈ A ↔ ∃ Q ∈ (finite_liesOver C K (.inr w0)).toFinset, pt ∈ B Q := by
    intro pt
    constructor
    · intro hpt
      rcases pt with x | u
      · exact absurd hpt (by simp [A, OverPl3])
      have hRu : ((infDatumK1 C.n (CPolynomial.toPoly (mapP (K := K) f1))).R.map τ).IsRoot u := by
        rw [hRK]; exact hpt.1
      obtain ⟨q, hq⟩ := over_inr_exists hfK hf0K τ u hRu
      obtain ⟨P', e, he, hval⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C) (.inr q)
      have hlo : LiesOver C K (.inr q) P' e := ⟨he, hval⟩
      rcases P' with v | w'
      · exact absurd hlo (b3_inr_not_over_inl C q v e)
      have hw' : w' = w0 := huniqQ w' w0 u (hdown q w' e u hlo hq) hpt
      subst hw'
      exact ⟨.inr q, (hFmem _).2 ⟨e, hlo⟩, hq⟩
    · rintro ⟨Q, hQ, hpt⟩
      obtain ⟨e, hlo⟩ := (hFmem Q).1 hQ
      obtain ⟨q, rfl⟩ := hinr Q e hlo
      rcases pt with x | u
      · exact absurd hpt (by simp [B, OverPlσ3])
      · exact hdown q w0 e u hlo hpt
  have hdisj : ∀ Q₁ ∈ (finite_liesOver C K (.inr w0)).toFinset, ∀ Q₂ ∈ (finite_liesOver C K (.inr w0)).toFinset,
      ∀ pt, pt ∈ B Q₁ → pt ∈ B Q₂ → Q₁ = Q₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ pt h₁ h₂
    obtain ⟨e₁, hlo₁⟩ := (hFmem Q₁).1 hQ₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem Q₂).1 hQ₂
    obtain ⟨q₁, rfl⟩ := hinr Q₁ e₁ hlo₁
    obtain ⟨q₂, rfl⟩ := hinr Q₂ e₂ hlo₂
    rcases pt with x | u
    · exact absurd h₁ (by simp [B, OverPlσ3])
    · rw [over_inr_unique hfK hf0K τ u q₁ q₂ h₁ h₂]
  unfold ptsRed3
  simp only [ptsRedσ3, natDegree_mapRingHom, hn]
  exact b3_sum_partition _ _ _ _ hfin hcov hdisj

end Inf

section Key

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

local notation "WQ" => (IrrCert × Option Risch.NumField.ZCert)

set_option synthInstance.maxHeartbeats 200000 in
/-- **A finite place** on `PtK3` (from `b3_fin_sets3`). -/
theorem b3_fin3 (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (P : HeightOneSpectrum (OC C)) :
    (∀ Q e, LiesOver C K Q (.inl P) e → e = 1) ∧
      ptsRed3 (p := p) C f (.inl P) =
        ∑ Q ∈ (finite_liesOver C K (.inl P)).toFinset, ptsRedσ3 σ (C.baseChange K) (mapP f) Q := by
  classical
  obtain ⟨h1, hfin, hcov, hdisj⟩ := b3_fin_sets3 hK S Fs C h f hf σ P
  refine ⟨h1, ?_⟩
  have hFmem : ∀ Q', Q' ∈ (finite_liesOver C K (.inl P)).toFinset ↔ ∃ e, LiesOver C K Q' (.inl P) e :=
    fun Q' => by rw [Set.Finite.mem_toFinset]; rfl
  have hσx : ∀ (Q : Risch.GC.K.Place (C.baseChange K)) (x : PadicAlgCl p × PadicAlgCl p),
      OverPlσ3 (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q (.inl x) ↔
        Risch.G5.K.OverPlσ (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q (some x) := by
    rintro (q | q) ⟨ξ, η⟩
    · exact Iff.rfl
    · simp [OverPlσ3, Risch.G5.K.OverPlσ]
  have hσu : ∀ Q ∈ (finite_liesOver C K (.inl P)).toFinset, ∀ u : PadicAlgCl p,
      ¬ OverPlσ3 (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q (.inr u) := by
    intro Q hQ u hu
    obtain ⟨e, hlo⟩ := (hFmem Q).1 hQ
    rcases Q with q | q
    · simp [OverPlσ3] at hu
    · exact b3_inr_not_over_inl C q P e hlo
  have hfin3 : {pt : PtK3 (PadicAlgCl p) | OverPl3 (p := p) C f (.inl P) pt}.Finite := by
    have hA : {x : PadicAlgCl p × PadicAlgCl p | OverPl (p := p) C f (.inl P) (some x)}.Finite :=
      hfin.preimage (Option.some_injective _).injOn
    refine (hA.image Sum.inl).subset fun pt hpt => ?_
    rcases pt with x | u
    · exact ⟨x, hpt, rfl⟩
    · exact absurd hpt (by simp [OverPl3])
  have hcov3 : ∀ pt, pt ∈ {pt : PtK3 (PadicAlgCl p) | OverPl3 (p := p) C f (.inl P) pt} ↔
      ∃ Q ∈ (finite_liesOver C K (.inl P)).toFinset,
        pt ∈ {pt | OverPlσ3 (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q pt} := by
    rintro (x | u)
    · simp only [Set.mem_ofPred_eq, hσx]
      exact hcov (some x)
    · constructor
      · intro hpt; exact absurd hpt (by simp [OverPl3])
      · rintro ⟨Q, hQ, hpt⟩; exact absurd hpt (hσu Q hQ u)
  have hdisj3 : ∀ Q₁ ∈ (finite_liesOver C K (.inl P)).toFinset, ∀ Q₂ ∈ (finite_liesOver C K (.inl P)).toFinset,
      ∀ pt, pt ∈ {pt : PtK3 (PadicAlgCl p) | OverPlσ3 (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q₁ pt} →
        pt ∈ {pt | OverPlσ3 (Risch.G5.K.embσ σ) (C.baseChange K) (mapP f) Q₂ pt} → Q₁ = Q₂ := by
    rintro Q₁ hQ₁ Q₂ hQ₂ (x | u) h₁ h₂
    · exact hdisj Q₁ hQ₁ Q₂ hQ₂ (some x) ((hσx Q₁ x).1 h₁) ((hσx Q₂ x).1 h₂)
    · exact absurd h₁ (hσu Q₁ hQ₁ u)
  unfold ptsRed3
  simp only [ptsRedσ3, natDegree_mapRingHom, show (C.baseChange K).n = C.n from rfl]
  exact b3_sum_partition _ _ _ _ hfin3 hcov3 hdisj3

/-- **The key identity (★★) on the K1 model.** The reduction of `divBC D` through `σ` is the reduction
of `D`. -/
theorem b3_redDivσ3_divBC (hK : Algebra.IsAlgebraic ℚ K) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    [Fact (Irreducible (C.baseChange K).toPolyK)] (f : PQ) (hf : superF C = some f)
    {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (D : Divisor C) :
    redDivσ3 σ (C.baseChange K) (mapP f) (divBC K C D) = redDiv3 (p := p) C f D := by
  classical
  have hpl : ∀ P : Place C, (∀ Q e, LiesOver C K Q P e → e = 1) ∧
      ptsRed3 (p := p) C f P = ∑ Q ∈ (finite_liesOver C K P).toFinset,
        ptsRedσ3 σ (C.baseChange K) (mapP f) Q := by
    rintro (P | w0)
    · exact b3_fin3 hK S Fs C h f hf σ P
    · exact b3_inf3 C hK h f hf σ w0
  set F : Place C → Finset (Risch.GC.K.Place (C.baseChange K)) :=
    fun P => (finite_liesOver C K P).toFinset with hF
  have hFmem : ∀ P Q, Q ∈ F P ↔ ∃ e, LiesOver C K Q P e := fun P Q => by
    rw [hF, Set.Finite.mem_toFinset]; rfl
  have hsub : (divBC K C D).support ⊆ D.support.biUnion F := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, divBC_apply] at hQ
    by_cases hex : ∃ P e, LiesOver C K Q P e
    · obtain ⟨P, e, hlo⟩ := hex
      rw [divBCFun_eq C K D hlo] at hQ
      exact Finset.mem_biUnion.2 ⟨P, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hQ),
        (hFmem P Q).2 ⟨e, hlo⟩⟩
    · exfalso; apply hQ
      unfold divBCFun
      rw [dite_eq_right_of_eq_false (eq_false hex)]
  have hdisj : (D.support : Set (Place C)).PairwiseDisjoint F := by
    intro P₁ _ P₂ _ hne
    refine Finset.disjoint_left.2 fun Q h₁ h₂ => hne ?_
    obtain ⟨e₁, hlo₁⟩ := (hFmem P₁ Q).1 h₁
    obtain ⟨e₂, hlo₂⟩ := (hFmem P₂ Q).1 h₂
    exact (liesOver_unique hlo₁ hlo₂).1
  unfold redDivσ3 redDiv3
  rw [Finsupp.sum_of_support_subset _ hsub
    (fun v m => m • ptsRedσ3 σ (C.baseChange K) (mapP f) v) (fun _ _ => zero_smul _ _),
    Finset.sum_biUnion hdisj]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun P _ => ?_
  show _ = D P • ptsRed3 (p := p) C f P
  rw [(hpl P).2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨e, hlo⟩ := (hFmem P Q).1 hQ
  rw [divBC_apply, divBCFun_eq C K D hlo, (hpl P).1 Q e hlo, Nat.cast_one, one_mul]

end Key

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open IsDedekindDomain
open Risch.AlgC.M3
set_option quotPrecheck false in
local notation "WQ" => (IrrCert × Option Risch.NumField.ZCert)
/-- **M3-K1-redEq_baseChange (`redEq_baseChange`; source: Bridge B3 [new; the reduction equation over 'K']).** Generated K1 text (ADR 0060 part 2). -/
theorem redEq_baseChange3 (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true)
    [Fact (Irreducible (C.baseChange (Risch.NumField.NF P)).toPolyK)] (f : PQ)
    (hf : superF C = some f) {p : ℕ} [Fact p.Prime] (σ : Risch.NumField.NF P →+* ℚ_[p])
    (D : Divisor C) (N : ℕ)
    (hred : Risch.AlgC.M3.LinEqK3 C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • Risch.AlgC.M3.redDiv3 (p := p) C f D) 0) :
    Risch.AlgC.M3.LinEqK3 (C.baseChange (Risch.NumField.NF P)).n
      (Risch.G5.K.redPolyσ σ (CPolynomial.toPoly (CPolynomial.mapRingHom (Rat.castHom _) f)))
      (N • Risch.AlgC.M3.redDivσ3 σ (C.baseChange (Risch.NumField.NF P))
        (CPolynomial.mapRingHom (Rat.castHom _) f) (divBC (Risch.NumField.NF P) C D)) 0 := by
  have hkey := Risch.AlgC.M3.b3_redDivσ3_divBC Risch.NumField.NF.isAlgebraic (W := Unit)
    (Risch.AlgC.F2.irrCertNF P) (Risch.AlgC.F2.factorSystemNF P) C h f hf σ D
  rw [show CPolynomial.mapRingHom (Rat.castHom (Risch.NumField.NF P)) f = mapP f from rfl, hkey,
    b3_redPolyσ_mapP]
  exact hred
end Risch.AlgC.M2
end

