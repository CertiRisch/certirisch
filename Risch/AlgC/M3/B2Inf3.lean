import Risch.AlgC.M2.LocalBC
import Risch.AlgC.M2.B2
import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M3.ResDivNF3Supp

/-!
# ADR 0060 stage S5b2: bridge B2 at infinity on K1 (for `torsion_iff_red_a3`)

On K1 the places at infinity of `C` split further over `K`. A checked ℚ witness `x₀` at infinity
(on the chart `C.atInf`) and a `K`-factor `μₖ` of its `μ` give the base-changed witness
`bcAt x₀ μₖ t`; the place of `(C ⊗ K)` at infinity it names lies over the place `x₀` names, with
index 1 (`bc_inf_liesOver`). The proof is milestone 2's `lb_exists_place_bc` on the chart `C.atInf`,
carried to `(C ⊗ K).atInf` along `atInf_baseChange` (`castFF`, `bcMapInf_eq_cast`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 IsDedekindDomain

section Cast

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- Function fields along an equality of curves. -/
noncomputable def castFF {E₁ E₂ : Curve K} (h : E₁ = E₂) [Fact (Irreducible E₁.toPolyK)]
    [Fact (Irreducible E₂.toPolyK)] : FF E₁ →+* FF E₂ := by
  subst h; exact RingHom.id _

lemma castFF_x {E₁ E₂ : Curve K} (h : E₁ = E₂) [Fact (Irreducible E₁.toPolyK)]
    [Fact (Irreducible E₂.toPolyK)] : castFF h (xF E₁) = xF E₂ := by subst h; rfl

lemma castFF_y {E₁ E₂ : Curve K} (h : E₁ = E₂) [Fact (Irreducible E₁.toPolyK)]
    [Fact (Irreducible E₂.toPolyK)] : castFF h (yF E₁) = yF E₂ := by subst h; rfl

lemma basisFacts_congr {E₁ E₂ : Curve K} (h : E₁ = E₂) [Fact (Irreducible E₁.toPolyK)]
    [Fact (Irreducible E₂.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : Risch.GC.K.BasisFacts E₁ B mc) : Risch.GC.K.BasisFacts E₂ B mc := by
  subst h; exact hB

/-- Valuations at the place a witness names, along an equality of curves. -/
lemma val_castFF {W : Type} [Inhabited W] {E₁ E₂ : Curve K} (h : E₁ = E₂) [Fact (Irreducible E₁.toPolyK)]
    [Fact (Irreducible E₂.toPolyK)] (x : Risch.GC.K.PlaceWK K W)
    (v₁ : HeightOneSpectrum (Risch.GC.K.OC E₁)) (v₂ : HeightOneSpectrum (Risch.GC.K.OC E₂))
    (h₁ : Risch.GC.K.PlaceIs E₁ x v₁.asIdeal) (h₂ : Risch.GC.K.PlaceIs E₂ x v₂.asIdeal)
    (huniq : ∀ a : HeightOneSpectrum (Risch.GC.K.OC E₂), Risch.GC.K.PlaceIs E₂ x a.asIdeal → a = v₂)
    (z : FF E₁) : v₂.valuation (FF E₂) (castFF h z) = v₁.valuation (FF E₁) z := by
  subst h
  rw [huniq v₁ h₁]; rfl

end Cast

section Inf

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

lemma bcMapInf_eq_cast (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    [Fact (Irreducible (C.atInf.baseChange K).toPolyK)] :
    bcMapInf K C = (castFF (atInf_baseChange K C).symm).comp (bcMap K C.atInf) := by
  refine ffHom_ext_Q C.atInf _ _ ?_ ?_
  · have h1 := bcMapInf_x K C
    have h2 := bcMap_x K C.atInf
    have h3 := castFF_x (atInf_baseChange K C).symm
    rw [RingHom.comp_apply, h2]
    exact h1.trans h3.symm
  · have h1 := bcMapInf_y K C
    have h2 := bcMap_y K C.atInf
    have h3 := castFF_y (atInf_baseChange K C).symm
    rw [RingHom.comp_apply, h2]
    exact h1.trans h3.symm

/-- **The base change of a witness at infinity names a place over the ℚ place, with index 1.** -/
theorem bc_inf_liesOver (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01i : M1.checkC01 C.atInf (M1.biInf C) (M1.mcInf C) = true)
    (x0 : Risch.GC.K.PlaceWK ℚ W₀) (hx0 : Risch.GC.K.checkPlaceK S₀ C.atInf (M1.biInf C) pX x0 = true)
    (w1 : InfPlace C) (hw1 : Risch.GC.K.PlaceIs C.atInf x0 w1.1.asIdeal)
    (μk : Poly K) (hμk : μk ∈ b2_facs Fs (mapP x0.μ))
    (q : Risch.GC.K.InfPlace (C.baseChange K))
    (hq : Risch.GC.K.PlaceIs (C.baseChange K).atInf (PlaceWK.bcAt S x0 μk pXK) q.1.asIdeal)
    (huniq : ∀ a : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K).atInf),
      Risch.GC.K.PlaceIs (C.baseChange K).atInf (PlaceWK.bcAt S x0 μk pXK) a.asIdeal → a = q.1) :
    LiesOver C K (.inr q) (.inr w1) 1 := by
  haveI : Fact (Irreducible (C.atInf.baseChange K).toPolyK) := by rw [← atInf_baseChange]; infer_instance
  have hmaxK : Risch.GC.K.BasisFacts (C.atInf.baseChange K) (OrderBasis.bc (K := K) (M1.biInf C))
      (MaxCert.bc (M1.mcInf C)) := basisFacts_congr (atInf_baseChange K C) (cb_basisFacts_biInf_of K C hC01i)
  have pc := Risch.GC.K.placeCheck_of hx0
  have hne := b2_mapP_ne_zero (K := K) pc.μlc
  have hlc := b2_facs_lc Fs hne hμk
  have hirr := b2_facs_irr Fs hne hμk
  have hdvd : CPolynomial.toPoly μk ∣ CPolynomial.toPoly (mapP x0.μ) := by
    have := b2_facs_dvd Fs hne hμk; rwa [ebc_toPoly_mapP] at this ⊢
  have hX : (pXK : Poly K) = mapP pXK := by simp [pXK]
  have hroot : nred μk (sevalQ μk 1 pXK [mapP x0.α]).head! = 0 := by
    have := b2_root_mapP hx0 hlc hdvd
    rwa [show (pX : PQ) = pXK from rfl, ← hX] at this
  obtain ⟨Q, hQ, hlo⟩ := lb_exists_place_bc S₀ S C.atInf (M1.biInf C) (M1.mcInf C) hmaxK pX x0 hx0 w1.1 hw1
    μk pXK hlc hirr hdvd (by simp [pXK, CPolynomial.leadingCoeff_toPoly, CPolynomial.X_toPoly])
    (by rw [pXK, CPolynomial.X_toPoly]; exact Polynomial.irreducible_X) hroot
  refine ⟨le_rfl, fun a => ?_⟩
  have h1 := hlo.2 (phiInf C a)
  have hphi := RingHom.congr_fun (phiInf_bcMap K C) a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hphi
  show q.1.valuation _ (Risch.GC.K.phiInf (C.baseChange K) (bcMap K C a)) = _
  rw [hphi, bcMapInf_eq_cast, RingHom.comp_apply,
    val_castFF (atInf_baseChange K C).symm _ Q q.1 hQ hq huniq]
  exact h1

end Inf

/-! ## The finite places (milestone 2's `b2_T`, `b2_e_one` from their `_of` inputs) -/

section Fin

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

open Classical in
theorem b2_T_of (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P : HeightOneSpectrum (OC C))
    (huniqP : ∀ P' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C w P'.asIdeal ↔ P' = P)
    (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (P0 : HeightOneSpectrum (OC C)) (e : ℕ)
    (hlo : LiesOver C K (.inl v) (.inl P0) e) (c : ℤ) :
    ((b2_facs Fs (mapP w.μ)).map fun μk => if Risch.GC.K.PlaceIs (C.baseChange K)
        (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) v.asIdeal then c else 0).sum =
      if Risch.GC.K.PlaceIs C w P0.asIdeal then c else 0 := by
  have hP := (huniqP P).2 rfl
  obtain ⟨ha, hb, hc⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq π w hw P hP
  have hne := b2_mapP_ne_zero (K := K) (Risch.GC.K.placeCheck_of hw).μlc
  by_cases hP0 : P0 = P
  · subst hP0
    rw [if_pos hP]
    obtain ⟨μk0, hm0, hv0⟩ := hb v e hlo
    rw [List.map_congr_left (g := fun μk => if μk0 = μk then c else 0) fun μk hμk => ?_]
    · exact b2_sum_ite_mem _ (b2_facs_nodup Fs hne) μk0 hm0 c
    · by_cases hpl : Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) v.asIdeal
      · rw [if_pos hpl, if_pos (hc μk0 hm0 μk hμk _ hv0 hpl)]
      · rw [if_neg hpl, if_neg]
        rintro rfl; exact hpl hv0
  · rw [if_neg (fun h' => hP0 ((huniqP P0).1 h'))]
    refine b2_sum_eq_zero _ _ fun μk hμk => ?_
    rw [if_neg]
    intro hpl
    obtain ⟨Qh, hlQ, hQ⟩ := ha μk hμk
    have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hpl)
    subst hvQ
    exact hP0 (Sum.inl_injective (liesOver_unique hlo hlQ).1)

theorem b2_e_one_of (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f))
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C (powB C.n) π w = true)
    (P0 : HeightOneSpectrum (OC C)) (hP : Risch.GC.K.PlaceIs C w P0.asIdeal)
    (v : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ)
    (hlo : LiesOver C K (.inl v) (.inl P0) e) : e = 1 := by
  obtain ⟨ha, hb, -⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq π w hw P0 hP
  obtain ⟨μk, hm, hv⟩ := hb v e hlo
  obtain ⟨Qh, hlQ, hQ⟩ := ha μk hm
  have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hv)
  subst hvQ
  exact (liesOver_unique hlo hlQ).2

/-- `b2_H`'s multiplicities, in `plK`'s order. -/
lemma plK_ms (S : IrrCertSystem K W) (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ)
    (πj : Poly K) :
    (b2_H S Fs z πj).map Prod.snd = (plK Fs z πj).map fun a => z.2.getD a.1 0 := by
  unfold b2_H plK
  rw [List.map_flatMap, List.map_flatMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 (z.1.places.zip z.2), List.flatMap_map]
  refine List.flatMap_congr fun pr hpr => ?_
  rw [List.map_map, List.map_map]
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hpr
  have hp : z.2.getD pr.2 0 = pr.1.2 := by
    rw [hx]; simp only [Nat.sub_zero]
    rw [List.getElem_zip, List.getD_eq_getElem]
  refine List.map_congr_left fun μk _ => ?_
  show pr.1.2 = z.2.getD pr.2 0
  rw [hp]

end Fin

/-! ## The assembly (milestone 2's `b2_main` on K1) -/

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- The fibre at infinity over `K`: the base changes of the ℚ witnesses at each `K`-factor of `μ`. -/
noncomputable def b2_infK3 (S : IrrCertSystem K W) (Fs : FactorSystem K) (C : Curve)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) : Risch.GC.K.FibreWK K W :=
  ⟨pXK, (b2_H S Fs z pXK).map Prod.fst, sepFK Fs C.atInf.n (MaxCert.bc (M1.mcInf C)) z pXK⟩

theorem b2_main3 (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : kumSqf C = true) (s' : Risch.GC.K.WSuppK ℚ W₀)
    (hs : Risch.GC.K.SuppFacts S₀ C (powB C.n) (M1.mcPow C) (M1.biInf C) (M1.mcInf C) s')
    (m : Mults) (hm : Risch.GC.K.checkMults s' m = true) (hdeg : degWK s' m = 0)
    (D : Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s' m) :
    ∃ (B : Risch.GC.OrderBasis K) (mc : Risch.GC.MaxCert K)
      (Bi : Risch.GC.OrderBasis K) (mci : Risch.GC.MaxCert K)
      (sK : Risch.GC.K.WSuppK K W) (mK : Mults),
      Risch.GC.K.SuppFacts S (C.baseChange K) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBC K C D) = Risch.GC.K.wdivFun (C.baseChange K) sK mK := by
  classical
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf h
  have hC01 := M1.checkC01_mcPow3 C h
  have hC01i := checkC01_mcInf3 C h
  have hn := two_le_n_of_superF hf
  set Z := s'.fins.zip m.fin with hZdef
  have hcm := hm
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcm
  obtain ⟨⟨hlenF, hlenZ⟩, hlenI⟩ := hcm
  have hZfib : ∀ z ∈ Z, z.1 ∈ s'.fins := fun z hz => (List.of_mem_zip hz).1
  have hZlen : ∀ z ∈ Z, z.2.length = z.1.places.length := fun z hz => by simpa using hlenZ z hz
  have hZchk : ∀ z ∈ Z, Risch.GC.K.checkFibreK S₀ C (powB C.n) z.1 = true := fun z hz =>
    hs.fibs _ (hZfib z hz)
  have hZpi : ∀ z ∈ Z, z.1.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly z.1.π) := fun z hz =>
    b2_fibre_pi (hZchk z hz) (by omega)
  have hZw : ∀ z ∈ Z, ∀ p ∈ z.1.places.zip z.2,
      Risch.GC.K.checkPlaceK S₀ C (powB C.n) z.1.π p.1 = true := fun z hz p hp =>
    (Risch.GC.K.checkFibre_spec (hZchk z hz)).1 p.1 (List.of_mem_zip hp).1
  have hsep : ∀ (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K), ∃ sep : List (List (Poly K)),
      z ∈ Z → πj ∈ b2_facs Fs (mapP z.1.π) →
      Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
        ⟨πj, (b2_H S Fs z πj).map Prod.fst, sep⟩ = true := by
    intro z πj
    by_cases hz : z ∈ Z
    · by_cases hπ : πj ∈ b2_facs Fs (mapP z.1.π)
      · obtain ⟨sep, hsep⟩ := b2_fibre_ok_of hK S₀ S Fs C hC01 hf hsq hs.fin z.1 z.2 (hZlen z hz)
          (hZchk z hz) πj hπ
        exact ⟨sep, fun _ _ => hsep⟩
      · exact ⟨[], fun _ h' => absurd h' hπ⟩
    · exact ⟨[], fun h' => absurd h' hz⟩
  choose sepF hsepF using hsep
  have hreorg := fun t => b2_sum_reorg S Fs sepF Z t (fun z hz =>
    ⟨b2_facs_nodup Fs (b2_mapP_ne_zero (hZpi z hz).1), fun p hp μk hμk =>
      (b2_piOf_facts Fs (hZw z hz p hp) hμk).1⟩)
  -- the fibre at infinity
  set zI : Risch.GC.K.FibreWK ℚ W₀ × List ℤ := (s'.inf, m.inf) with hzI
  have hlenI' : zI.2.length = zI.1.places.length := hlenI
  have hinf : Risch.GC.K.checkFibreK S (C.baseChange K).atInf (OrderBasis.bc (M1.biInf C))
      (b2_infK3 S Fs C zI) = true := by
    haveI : Fact (Irreducible (C.atInf.baseChange K).toPolyK) := by rw [← atInf_baseChange]; infer_instance
    have hBK : Risch.GC.K.BasisFacts (C.atInf.baseChange K) (OrderBasis.bc (K := K) (M1.biInf C))
        (MaxCert.bc (M1.mcInf C)) := basisFacts_congr (atInf_baseChange K C) (cb_basisFacts_biInf_of K C hC01i)
    rw [atInf_baseChange]
    exact sepFK_fibre_named S₀ S Fs C.atInf (by show 1 ≤ C.n; omega) hs.inf hBK zI hlenI' hs.fibInf pXK
      (by rw [hs.piInf]; show pXK ∈ b2_facs Fs (mapP pX); rw [b2_facs_pX]; simp)
      (b2_sum_pX _ _ _ _ hlenI' hs.fibInf hs.piInf)
      (fun w _ => by
        rw [show (pXK : Poly K).natDegree = 1 by
          rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X
            from CPolynomial.X_toPoly, Polynomial.natDegree_X], Nat.mod_one])
  set sK : Risch.GC.K.WSuppK K W := ⟨(b2_G S Fs sepF Z).map Prod.fst, b2_infK3 S Fs C zI⟩ with hsKdef
  set mK : Mults := ⟨(b2_G S Fs sepF Z).map Prod.snd, (b2_H S Fs zI pXK).map Prod.snd⟩ with hmKdef
  have hsK : Risch.GC.K.SuppFacts S (C.baseChange K) (OrderBasis.bc (powB C.n)) (MaxCert.bc (M1.mcPow C))
      (OrderBasis.bc (M1.biInf C)) (MaxCert.bc (M1.mcInf C)) sK :=
    suppFacts_b2_inf S₀ S Fs C hC01 hC01i hf hsq s' hs m hm sepF (fun z hz πj hπ => hsepF z πj hz hπ)
      _ hinf rfl
  have hmK : Risch.GC.K.checkMults sK mK = true := by
    simp only [Risch.GC.K.checkMults, hsKdef, hmKdef, b2_infK3, List.length_map, b2_zip_fst_snd,
      Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_true, true_and]
    intro g hg
    simp only [b2_G, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨z, -, πj, -, rfl⟩ := hg
    simp
  refine ⟨_, _, _, _, sK, mK, hsK, hmK, ?_, ?_⟩
  · have hE : Risch.GC.K.degEK sK mK = Risch.GC.K.degEK s' m := by
      unfold Risch.GC.K.degEK
      simp only [hsKdef, hmKdef, b2_zip_fst_snd]
      rw [← List.map_flatMap, hreorg, ← List.map_flatMap, b2_sum_flatMap]
      congr 1
      refine List.map_congr_left fun z hz => ?_
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have pc := Risch.GC.K.placeCheck_of (hZw z hz p hp)
      exact b2_deg_facs Fs pc.μlc (S₀.sound _ _ pc.μIrr) p.2
    have hI : ((sK.inf.places.zip mK.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum =
        ((s'.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
      simp only [hsKdef, hmKdef, b2_infK3, b2_zip_fst_snd]
      unfold b2_H
      rw [b2_sum_flatMap]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hw := (Risch.GC.K.checkFibre_spec hs.fibInf).1 p.1 (List.of_mem_zip hp).1
      have pc := Risch.GC.K.placeCheck_of hw
      rw [List.filter_eq_self.2 ?_, List.map_map]
      · exact (congrArg List.sum (List.map_congr_left fun μk _ => rfl)).trans
          (b2_deg_facs Fs pc.μlc (S₀.sound _ _ pc.μIrr) p.2)
      · intro μk hμk
        have h1 := (b2_piOf_facts Fs hw hμk).1
        rw [hs.piInf, show (pXK : PQ) = pX from rfl, b2_facs_pX, List.mem_singleton] at h1
        simpa [show zI.1.π = pX from hs.piInf] using h1
    unfold degWK
    rw [hE, hI]
    exact hdeg
  · funext Q
    rcases Q with v | q
    · -- a finite place
      obtain ⟨P0, e, he, -, hval⟩ := exists_under hK C (C.baseChange K) (bcMap K C) (bcMap_algebraMap K C) v
      have hlo : LiesOver C K (.inl v) (.inl P0) e := ⟨he, hval⟩
      rw [divBC_apply, divBCFun_eq C K D hlo]
      have hRHS : Risch.GC.K.wdivFun (C.baseChange K) sK mK (.inl v) = D (.inl P0) := by
        rw [hD]
        simp only [Risch.GC.K.wdivFun, hsKdef, hmKdef, b2_zip_fst_snd]
        rw [hreorg, b2_sum_flatMap]
        congr 1
        refine List.map_congr_left fun z hz => ?_
        congr 1
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (List.of_mem_zip hp).1
        obtain ⟨P, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of C (powB C.n) (M1.mcPow C) hs.fin z.1
          (hZchk z hz) ⟨i, hi⟩
        have huniq' : ∀ P' : HeightOneSpectrum (OC C), Risch.GC.K.PlaceIs C p.1 P'.asIdeal ↔ P' = P := by
          intro P'
          have := huniq P'
          simp only [List.get_eq_getElem, hpi] at this
          exact this
        exact b2_T_of hK S₀ S Fs C hC01 hf hsq z.1.π p.1 (hZw z hz p hp) P huniq' v P0 e hlo p.2
      rw [hRHS]
      by_cases hex : ∃ z ∈ Z, ∃ p ∈ z.1.places.zip z.2, Risch.GC.K.PlaceIs C p.1 P0.asIdeal
      · obtain ⟨z, hz, p, hp, hpl⟩ := hex
        rw [b2_e_one_of hK S₀ S Fs C hC01 hf hsq z.1.π p.1 (hZw z hz p hp) P0 hpl v e hlo]
        simp
      · push Not at hex
        have h0 : D (.inl P0) = 0 := by
          rw [hD]
          simp only [Risch.GC.K.wdivFun]
          refine b2_sum_eq_zero _ _ fun a ha => ?_
          obtain ⟨z, hz, ha'⟩ := List.mem_flatMap.1 ha
          rw [if_neg (hex z hz a ha')]
        rw [h0, mul_zero]
    · -- a place at infinity
      obtain ⟨j, hj, hqj⟩ := Risch.GC.K.inf_listed_of _ hsK q
      rw [Risch.GC.K.wdivFun_inr_of _ hsK hmK j hj q hqj]
      have hpl : sK.inf.places = (plK Fs zI pXK).map fun a =>
          PlaceWK.bcAt S (zI.1.places.getD a.1 default) a.2 pXK := by
        simp only [hsKdef, b2_infK3]; exact plK_ws S Fs zI pXK
      have hjl : j < (plK Fs zI pXK).length := by
        have := hj; rw [hpl, List.length_map] at this; exact this
      obtain ⟨A, hA⟩ : ∃ A, A = (plK Fs zI pXK).getD j (0, 0) := ⟨_, rfl⟩
      obtain ⟨hA1, hA2, -⟩ := mem_plK (getD_mem_of_lt (d := (0, 0)) hjl)
      rw [← hA] at hA1 hA2
      have hplace : sK.inf.places[j] = PlaceWK.bcAt S (zI.1.places.getD A.1 default) A.2 pXK := by
        rw [List.getElem_of_eq hpl, List.getElem_map, hA, List.getD_eq_getElem _ _ hjl]
      have hmult : mK.inf.getD j 0 = m.inf.getD A.1 0 := by
        have h1 : mK.inf = (plK Fs zI pXK).map fun a => zI.2.getD a.1 0 := by
          simp only [hmKdef]; exact plK_ms S Fs zI pXK
        have hj' : j < mK.inf.length := by rw [h1, List.length_map]; exact hjl
        rw [List.getD_eq_getElem _ _ hj', List.getElem_of_eq h1, List.getElem_map, hA,
          List.getD_eq_getElem _ _ hjl]
      have hA1' : A.1 < s'.inf.places.length := hA1
      obtain ⟨w1, -, -, -, huniq1, -⟩ := Risch.GC.K.val_bridge_inf_of C (M1.biInf C) (M1.mcInf C) hs.inf
        s'.inf hs.piInf hs.fibInf ⟨A.1, hA1'⟩
      have hw1' : Risch.GC.K.PlaceIs C.atInf s'.inf.places[A.1] w1.1.asIdeal := (huniq1 w1).2 rfl
      have hw1 : Risch.GC.K.PlaceIs C.atInf (zI.1.places.getD A.1 default) w1.1.asIdeal := by
        show Risch.GC.K.PlaceIs C.atInf (s'.inf.places.getD A.1 default) w1.1.asIdeal
        rw [List.getD_eq_getElem _ _ hA1']; exact hw1'
      have hx0 : Risch.GC.K.checkPlaceK S₀ C.atInf (M1.biInf C) pX (zI.1.places.getD A.1 default) = true := by
        have := (Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (getD_mem_of_lt (d := default) hA1')
        rw [hs.piInf] at this; exact this
      obtain ⟨v, -, -, -, huniqK, -, -⟩ := Risch.GC.K.fibre_place _ _ hsK.inf sK.inf hsK.fibInf ⟨j, hj⟩
      simp only [List.get_eq_getElem] at huniqK
      have hqv : q.1 = v := (huniqK q.1).1 hqj
      have hq : Risch.GC.K.PlaceIs (C.baseChange K).atInf (PlaceWK.bcAt S (zI.1.places.getD A.1 default) A.2 pXK)
          q.1.asIdeal := by rw [← hplace]; exact hqj
      have hlo1 := bc_inf_liesOver S₀ S Fs C hC01i _ hx0 w1 hw1 A.2 hA2 q hq
        (fun a ha => ((huniqK a).1 (by rw [hplace]; exact ha)).trans hqv.symm)
      rw [divBC_apply, divBCFun_eq C K D hlo1, hD, Nat.cast_one, one_mul, hmult]
      exact Risch.GC.K.wdivFun_inr_of _ hs hm A.1 hA1' w1 hw1'

end Main

end Risch.AlgC.M3
