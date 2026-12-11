import Risch.AlgC.M4.P7.RunP
import Risch.AlgC.M4.P7.DescCoreP
import Risch.AlgC.M4.P7.TorsionP
import Risch.AlgC.M4.P7.TorsExtP
import Risch.AlgC.M4.P7.LiftDegP

/-!
# ADR 0062 P7: the run's prime facts (internal)

* `redPolyσ_fibre`: the reduction of the fibre `F(x_A, Y)` is the fibre of the reduced curve at `x̄_A`
  (`p`-integral data).
* `hdet_of_tests`: `primeTestsP`'s `det M_g` row as P7-S1's `hdet`.
* `primeRatP_spec`: at `primeRatP`'s prime, `RedHypP` holds and P7-S1's torsion transfer applies (over `ℚ` at a
  rational base point, or through `torsion_iff_red_ext` over `NF(φ)`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2
  Risch.NumField Risch.AlgC.M4.P6

section Fibre

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime]

/-- **The fibre's reduction is the reduced curve's fibre.** -/
lemma redPolyσ_fibre (σ : K →+* ℚ_[p]) (C : Curve K) (xA : K)
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hx : ‖σ xA‖ ≤ 1) :
    redPolyσ σ (fibre C xA) = (redBivσ σ C.toPoly).map (evalRingHom (Risch.JacK.rd (embσ σ xA))) := by
  ext k
  rw [coeff_map, coeff_redBivσ', coe_evalRingHom, redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map, fibre,
    coeff_map, coe_evalRingHom, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
  have hG : Risch.JacK.IntPoly (((C.toPoly.coeff k)).map (embσ σ)) := fun j => by
    rw [coeff_map, Risch.G5.K.norm_embσ]; exact hint k j
  have hx' : ‖embσ σ xA‖ ≤ 1 := by rw [Risch.G5.K.norm_embσ]; exact hx
  rw [Risch.JacK.rd_eval hG hx', redPolyσ, toKKσ]

end Fibre

section Tests

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `primeTestsP`'s `det M_g` row, as P7-S1's `hdet`. -/
lemma hdet_of_tests (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) (xA yA : K)
    (hA : evalAt C.toPoly xA yA = 0) (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0)
    (h : primeTestsP R C s xA yA = true) :
    pUnitK R (detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true := by
  simp only [primeTestsP, Bool.and_eq_true] at h
  have hb := h.2
  simp only [baseTestP, Bool.and_eq_true] at hb
  rw [← taylorPK_eq C xA yA hA hfy]
  exact hb.1.2

end Tests

section Spec

variable {W : Type} [Inhabited W]

/-- The torsion transfer at a prime `R` over `ℚ` (P7-S1's conclusion, as the run uses it). -/
def TorsTransfer (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (R : DegOnePrime ℚ) [Fact R.p.Prime] : Prop :=
  ∀ D : Risch.GC.K.Divisor C, degP C D = 0 → ∀ N : ℕ, 1 ≤ N →
    LinEqP C.n (redBivσ (algebraMap ℚ ℚ_[R.p]) C.toPoly) (N • redDivσP (algebraMap ℚ ℚ_[R.p]) C D) 0 →
    ((∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a)

/-- The run's prime is good: prime, `RedHypP` for the support, P7-S1's torsion transfer. -/
def GoodPrime (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)]
    (R : DegOnePrime ℚ) : Prop :=
  ∃ hp : R.p.Prime,
    letI : Fact R.p.Prime := ⟨hp⟩
    R.Realizes (algebraMap ℚ ℚ_[R.p]) ∧ RedHypP R (algebraMap ℚ ℚ_[R.p]) inp.C (supportP F S inp 0) ∧
      TorsTransfer inp.C R

/-- **At a rational base point.** -/
theorem primeQpt_spec (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (x₀ y₀ : ℚ) (hpt : ptTestQ inp.C x₀ y₀ = true)
    (hex : ∃ B, primeTestsP (degOnePrimeQ.find B 1) inp.C (supportP F S inp 0) x₀ y₀ = true) :
    GoodPrime F S inp (primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex) := by
  have hp : (primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex).p.Prime := degOnePrimeQ.prime _ 1
  refine ⟨hp, ?_⟩
  letI : Fact (primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex).p.Prime := ⟨hp⟩
  have hR : (primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex).Realizes
      (algebraMap ℚ ℚ_[(primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex).p]) :=
    @Risch.K0.G5C.realizes_alg _ ⟨hp⟩
  obtain ⟨hA, hsep, hfy, -⟩ := ptTestQ_sound inp.C x₀ y₀ hpt
  obtain ⟨hCs, hsq, hsm⟩ := hC
  have hpass := primeP_passes degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex
  obtain ⟨hRH, ⟨hp2, hint, hgood, hxA, hyA, hchart, -⟩, hfib⟩ :=
    primeTests_sound _ hR inp.C hCs hsq (supportP F S inp 0) x₀ y₀ hA hpass
  have hint' : ∀ i j, ‖algebraMap ℚ ℚ_[(primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀ hex).p]
      ((inp.C.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)
  have hx' := (hR.isInt_iff _).1 hxA
  refine ⟨hR, hRH, fun D hdD N hN hred => torsion_iff_red_P_div inp.C hCs hsq hsm _ _ hR hp2 hint hgood hRH.topSep
    x₀ y₀ hA hxA hyA hsep hchart (hdet_of_tests _ inp.C _ x₀ y₀ hA hfy hpass) ?_ D hdD N hN hred⟩
  rw [← redPolyσ_fibre _ inp.C x₀ hint' hx']
  exact hfib

/-- **Over the extension `NF(φ)`.** -/
theorem primeExt_spec (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (h1 : ¬(baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1) :
    haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
    GoodPrime F S inp (Risch.K0.G5C.Rp (primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC)
      (primeExt_exists F S inp hC h1)).p) := by
  haveI hPf := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
  have hp : (primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)).p.Prime :=
    (degOnePrimeNF _).prime _ 1
  refine ⟨hp, ?_⟩
  haveI : Fact (primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)).p.Prime := ⟨hp⟩
  haveI : Fact ((degOnePrimeNF (nfParams _ (xAP_ext_cond inp.C hC h1).1)).find
      (Nat.find (primeExt_exists F S inp hC h1)) 1).p.Prime := ⟨hp⟩
  obtain ⟨σ', hR'⟩ := (degOnePrimeNF (nfParams _ (xAP_ext_cond inp.C hC h1).1)).realizes
    (Nat.find (primeExt_exists F S inp hC h1)) 1
  -- the base point over `NF(φ)`
  obtain ⟨hfm, hfd⟩ := fibre_monic_deg inp.C (xAPx inp.C hC)
  have hn3 : 3 ≤ inp.C.n := hC.1.1
  have hfib0 : fibK inp.C (xAPx inp.C hC) ≠ 0 := fun h => hfm.ne_zero (by rw [← toPoly_fibK, h, CPolynomial.toPoly_zero])
  have hne := factorQ_ne_nil _ hfib0 (by rw [toPoly_fibK, hfd]; omega)
  have hmem := baseFactorP_mem inp.C _ hne
  have hx := nonWeier_ext inp.C _ (xAP_nonWeier inp.C hC) h1
  obtain ⟨hA, hsep, -, -⟩ := extTestP_sound inp.C _ _ hfib0 hmem (fibSepQ_sound _ _ hx.1)
    (xAP_ext_cond inp.C hC h1).1 (xAP_ext_cond inp.C hC h1).2 hx.2
  haveI : Fact (Irreducible (curveK (nfParams _ (xAP_ext_cond inp.C hC h1).1) inp.C).toPolyK) :=
    ⟨irreducible_curveMap (algebraMap ℚ (NF (nfParams _ (xAP_ext_cond inp.C hC h1).1))) inp.C hC⟩
  have hpass := primeExtP_passes inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)
  obtain ⟨hRH, hp2, hint, hgood, hsepb, hxA, hyA, hchart, hdet, hfib⟩ :=
    primeTestsExt_sound _ hR' inp.C hC.1 hC.2.1 (supportP F S inp 0) _ hA hpass
  refine ⟨Risch.K0.G5C.realizes_alg, hRH, fun D hdD N hN hred => ?_⟩
  have hσ : σ'.comp (algebraMap ℚ (NF (nfParams _ (xAP_ext_cond inp.C hC h1).1))) =
      algebraMap ℚ ℚ_[(primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)).p] :=
    RingHom.ext_rat _ _
  have hint' : ∀ i j, ‖σ' (((curveK (nfParams _ (xAP_ext_cond inp.C hC h1).1) inp.C).toPoly.coeff i).coeff j)‖ ≤ 1 :=
    fun i j => (hR'.isInt_iff _).1 (hint i j)
  refine torsion_iff_red_ext (degOnePrimeNF (nfParams _ (xAP_ext_cond inp.C hC h1).1))
    (algebraMap ℚ (NF (nfParams _ (xAP_ext_cond inp.C hC h1).1))) inp.C hC _ σ' hR' hp2 hint hgood hsepb _ _ hA hxA hyA
    hsep hchart hdet ?_ D hdD N hN (by rw [hσ]; exact hred)
  rw [← redPolyσ_fibre σ' _ _ hint' ((hR'.isInt_iff _).1 hxA)]
  exact hfib

/-- **The run's prime** (P7-D5 in all three cases): prime, `RedHypP` for the support, and P7-S1's torsion transfer. -/
theorem primeRatP_spec (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) : GoodPrime F S inp (primeRatP F S inp hC) := by
  unfold primeRatP
  split
  · rename_i x₀ y₀ hA
    exact primeQpt_spec F S inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA) _
  · split_ifs with h1
    · exact primeQpt_spec F S inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1) _
    · exact primeExt_spec F S inp hC h1

/-- **`hL` at a good prime** (`L(E) ≠ 0 ⇒ degP E ≥ 0`, through `degK3_liftDivP_nonneg`). -/
theorem hL_of_good (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (R : DegOnePrime ℚ) (hg : GoodPrime F S inp R) :
    ∀ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C), a ∈ Risch.GC.K.LSpace inp.C E → a ≠ 0 → 0 ≤ degP inp.C E := by
  obtain ⟨hp, hR, hRH, -⟩ := hg
  haveI : Fact R.p.Prime := ⟨hp⟩
  intro E a ha ha0
  obtain ⟨hCs, hsq, hsm⟩ := hC
  have hint' : ∀ i j, ‖algebraMap ℚ ℚ_[R.p] ((inp.C.toPoly.coeff i).coeff j)‖ ≤ 1 :=
    fun i j => (hR.isInt_iff _).1 (hRH.intF i j)
  have hsm𝕂 := smoothProjP_𝕂 _ inp.C hCs hint' hRH.good
  have hsmC := smoothCp_of_goodRed _ inp.C hCs hint' hRH.good
  have hsmCI := smoothCp_atInf _ inp.C hCs hsq hint' hRH.good hRH.topSep
  have h := degK3_liftDivP_nonneg inp.C _ hCs hsq hsm hsm𝕂 hint' hsmC hsmCI E a ha ha0
  rw [degK3_liftDivP_eq inp.C _ hCs hsq hsm] at h
  exact h

/-- **`degP` of a witnessed divisor is `degWK`** at a good prime. -/
theorem degP_eq_degWK (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (R : DegOnePrime ℚ) (hg : GoodPrime F S inp R)
    (N' : ℕ) (m : Mults) (hm : checkMults (supportP F S inp N') m = true) (D : Risch.GC.K.Divisor inp.C)
    (hD : ⇑D = wdivFun inp.C (supportP F S inp N') m) :
    degP inp.C D = M2.degWK (supportP F S inp N') m := by
  obtain ⟨hp, -, -, -⟩ := hg
  haveI : Fact R.p.Prime := ⟨hp⟩
  obtain ⟨hCs, hsq, hsm⟩ := hC
  rw [← degK3_redDivσP_eq inp.C R (algebraMap ℚ ℚ_[R.p]) hCs hsq hsm D,
    redDivσP_deg R (σ₀ := algebraMap ℚ ℚ_[R.p]) inp.C hCs hsq hsm _ _ _ _ _ m
      (suppFacts_supportP F S inp hCs hsq hsm N') hm D (fun v => congrFun hD v)]

end Spec

end Risch.AlgC.M4.P7
