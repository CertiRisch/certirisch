import Risch.GC.C6c3b.FinBook
import Risch.GC.C6c3b.FacProd
import Risch.GC.C6c3b.FinCount

/-!
# ADR 0065 C6c-3b C5 and the finite case of S10 (gate facts as hypotheses)

`redSuppC_pullback_fin'`: S10's finite case, `redDivK D Q' = D₀ Q` for finite `Q'` over finite `Q`, with every fact
the gate gives taken as an explicit hypothesis (A2 will discharge them from `redGateC`/`redAll` once their amended
texts land): `hg` (`goodRedCK`), `hC0`/`hB0`/`hmc0` (the reductions), `hs0`/`hm0` (`checkSuppK irrZp` and
`checkMults` on the reduced support), `hint` (`intSuppC` on the finite fibres), and A3 (`hirr`, `hcop`: the factors of
the `π̄` are irreducible and pairwise coprime). `ModRed` for each `μk` and C₀'s place checks are derived here.

**C5 (the sums).** `redDivK D Q' = Σ_P D(P)·r_P(Q')` (`redDiv_apply`) against `D₀ Q = wdivFun`:
* `Q` named by a listed reduced witness `redPlaceAt R w μk πj` (from the `K`-pair `(w, m)` of fibre `π`): `D₀ Q = m`
  (`wdivFun_inl_of_mem` on C₀), and the sum has the single term `D(P₀)·1 = m` at the place `P₀` of `w`
  (B4 + B5 give `r_{P₀} ≥ 1`, C2 + C3 give `= 1` and `0` at the other zeros of `π`; the other fibres' `π̄'` are units
  at `Q` by A3, so their terms vanish by `redPlace_eq_zero_of`; infinite places give `0`).
* `Q` named by no listed reduced witness: `D₀ Q = 0`, and every term vanishes: if `ord_{Q'}(π̄) > 0` then `Q` lies
  over a factor `πj` (A3), and the reduced fibre over `πj` is complete (`fibre_complete_of_basis` on C₀), so `Q`
  would be named.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial IsDedekindDomain
open Risch.GC.C6 (RedData PI rc rcL IL)
open Risch.GC.C6c.Ord (redP0 redPlaceAt redFibre redSuppC facZp intPlace intP RelMap0 irrZp RabW)
open Risch.GC.C6c.Gate.GateD (plOf)
open Risch.GC.C5c.OverK (redCurveK redK IntP redPlaceK redDivK)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## Small facts -/

section Generic

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] {S : IrrCertSystem F W'}
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- A polynomial in a finite place has positive order there. -/
lemma divOf_inl_pos_of_mem (v : HeightOneSpectrum (Risch.GC.K.OC D)) {g : F[X]}
    (hg : algebraMap F[X] (Risch.GC.K.OC D) g ∈ v.asIdeal) (h0 : algebraMap F[X] (FF D) g ≠ 0) :
    0 < divOf D (algebraMap F[X] (FF D) g) h0 (.inl v) := by
  have h := val_divOf h0 (.inl v)
  rw [val_inl_poly] at h
  have hlt := (v.intValuation_lt_one_iff_mem _).2 hg
  rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  omega

/-- A polynomial coprime to `π` has order `0` at the place of a checked witness over `π`. -/
lemma divOf_coprime_eq_zero {B : OrderBasis F} {π : Poly F} {w : Risch.GC.K.PlaceWK F W'}
    (hw : Risch.GC.K.checkPlaceK S D B π w = true) (v : HeightOneSpectrum (Risch.GC.K.OC D))
    (hP : Risch.GC.K.PlaceIs D w v.asIdeal) {g : F[X]} (hg : IsCoprime (tp π) g)
    (h0 : algebraMap F[X] (FF D) g ≠ 0) : divOf D (algebraMap F[X] (FF D) g) h0 (.inl v) = 0 := by
  rw [divOf_eq_iff, val_inl_poly, intValuation_coprime_eq_one hw v hP hg, neg_zero, WithZero.exp_zero]

/-- A polynomial of nonzero order at a finite place lies in it. -/
lemma mem_of_divOf_ne (v : HeightOneSpectrum (Risch.GC.K.OC D)) {g : F[X]} (h0 : algebraMap F[X] (FF D) g ≠ 0)
    (h : divOf D (algebraMap F[X] (FF D) g) h0 (.inl v) ≠ 0) :
    algebraMap F[X] (Risch.GC.K.OC D) g ∈ v.asIdeal := by
  by_contra hn
  apply h
  rw [divOf_eq_iff, val_inl_poly, (v.intValuation_eq_one_iff).2 hn, neg_zero, WithZero.exp_zero]

end Generic

lemma pairwise_forall_ne {α : Type*} {r : α → α → Prop} (hsymm : ∀ a b, r a b → r b a) {l : List α}
    (h : l.Pairwise r) : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → r a b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact h.1 b hb'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact hsymm _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

lemma exists_zip_of_mem {α β : Type*} {l : List α} {l' : List β} (hlen : l'.length = l.length) {x : α}
    (hx : x ∈ l) : ∃ y, (x, y) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨l'[i]'(by omega), List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [List.getElem_zip]⟩⟩

/-! ## The finite case of S10 -/

section Pull

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- What the reduction needs from a listed fibre with a place: `π` integral and nonzero, `π̄ ≠ 0`, `π̄` the product
of its `facZp` factors (A1), and `redK π` that product over `𝔽̄_p`. -/
lemma fibre_red_facts {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {S : IrrCertSystem K W} {C : Curve K}
    {B : OrderBasis K} {fw : Risch.GC.K.FibreWK K W} {w : Risch.GC.K.PlaceWK K W}
    (hw : Risch.GC.K.checkPlaceK S C B fw.π w = true) (hπI : intP R fw.π = true) :
    IntP hR (tp fw.π) ∧ tp fw.π ≠ 0 ∧
      tp (rc (RedData.ofPrime R hR) fw.π) = tp (facZp R.p (redP0 R fw.π)).prod ∧
      redK R (tp fw.π) = (tp (facZp R.p (redP0 R fw.π)).prod).map (algebraMap (ZMod R.p) (Kbar R.p)) ∧
      redK R (tp fw.π) ≠ 0 := by
  obtain ⟨hπlc, -, hπirr, -, -⟩ := Risch.GC.C6c.Gate.GateD.placeFacts hw
  have hπP := (Risch.GC.C6c.Gate.intP_iff R hR _).1 hπI
  obtain ⟨hl, hd⟩ := Risch.GC.C6c.Gate.GateD.red_monic R hR hπP hπlc
  have hprod := facZp_prod R.p (redP0 R fw.π) hl
    (by rw [hd]; exact Risch.GC.C6c.Gate.GateD.natDegree_pos_of_irr hπirr)
  have hrc : tp (rc (RedData.ofPrime R hR) fw.π) = tp (facZp R.p (redP0 R fw.π)).prod := by
    rw [hprod, Risch.GC.C6c.Gate.redP0_eq R hR hπP]
  have hred : redK R (tp fw.π) = (tp (facZp R.p (redP0 R fw.π)).prod).map (algebraMap (ZMod R.p) (Kbar R.p)) := by
    rw [← Risch.GC.C5c.OverK.tp_pm_rc (hR := hR), CM.toPoly_pm, hrc]
  refine ⟨?_, hπirr.ne_zero, hrc, hred, ?_⟩
  · obtain ⟨r', hr'⟩ := (Risch.GC.C6.mem_PI _).1 hπP
    exact Risch.GC.C5c.OverK.IntP_of_lift hr'
  · rw [hred, Ne, Polynomial.map_eq_zero_iff (algebraMap (ZMod R.p) (Kbar R.p)).injective, hprod]
    intro h0
    have hlc' : (tp (redP0 R fw.π)).leadingCoeff = 1 := by rw [← CPolynomial.leadingCoeff_toPoly, hl]
    rw [h0, Polynomial.leadingCoeff_zero] at hlc'
    exact zero_ne_one hlc'

/-- **S10, finite case (C5 assembly).** With the gate's facts as hypotheses, `redDivK D Q' = D₀ Q` for every finite
place `Q'` of `C̄` over a finite place `Q` of `C₀`. -/
theorem redSuppC_pullback_fin' {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, intP R fw.π = true ∧ ∀ w ∈ fw.places, intPlace R w = true)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    {B0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mcs0 mcx : MaxCert (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0)
    (hmc0 : Risch.GC.C6.redMCK R mc = some mc0)
    (hs0 : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcx s m).1)
    (hm0 : Risch.GC.K.checkMults (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2 = true)
    (hirr : ∀ fw ∈ s.fins, ∀ πj ∈ facZp R.p (redP0 R fw.π), Irreducible (tp πj))
    (hcop : (s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π)).Pairwise fun a b => IsCoprime (tp a) (tp b))
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2)
    (ιF : FF C0 →+* FF (redCurveK R C)) (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C))) (Q : HeightOneSpectrum (Risch.GC.K.OC C0))
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inl Q') (ιF z) = Risch.GC.K.Place.val C0 (.inl Q) z) :
    redDivK R C B Bi D (.inl Q') = D0 (.inl Q) := by
  classical
  have hmax : Risch.GC.K.BasisFacts C B mc := hs.fin
  have hmax0 : Risch.GC.K.BasisFacts C0 B0 mc0 := hs0.fin
  have hfib : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, Risch.GC.K.checkPlaceK S C B fw.π w = true :=
    fun fw h => (Risch.GC.K.checkFibre_spec (hs.fibs fw h)).1
  -- A3 within a fibre and across fibres
  rw [List.pairwise_flatMap] at hcop
  have hcross : ∀ fw ∈ s.fins, ∀ fw' ∈ s.fins, fw ≠ fw' → ∀ x ∈ facZp R.p (redP0 R fw.π),
      ∀ y ∈ facZp R.p (redP0 R fw'.π), IsCoprime (tp x) (tp y) := by
    intro fw hfw fw' hfw' hne
    exact pairwise_forall_ne (fun a b h x hx y hy => (h y hy x hx).symm) hcop.2 fw hfw fw' hfw' hne
  -- a finite place where `D ≠ 0` is named by a listed witness
  have hnamed : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), D (.inl v) ≠ 0 →
      ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
    intro v hDv
    by_contra hno
    push Not at hno
    exact hDv (by rw [hD]; exact Risch.GC.K.wdivFun_inl_zero C v hno)
  -- the order of `π̄'` at `Q'` through `Q`
  have hordQ : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ (hw : Risch.GC.K.checkPlaceK S C B fw.π w = true),
      ∀ h0' : algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp fw.π)) ≠ 0,
      ∃ h00 : algebraMap (ZMod R.p)[X] (FF C0) (tp (facZp R.p (redP0 R fw.π)).prod) ≠ 0,
        divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp fw.π))) h0' (.inl Q') =
          divOf C0 (algebraMap (ZMod R.p)[X] (FF C0) (tp (facZp R.p (redP0 R fw.π)).prod)) h00 (.inl Q) := by
    intro fw hfw w hwm hw h0'
    obtain ⟨-, -, -, hred, -⟩ := fibre_red_facts R hR hw (hint fw hfw).1
    have h00 : algebraMap (ZMod R.p)[X] (FF C0) (tp (facZp R.p (redP0 R fw.π)).prod) ≠ 0 := by
      refine algebraMap_poly_ne_zero fun h => h0' ?_
      rw [hred, h, Polynomial.map_zero, map_zero]
    refine ⟨h00, ?_⟩
    have h0'' : algebraMap (Kbar R.p)[X] (FF (redCurveK R C))
        ((tp (facZp R.p (redP0 R fw.π)).prod).map (algebraMap (ZMod R.p) (Kbar R.p))) ≠ 0 := by
      rw [← hred]; exact h0'
    rw [← divOf_map_eq R C0 (redCurveK R C) ιF hι (.inl Q') (.inl Q) hv _ h00 h0'']
    congr 2
    rw [hred]
  -- every term at an infinite place vanishes
  have hinf : ∀ w : Risch.GC.K.InfPlace C, D (.inr w) * redPlaceK R C B Bi (.inr w) (.inl Q') = 0 := fun w => by
    rw [Risch.GC.C5c.OverK.redPlace_inr_inl, mul_zero]
  rw [Risch.GC.C5c.OverK.redDiv_apply, hD0]
  by_cases hQn : ∃ fb ∈ (redSuppC R C0.n mc0 mcx s m).1.fins, ∃ wb ∈ fb.places,
      Risch.GC.K.PlaceIs C0 wb Q.asIdeal
  · ---- `Q` is named by a listed reduced witness
    obtain ⟨fb, hfb, wb, hwb, hQ⟩ := hQn
    obtain ⟨fm, hfm, πj, hπj, rfl⟩ := mem_redSupp_fins R hfb
    have hwb' := hwb
    rw [Risch.GC.C6c.Gate.GateD.redFibre_eq] at hwb'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hwb'
    obtain ⟨w, hwget, hpair, hμk⟩ := mem_plOf_pair R ha
    have hfw : fm.1 ∈ s.fins := (List.of_mem_zip hfm).1
    have hwm : w ∈ fm.1.places := (List.of_mem_zip hpair).1
    have hw := hfib _ hfw w hwm
    have hintw := (hint _ hfw).2 w hwm
    have hw0 : Risch.GC.K.checkPlaceK (irrZp R.p) C0 B0 πj (redPlaceAt R w a.2.1 πj) = true := by
      have := (Risch.GC.K.checkFibre_spec (hs0.fibs _ hfb)).1 _ hwb
      rw [hwget] at this
      exact this
    rw [hwget] at hQ
    -- `D₀ Q = m`
    have hD0Q : Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2 (.inl Q) =
        a.2.2 := by
      refine wdivFun_inl_of_mem C0 hs0 hm0 (x := (redPlaceAt R w a.2.1 πj, a.2.2)) ?_ Q hQ
      refine List.mem_flatMap.2 ⟨_, redFibre_mem_redSupp R (mcx := mcx) (n := C0.n) (mc0 := mc0) hfm hπj, ?_⟩
      rw [redFibre_pairs]
      exact List.mem_map.2 ⟨a, ha, by rw [hwget]⟩
    -- the `K`-place of `w`, and `D` there
    obtain ⟨v0, hv0⟩ := exists_placeIs_of_mem C hmax (hs.fibs _ hfw) hwm
    have hDv0 : D (.inl v0) = a.2.2 := by
      rw [hD]
      exact wdivFun_inl_of_mem C hs hm (x := (w, a.2.2)) (List.mem_flatMap.2 ⟨fm, hfm, hpair⟩) v0 hv0
    -- `ModRed` for `μk` (A1)
    obtain ⟨-, hμlc, -, hμirr, -⟩ := Risch.GC.C6c.Gate.GateD.placeFacts hw
    have hμP := (Risch.GC.C6c.Gate.intP_iff R hR _).1 (Risch.GC.C6c.Gate.GateD.intPlace_μα R hintw).1
    obtain ⟨hμl, hμd⟩ := Risch.GC.C6c.Gate.GateD.red_monic R hR hμP hμlc
    have hμd' : 1 ≤ (redP0 R w.μ).natDegree := by
      rw [hμd]; exact Risch.GC.C6c.Gate.GateD.natDegree_pos_of_irr hμirr
    have hklc : a.2.1.leadingCoeff = 1 := by
      rw [CPolynomial.leadingCoeff_toPoly]
      exact ((facZp_good R.p _ hμl hμd').mon _ hμk).1.leadingCoeff
    have hmr := Risch.GC.C6c.Gate.GateD.modRed_of R hR hμP hμlc hklc hμk (facZp_prod R.p _ hμl hμd')
    -- `π`'s facts
    obtain ⟨hπI, hπ0, hrc, hred, hr0⟩ := fibre_red_facts R hR hw (hint _ hfw).1
    have hπA : algebraMap K[X] (FF C) (tp fm.1.π) ≠ 0 := algebraMap_poly_ne_zero hπ0
    -- B4, B5: `r_{P₀}(Q') ≥ 1`
    have hle := redIdealK_le_of_val R hR S hmax hw hintw hmax0 hC0 hB0 hmc0 hmr hw0 v0 hv0 Q hQ ιF hι Q' hv
    have hne : Risch.GC.C5c.OverK.redIdealK R C B (.inl v0) ≠ ⊥ := by
      have hvan : v0.valuation (FF C) (algebraMap K[X] (FF C) (tp fm.1.π)) < 1 := by
        have := Risch.GC.K.pi_mem_of_placeIs hw hv0
        rw [IsScalarTower.algebraMap_apply K[X] (Risch.GC.K.OC C) (FF C)]
        exact (v0.valuation_lt_one_iff_mem _).2 this
      obtain ⟨y, hy, c, hc, hyc⟩ := Risch.GC.C5c.OverK.redIdeal_mem_of_poly hR hA hg v0 hπI hvan
      intro hbot
      rw [hbot, Ideal.mem_bot] at hy
      rw [hy, ZeroMemClass.coe_zero] at hyc
      have := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (Kbar R.p)[X] (FF (redCurveK R C)))).1 hyc.symm
      exact (mul_ne_zero (Polynomial.C_ne_zero.2 hc) hr0) this
    have hr1 := one_le_redPlace_fin R C B Bi v0 Q' hle hne
    -- C2, C3
    have hπjL : πj ∈ s.fins.flatMap fun fw => facZp R.p (redP0 R fw.π) := List.mem_flatMap.2 ⟨_, hfw, hπj⟩
    obtain ⟨g, hgfac, hgcop⟩ := exists_cofactor _ (hcop.1 _ hfw) hπj
    have h0' := algebraMap_poly_ne_zero (C := redCurveK R C) hr0
    have he := ord_eq_fin R hR S hw v0 hv0 hw0 Q hQ ιF hι Q' hv (hrc.trans hgfac) hgcop hπA h0'
    have hpos : 0 < divOf C (algebraMap K[X] (FF C) (tp fm.1.π)) hπA (.inl v0) := by
      rw [divOf_pi_eq_e hw v0 hv0 hπA]
      exact_mod_cast (Risch.GC.K.placeCheck_of hw).e_pos
    obtain ⟨hr, hother⟩ := redPlace_eq_one_of hR hA hg hπI hπ0 hr0 Q' (.inl v0) he hpos hr1
    rw [Finsupp.sum_eq_single (.inl v0)]
    · show D (.inl v0) * redPlaceK R C B Bi (.inl v0) (.inl Q') = _
      rw [hr, mul_one, hDv0, hD0Q]
    · intro P _ hP
      show D P * redPlaceK R C B Bi P (.inl Q') = 0
      rcases P with v | w'
      · by_cases hDv : D (.inl v) = 0
        · rw [hDv, zero_mul]
        obtain ⟨fw', hfw', w'', hw''m, hPw''⟩ := hnamed v hDv
        have hw'' := hfib _ hfw' w'' hw''m
        have hπv := Risch.GC.K.pi_mem_of_placeIs hw'' hPw''
        obtain ⟨hπI', hπ0', -, -, hr0'⟩ := fibre_red_facts R hR hw'' (hint _ hfw').1
        by_cases hπeq : fw'.π = fm.1.π
        · rw [hπeq] at hπv
          rw [hother (.inl v) hP (divOf_inl_pos_of_mem v hπv hπA), mul_zero]
        · -- another fibre: `π̄'` is a unit at `Q`
          have hfne : fm.1 ≠ fw' := fun h => hπeq (h ▸ rfl)
          have hcp : IsCoprime (tp πj) (tp (facZp R.p (redP0 R fw'.π)).prod) :=
            isCoprime_list_prod _ fun y hy => hcross _ hfw _ hfw' hfne πj hπj y hy
          have h0'' := algebraMap_poly_ne_zero (C := redCurveK R C) hr0'
          obtain ⟨h00, hQeq⟩ := hordQ fw' hfw' w'' hw''m hw'' h0''
          have hz : divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp fw'.π))) h0''
              (.inl Q') = 0 := by
            rw [hQeq]; exact divOf_coprime_eq_zero hw0 Q hQ hcp h00
          rw [redPlace_eq_zero_of hR hA hg hπI' hπ0' hr0' Q' hz (.inl v)
            (divOf_inl_pos_of_mem v hπv (algebraMap_poly_ne_zero hπ0')), mul_zero]
      · exact hinf w'
    · intro _
      exact zero_mul _
  · ---- `Q` is named by no listed reduced witness
    push Not at hQn
    rw [Risch.GC.K.wdivFun_inl_zero C0 Q (fun fb hfb wb hwb => hQn fb hfb wb hwb)]
    refine Finset.sum_eq_zero fun P _ => ?_
    show D P * redPlaceK R C B Bi P (.inl Q') = 0
    rcases P with v | w'
    · by_cases hDv : D (.inl v) = 0
      · rw [hDv, zero_mul]
      obtain ⟨fw', hfw', w'', hw''m, hPw''⟩ := hnamed v hDv
      have hw'' := hfib _ hfw' w'' hw''m
      have hπv := Risch.GC.K.pi_mem_of_placeIs hw'' hPw''
      obtain ⟨hπI', hπ0', -, -, hr0'⟩ := fibre_red_facts R hR hw'' (hint _ hfw').1
      have h0'' := algebraMap_poly_ne_zero (C := redCurveK R C) hr0'
      by_cases hz : divOf (redCurveK R C) (algebraMap (Kbar R.p)[X] (FF (redCurveK R C)) (redK R (tp fw'.π))) h0''
          (.inl Q') = 0
      · rw [redPlace_eq_zero_of hR hA hg hπI' hπ0' hr0' Q' hz (.inl v)
          (divOf_inl_pos_of_mem v hπv (algebraMap_poly_ne_zero hπ0')), mul_zero]
      exfalso
      obtain ⟨h00, hQeq⟩ := hordQ fw' hfw' w'' hw''m hw'' h0''
      rw [hQeq] at hz
      have hmemQ := mem_of_divOf_ne Q h00 hz
      -- some factor `πj` of `π̄'` lies in `Q`
      have hlist : algebraMap (ZMod R.p)[X] (Risch.GC.K.OC C0) (tp (facZp R.p (redP0 R fw'.π)).prod) =
          ((facZp R.p (redP0 R fw'.π)).map fun x => algebraMap (ZMod R.p)[X] (Risch.GC.K.OC C0) (tp x)).prod := by
        rw [Risch.GC.C6c.Gate.FibC.tp_list_prod, map_list_prod, List.map_map]; rfl
      rw [hlist, ← Multiset.prod_coe, ← Multiset.map_coe] at hmemQ
      obtain ⟨y, hy, hyQ⟩ := (Q.isPrime.multiset_prod_mem_iff_exists_mem _).1 hmemQ
      obtain ⟨πj, hπj, rfl⟩ := Multiset.mem_map.1 hy
      have hπj' : πj ∈ facZp R.p (redP0 R fw'.π) := hπj
      -- the reduced fibre over `πj` is listed and complete
      obtain ⟨ms', hms'⟩ := exists_zip_of_mem (Risch.GC.K.checkMults_spec hm).1 hfw'
      have hrf := redFibre_mem_redSupp R (n := C0.n) (mc0 := mc0) (mcx := mcx) hms' hπj'
      have hfb : (redFibre R C0.n mc0 fw' ms' πj).1 ∈ (redSuppC R C0.n mc0 mcx s m).1.fins :=
        (List.of_mem_zip hrf).1
      obtain ⟨Pf, -, hPexp, -, hcomp⟩ :=
        Risch.GC.K.fibre_complete_of_basis B0 mc0 hmax0 _ (hs0.fibs _ hfb)
      have hirrj := hirr _ hfw' πj hπj'
      have hlies : Q.asIdeal.LiesOver (Ideal.span {tp (redFibre R C0.n mc0 fw' ms' πj).1.π}) := by
        refine ⟨?_⟩
        have hmaxs : (Ideal.span {tp πj}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirrj
        refine hmaxs.eq_of_le (Ideal.comap_ne_top _ Q.isPrime.ne_top) ?_
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hyQ
      obtain ⟨i, hi⟩ := hcomp Q.asIdeal Q.isPrime hlies
      obtain ⟨ε, hε, hvε⟩ := hPexp i
      rw [← hi] at hvε
      exact hQn _ hfb _ (List.get_mem _ i) ⟨ε, hε, hvε⟩
    · exact hinf w'

end Pull

end Risch.GC.C6c3b
