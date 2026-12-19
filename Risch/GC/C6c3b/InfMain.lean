import Risch.GC.C6c3b.InfPull

/-!
# ADR 0065 C6c-3b D2, D4 (the counting at infinity) and S10's infinite case

`redSuppC_pullback_inf'`: with the gate's facts as hypotheses (as `redSuppC_pullback_fin'`), `redDivK D Q' = D₀ Q`
for an infinite place `Q'` of `C̄` over an infinite place `Q` of `C₀`.

* `sum_xInf_le`, `redPlace_inf_eq_one_of`: S6 (`redDiv_xInf`) gives `Σ_w e_w·r_w(Q') = e_{Q'}`; with
  `r_{w₀}(Q') ≥ 1` and `e_{w₀} = e_{Q'}`, `r_{w₀}(Q') = 1` and `r_w(Q') = 0` at every other infinite `w`.
* `redPlace_fin_inf_eq_zero` (D2): for `f` integral, `div f + deg f·(x)_∞ ≥ 0` is supported on finite places and
  maps (`redDiv_divOf_poly`, S6) to `div f̄ + deg f̄·(x̄)_∞`, which vanishes at infinite `Q'` (`divOf_poly_inr`); so
  every finite zero of `f` contributes `0` at `Q'`.
* `inf_named` (any perfect field): every infinite place is named by a witness of a checked fibre at infinity;
  `wdivFun_inr_of_mem`.
* **`redSuppC_pullback_inf'`.**
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Risch.GC.C5c Polynomial IsDedekindDomain
open Risch.GC.C6 (RedData PI rc rcL IL rcC rcB rcMC IC IB IMC)
open Risch.GC.C6c.Ord (redP0 redPlaceAt redFibre redSuppC facZp intPlace intP RelMap0 irrZp RabW)
open Risch.GC.C6c.Gate.GateD (plOf)
open Risch.GC.C6c.Gate (ModRed)
open Risch.GC.C5c.OverK (redCurveK redBasisK redK IntK IntP redPlaceK redDivK redIdealInfK)
open Risch.AlgC (IrrCertSystem)

namespace Risch.GC.C6c3b

local notation "tp" => CPolynomial.toPoly

/-! ## Listing at infinity (any perfect field) -/

section List

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {W' : Type} [Inhabited W'] {S : IrrCertSystem F W'}
  (D : Curve F) [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]

/-- Every infinite place is named by a listed witness of the checked fibre at infinity (`inf_listed` without
characteristic zero). -/
lemma inf_named {B : OrderBasis F} {mc : MaxCert F} {Bi : OrderBasis F} {mci : MaxCert F}
    {s : Risch.GC.K.WSuppK F W'} (hs : Risch.GC.K.SuppFacts S D B mc Bi mci s) (w : Risch.GC.K.InfPlace D) :
    ∃ i : Fin s.inf.places.length, Risch.GC.K.PlaceIs D.atInf (s.inf.places.get i) w.1.asIdeal := by
  obtain ⟨P, -, hP, -, hcomp⟩ := Risch.GC.K.fibre_complete_of_basis Bi mci hs.inf s.inf hs.fibInf
  have hlo : w.1.asIdeal.LiesOver (Ideal.span {tp s.inf.π}) := by
    rw [hs.piInf, pXK, CPolynomial.X_toPoly]
    constructor
    have hmax : (Ideal.span {(X : F[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
    refine hmax.eq_of_le (Ideal.comap_ne_top _ w.1.isPrime.ne_top) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact w.2
  obtain ⟨i, hi⟩ := hcomp w.1.asIdeal w.1.isPrime hlo
  obtain ⟨ε, hε, hv⟩ := hP i
  exact ⟨i, ε, hε, hi ▸ hv⟩

/-- On a checked support, a listed pair at infinity whose witness names `w` gives `wdivFun` there. -/
theorem wdivFun_inr_of_mem {B : OrderBasis F} {mc : MaxCert F} {Bi : OrderBasis F} {mci : MaxCert F}
    {s : Risch.GC.K.WSuppK F W'} {m : Mults} (hs : Risch.GC.K.SuppFacts S D B mc Bi mci s)
    (hm : Risch.GC.K.checkMults s m = true) {x : Risch.GC.K.PlaceWK F W' × ℤ} (hx : x ∈ s.inf.places.zip m.inf)
    (w : Risch.GC.K.InfPlace D) (hw : Risch.GC.K.PlaceIs D.atInf x.1 w.1.asIdeal) :
    Risch.GC.K.wdivFun D s m (.inr w) = x.2 := by
  obtain ⟨-, -, hl3⟩ := Risch.GC.K.checkMults_spec hm
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi1 : i < s.inf.places.length := by simp at hi; omega
  rw [List.getElem_zip] at hw ⊢
  rw [Risch.GC.K.wdivFun_inr_of D hs hm i hi1 w hw, List.getD_eq_getElem _ 0 (by omega)]

/-- A finite place's order of an integral polynomial is `≥ 0`. -/
lemma divOf_inl_nonneg (v : HeightOneSpectrum (Risch.GC.K.OC D)) {g : F[X]} (hg : g ≠ 0) :
    0 ≤ divOf D (algebraMap F[X] (FF D) g) (algebraMap_poly_ne_zero hg) (.inl v) := by
  have h := val_divOf (algebraMap_poly_ne_zero hg) (.inl v)
  have hle : Risch.GC.K.Place.val D (.inl v) (algebraMap F[X] (FF D) g) ≤ 1 := by
    rw [val_inl_poly]; exact v.intValuation_le_one _
  rw [h, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  omega

end List

/-! ## The counting at infinity -/

section Count

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K}
  [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

include hR in
/-- **S6, partial sums.** `Σ_{P ∈ T} (x)_∞(P)·r_P(Q') ≤ e_{Q'}` at an infinite `Q'`. -/
theorem sum_xInf_le (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (Q' : Risch.GC.K.InfPlace (redCurveK R C))
    (T : Finset (Risch.GC.K.Place C)) :
    ∑ P ∈ T, xInf C P * redPlaceK R C B Bi P (.inr Q') ≤ (eInf (redCurveK R C) Q' : ℤ) := by
  classical
  have h := congrArg (fun E => E (.inr Q')) (Risch.GC.C5c.OverK.redDiv_xInf hR hA hg)
  rw [xInf_inr, Risch.GC.C5c.OverK.redDiv_apply] at h
  rw [← h, Finsupp.sum_of_support_subset (xInf C) (Finset.subset_union_left (s₂ := T))
    (fun P m => m * redPlaceK R C B Bi P (.inr Q')) (fun _ _ => zero_mul _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun P _ _ => mul_nonneg (xInf_nonneg P) (redPlace_nonneg_at P _))

include hR in
/-- **D4, the identity at infinity.** If `e_{w₀} = e_{Q'}` and `r_{w₀}(Q') ≥ 1`, then `r_{w₀}(Q') = 1` and
`r_w(Q') = 0` at every other infinite place `w`. -/
theorem redPlace_inf_eq_one_of (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (Q' : Risch.GC.K.InfPlace (redCurveK R C))
    (w0 : Risch.GC.K.InfPlace C) (he : eInf C w0 = eInf (redCurveK R C) Q')
    (h1 : 1 ≤ redPlaceK R C B Bi (.inr w0) (.inr Q')) :
    redPlaceK R C B Bi (.inr w0) (.inr Q') = 1 ∧
      ∀ w : Risch.GC.K.InfPlace C, w ≠ w0 → redPlaceK R C B Bi (.inr w) (.inr Q') = 0 := by
  classical
  have hpos : (0 : ℤ) < eInf C w0 := by exact_mod_cast eInf_pos w0
  have h0 := sum_xInf_le hR hA hg Q' {.inr w0}
  rw [Finset.sum_singleton, xInf_inr, ← he] at h0
  refine ⟨by nlinarith, fun w hw => ?_⟩
  have hne : (Sum.inr w0 : Risch.GC.K.Place C) ≠ .inr w := fun h => hw (Sum.inr_injective h).symm
  have h2 := sum_xInf_le hR hA hg Q' {.inr w0, .inr w}
  rw [Finset.sum_pair hne, xInf_inr, xInf_inr, ← he] at h2
  have hposw : (0 : ℤ) < eInf C w := by exact_mod_cast eInf_pos w
  have hr := redPlace_nonneg_at (B := B) (Bi := Bi) (.inr w) (.inr Q')
  nlinarith

include hR in
/-- **D2.** A finite zero of an integral `f` contributes `0` at every infinite place of `C̄`. -/
theorem redPlace_fin_inf_eq_zero (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) {f : K[X]} (hfI : IntP hR f) (hf : f ≠ 0)
    (hr : redK R f ≠ 0) (hdeg : (redK R f).natDegree = f.natDegree) (Q' : Risch.GC.K.InfPlace (redCurveK R C))
    (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : 0 < divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) (.inl v)) :
    redPlaceK R C B Bi (.inl v) (.inr Q') = 0 := by
  classical
  set E := divOf C (algebraMap K[X] (FF C) f) (algebraMap_poly_ne_zero hf) with hEdef
  set d : ℤ := (f.natDegree : ℤ)
  set T : Finset (Risch.GC.K.Place C) := E.support ∪ (xInf C).support ∪ {.inl v}
  have hT1 : E.support ⊆ T := fun P hP => by simp [T, hP]
  have hT2 : (xInf C).support ⊆ T := fun P hP => by simp [T, hP]
  have hE := congrArg (fun E' => E' (.inr Q')) (Risch.GC.C5c.OverK.redDiv_divOf_poly hR hA hg hfI hf hr)
  have hX := congrArg (fun E' => E' (.inr Q')) (Risch.GC.C5c.OverK.redDiv_xInf hR hA hg)
  rw [Risch.GC.C5c.OverK.redDiv_apply, Finsupp.sum_of_support_subset E hT1
    (fun P m => m * redPlaceK R C B Bi P (.inr Q')) (fun _ _ => zero_mul _), divOf_poly_inr Q' hr, hdeg] at hE
  rw [Risch.GC.C5c.OverK.redDiv_apply, Finsupp.sum_of_support_subset (xInf C) hT2
    (fun P m => m * redPlaceK R C B Bi P (.inr Q')) (fun _ _ => zero_mul _), xInf_inr] at hX
  have hsum : ∑ P ∈ T, (E P + d * xInf C P) * redPlaceK R C B Bi P (.inr Q') = 0 := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hE, hX]; ring
  have hnn : ∀ P ∈ T, 0 ≤ (E P + d * xInf C P) * redPlaceK R C B Bi P (.inr Q') := by
    rintro (v' | w) _
    · rw [xInf_inl, mul_zero, add_zero]
      exact mul_nonneg (divOf_inl_nonneg C v' hf) (redPlace_nonneg_at _ _)
    · rw [hEdef, divOf_poly_inr w hf, xInf_inr]
      show 0 ≤ (-((f.natDegree : ℤ) * eInf C w) + (f.natDegree : ℤ) * eInf C w) * _
      rw [neg_add_cancel, zero_mul]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum (.inl v) (by simp [T])
  rw [xInf_inl, mul_zero, add_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left hv.ne'

end Count

/-! ## The infinite case of S10 -/

section Pull

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime]

/-- **S10, infinite case.** With the gate's facts as hypotheses, `redDivK D Q' = D₀ Q` for every infinite place `Q'`
of `C̄` over an infinite place `Q` of `C₀`. Beside `redSuppC_pullback_fin'`'s hypotheses: `hintI` (`intSuppC` on the
fibre at infinity) and the reductions `hBi0`, `hmci0` of the accepted pair at infinity (from `redAll`). G1
(`infExp_red_eq`) is derived, not assumed. -/
theorem redSuppC_pullback_inf' {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (S : IrrCertSystem K W) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)] {B Bi Bs : OrderBasis K}
    {mc mci mcs : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (s : Risch.GC.K.WSuppK K W)
    (hs : Risch.GC.K.SuppFacts S C B mc Bs mcs s) (m : Mults) (hm : Risch.GC.K.checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, intP R fw.π = true ∧ ∀ w ∈ fw.places, intPlace R w = true)
    (hintI : ∀ w ∈ s.inf.places, intPlace R w = true)
    {C0 : Curve (ZMod R.p)} [Fact (Irreducible C0.toPolyK)] [Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0)]
    {B0 Bi0 Bs0 : OrderBasis (ZMod R.p)} {mc0 mci0 mcs0 mcx : MaxCert (ZMod R.p)}
    (hC0 : Risch.GC.C6.redCK R C = some C0) (hB0 : Risch.GC.C6.redBK R B = some B0)
    (hmc0 : Risch.GC.C6.redMCK R mc = some mc0) (hBi0 : Risch.GC.C6.redBK R Bi = some Bi0)
    (hmci0 : Risch.GC.C6.redMCK R mci = some mci0)
    (hs0 : Risch.GC.K.SuppFacts (irrZp R.p) C0 B0 mc0 Bs0 mcs0 (redSuppC R C0.n mc0 mcx s m).1)
    (hm0 : Risch.GC.K.checkMults (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2 = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (D : Risch.GC.K.Divisor C) (hD : ⇑D = Risch.GC.K.wdivFun C s m) (D0 : Risch.GC.K.Divisor C0)
    (hD0 : ⇑D0 = Risch.GC.K.wdivFun C0 (redSuppC R C0.n mc0 mcx s m).1 (redSuppC R C0.n mc0 mcx s m).2)
    (ιF : FF C0 →+* FF (redCurveK R C)) (hι : RelMap0 (algebraMap (ZMod R.p) (Kbar R.p)) C0 (redCurveK R C) ιF)
    (Q' : Risch.GC.K.InfPlace (redCurveK R C)) (Q : Risch.GC.K.InfPlace C0)
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inr Q') (ιF z) = Risch.GC.K.Place.val C0 (.inr Q) z) :
    redDivK R C B Bi D (.inr Q') = D0 (.inr Q) := by
  classical
  -- G1 and the two accepted pairs at infinity
  have hE : C0.infExp = C.infExp := infExp_red_eq R hR hA hg hC0
  have hmaxi : Risch.GC.K.BasisFacts C.atInf Bi mci := Risch.GC.K.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hmaxi0 : Risch.GC.K.BasisFacts C0.atInf Bi0 mci0 := by
    have hg' := hg
    unfold Risch.GC.C6.goodRedCK at hg'
    rw [hC0, hB0, hmc0, hBi0, hmci0] at hg'
    exact Risch.GC.K.checkMaxAt_basis (accept_checkMaxAt_inf hg')
  -- `Q` is named by a listed reduced witness at infinity
  set sb := (redSuppC R C0.n mc0 mcx s m).1 with hsb
  set mb := (redSuppC R C0.n mc0 mcx s m).2 with hmb
  obtain ⟨i, hQ⟩ := inf_named C0 hs0 Q
  have hinfeq : sb.inf = (redFibre R C0.n mcx s.inf m.inf pXK).1 := rfl
  have hmbeq : mb.inf = (redFibre R C0.n mcx s.inf m.inf pXK).2 := rfl
  have hmemi : sb.inf.places.get i ∈ sb.inf.places := List.get_mem _ i
  generalize sb.inf.places.get i = x at hQ hmemi
  have hmemi' : x ∈ (redFibre R C0.n mcx s.inf m.inf pXK).1.places := hmemi
  rw [Risch.GC.C6c.Gate.GateD.redFibre_eq] at hmemi'
  obtain ⟨a, ha, hai⟩ := List.mem_map.1 hmemi'
  obtain ⟨w, hwget, hpair, hμk⟩ := mem_plOf_pair R ha
  rw [hwget] at hai
  rw [← hai] at hQ
  -- `D₀ Q = m`
  have hD0Q : D0 (.inr Q) = a.2.2 := by
    rw [hD0]
    refine wdivFun_inr_of_mem C0 hs0 hm0 (x := (redPlaceAt R w a.2.1 pXK, a.2.2)) ?_ Q hQ
    rw [hinfeq, hmbeq, redFibre_pairs]
    exact List.mem_map.2 ⟨a, ha, by rw [hwget]⟩
  -- the `K`-witness and its place `w₀`
  have hwm : w ∈ s.inf.places := (List.of_mem_zip hpair).1
  have hw : Risch.GC.K.checkPlaceK S C.atInf Bs pXK w = true := by
    have := (Risch.GC.K.checkFibre_spec hs.fibInf).1 w hwm
    rwa [hs.piInf] at this
  obtain ⟨v0, hv0⟩ := exists_placeIs_of_mem C.atInf hs.inf hs.fibInf hwm
  have hX0 : algebraMap K[X] (Risch.GC.K.OC C.atInf) Polynomial.X ∈ v0.asIdeal := by
    have := Risch.GC.K.pi_mem_of_placeIs hw hv0
    rwa [pXK, CPolynomial.X_toPoly] at this
  set w0 : Risch.GC.K.InfPlace C := ⟨v0, hX0⟩
  have hDw0 : D (.inr w0) = a.2.2 := by
    rw [hD]; exact wdivFun_inr_of_mem C hs hm hpair w0 hv0
  -- the reduced witness: checked, `μk` irreducible, `ModRed`
  have hw0 : Risch.GC.K.checkPlaceK (irrZp R.p) C0.atInf Bs0 pXK (redPlaceAt R w a.2.1 pXK) = true := by
    have h1 := (Risch.GC.K.checkFibre_spec hs0.fibInf).1 _ hmemi
    rw [hs0.piInf, ← hai] at h1
    exact h1
  have pc0 := Risch.GC.K.placeCheck_of hw0
  have hklc : a.2.1.leadingCoeff = 1 := pc0.μlc
  have : Fact (Irreducible (tp a.2.1)) := ⟨(irrZp R.p).sound _ _ pc0.μIrr⟩
  obtain ⟨-, hμlc, -, hμirr, -⟩ := Risch.GC.C6c.Gate.GateD.placeFacts hw
  have hintw := hintI w hwm
  have hμP := (Risch.GC.C6c.Gate.intP_iff R hR _).1 (Risch.GC.C6c.Gate.GateD.intPlace_μα R hintw).1
  obtain ⟨hμl, hμd⟩ := Risch.GC.C6c.Gate.GateD.red_monic R hR hμP hμlc
  have hμd' : 1 ≤ (redP0 R w.μ).natDegree := by
    rw [hμd]; exact Risch.GC.C6c.Gate.GateD.natDegree_pos_of_irr hμirr
  have hmr := Risch.GC.C6c.Gate.GateD.modRed_of R hR hμP hμlc hklc hμk (facZp_prod R.p _ hμl hμd')
  -- B4 at infinity: `r_{w₀}(Q') ≥ 1`
  have hle := redIdealInfK_le_of_val R hR S hmaxi hw hintw hC0 hE hBi0 hmci0 hmaxi0 hmr w0 hv0 Q hQ ιF hι Q' hv
  have hne := Risch.GC.C5c.OverK.redIdealInf_ne_bot hR hA hg w0.1
  rw [Risch.GC.C5c.OverK.placeOf_inr] at hne
  have hr1 : 1 ≤ redPlaceK R C B Bi (.inr w0) (.inr Q') := by
    rw [← Risch.GC.C5c.OverK.placeOf_inr w0, Risch.GC.C5c.OverK.redPlace_placeOf_inr,
      Risch.GC.C5c.OverK.placeOf_inr]
    exact_mod_cast one_le_count_of_le Q'.1 hle hne
  -- the ramification indices agree
  have he : eInf C w0 = eInf (redCurveK R C) Q' := by
    rw [eInf_eq_e hw w0 hv0, eInf_eq_of_val hι hv, eInf_eq_e hw0 Q hQ]
    rfl
  obtain ⟨hr, hother⟩ := redPlace_inf_eq_one_of hR hA hg Q' w0 he hr1
  -- a finite place where `D ≠ 0` is named by a listed witness
  have hnamed : ∀ v : HeightOneSpectrum (Risch.GC.K.OC C), D (.inl v) ≠ 0 →
      ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal := by
    intro v hDv
    by_contra hno
    push Not at hno
    exact hDv (by rw [hD]; exact Risch.GC.K.wdivFun_inl_zero C v hno)
  rw [Risch.GC.C5c.OverK.redDiv_apply, Finsupp.sum_eq_single (.inr w0)]
  · show D (.inr w0) * redPlaceK R C B Bi (.inr w0) (.inr Q') = _
    rw [hr, mul_one, hDw0, hD0Q]
  · intro P _ hP
    show D P * redPlaceK R C B Bi P (.inr Q') = 0
    rcases P with v | w'
    · by_cases hDv : D (.inl v) = 0
      · rw [hDv, zero_mul]
      obtain ⟨fw', hfw', w'', hw''m, hPw''⟩ := hnamed v hDv
      have hw'' := (Risch.GC.K.checkFibre_spec (hs.fibs fw' hfw')).1 w'' hw''m
      have hπv := Risch.GC.K.pi_mem_of_placeIs hw'' hPw''
      obtain ⟨hπI, hπ0, hrc, hred, hr0⟩ := fibre_red_facts R hR hw'' (hint _ hfw').1
      -- `deg π̄ = deg π`
      obtain ⟨hπlc, -, -, -, -⟩ := Risch.GC.C6c.Gate.GateD.placeFacts hw''
      have hπP := (Risch.GC.C6c.Gate.intP_iff R hR _).1 (hint _ hfw').1
      obtain ⟨-, hπd⟩ := Risch.GC.C6c.Gate.GateD.red_monic R hR hπP hπlc
      have hdeg : (redK R (tp fw'.π)).natDegree = (tp fw'.π).natDegree := by
        rw [hred, Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod R.p) (Kbar R.p)).injective, ← hrc,
          ← Risch.GC.C6c.Gate.redP0_eq R hR hπP, ← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly, hπd]
      rw [redPlace_fin_inf_eq_zero hR hA hg hπI hπ0 hr0 hdeg Q' v
        (divOf_inl_pos_of_mem v hπv (algebraMap_poly_ne_zero hπ0)), mul_zero]
    · have hw' : w' ≠ w0 := fun h => hP (by rw [h])
      rw [hother w' hw', mul_zero]
  · intro _
    exact zero_mul _

end Pull

end Risch.GC.C6c3b
