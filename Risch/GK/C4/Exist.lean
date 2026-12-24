import Risch.GK.C4.PolyC

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S1, the reader always succeeds (at C2's precision)

Ported from `Risch/GC/C4/Exist.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

`resFinAt_some`: with an expansion `ε` at the place and the true order `o′ < e + N` of the denominator series
`DenS = (V·dall)(X)`, GCInt5's `resFinAt` with the run's quotient series `q = num·(den/t^{o′})⁻¹` returns `some v`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open Polynomial CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt hiding readFinC_some resFinAt_some

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.GC.K Risch.Hyp Risch.Hyp.Laurent
open Risch.GC hiding Approx BasisFacts IsExpansion Kμ PlaceCheck approx_sevalQ approx_smul' approx_xs elem_approx ev_nred ev_nred_eq_zero hk rhoW

local notation "tp" => CPolynomial.toPoly

/-- **The reader succeeds** when the denominator's order `o′` is below `e + N`. -/
theorem resFinAt_some {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts C B mc) {r : BElt K} (hd : r.d ≠ 0) {π : (Poly K)}
    {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck S C B π w)
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε) (o' : ℕ)
    (h0 : ∀ j < o', PowerSeries.coeff j (rhoW w (tp (r.d * denExcept B C.n C.n))) = 0)
    (hne : PowerSeries.coeff o' (rhoW w (tp (r.d * denExcept B C.n C.n))) ≠ 0)
    (hN : o' < w.e + w.ys.length) :
    ∃ v, resFinAt C B r w (smul' w.μ (w.e * (r.d * denExcept B C.n C.n).natDegree + w.ys.length + 1)
      (w.elemSeries C B (w.e * (r.d * denExcept B C.n C.n).natDegree + w.ys.length + 1) r.c).1
      (Risch.GC.C2.sinvT w.μ (w.e * (r.d * denExcept B C.n C.n).natDegree + w.ys.length + 1)
        ((sevalQ w.μ (w.e * (r.d * denExcept B C.n C.n).natDegree + w.ys.length + 1) (r.d * denExcept B C.n C.n)
          (w.xs (w.e * (r.d * denExcept B C.n C.n).natDegree + w.ys.length + 1))).drop o'))) = some v := by
  have hμm := monic_of_lc pc.μlc
  set Qd := r.d * denExcept B C.n C.n with hQddef
  set N := w.ys.length with hN'
  set T := w.e * Qd.natDegree + N + 1 with hT
  set DenS := rhoW w (tp Qd) with hDenS
  have hdenA : Approx w.μ T (sevalQ w.μ T Qd (w.xs T)) DenS := approx_sevalQ hμm le_rfl _ (approx_xs w T)
  have hoe : o' ≤ w.e * Qd.natDegree := by
    by_contra h
    exact hne (coeff_rhoW_high w (tp Qd) o' (by rw [← CPolynomial.natDegree_toPoly]; omega))
  have hso : sord w.μ T (sevalQ w.μ T Qd (w.xs T)) = o' :=
    Risch.G5.K.sord_eq_of_coeff hμm (L := T) (fun k hk => hdenA k hk) h0 hne (by omega) (by omega)
  have hoT : o' < T := by omega
  simp only [resFinAt, ← hQddef, ← hN', ← hT, hso, hoT, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  split_ifs with hK hall
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exfalso
    apply hall
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨by omega, fun j hj => ?_⟩
    set den := sevalQ w.μ T Qd (w.xs T)
    set Dt := PowerSeries.mk fun j => PowerSeries.coeff (j + o') DenS with hDt
    have hdsh : Approx w.μ (T - o') (den.drop o') Dt := by
      intro j hj
      rw [hDt, PowerSeries.coeff_mk, ← hdenA (j + o') (by omega)]
      congr 1
      simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [add_comm]
    have hDt0 : PowerSeries.constantCoeff Dt ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDt, PowerSeries.coeff_mk, zero_add]; exact hne
    have hinv : Approx w.μ N (Risch.GC.C2.sinvT w.μ T (den.drop o')) Dt⁻¹ := by
      have := Risch.GC.C2.approx_sinvT' (μ := w.μ) hμm (T' := T - o') (T := T) (by omega)
        (fun k hk => hdsh k hk) hDt0 (by omega)
      exact fun k hk => this k (by omega)
    have hnumA := (elem_approx (B := B) hε hμm T (by omega) r.c).1
    have hq := approx_smul' hμm (T' := N) (T := T) (by omega) hnumA hinv
    have hq2 := approx_smul' hμm (T' := N) (T := T) (by omega) hq (fun k hk => hdsh k (by omega))
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hDt0, mul_one] at hq2
    rw [← ev_nred_eq_zero, ev_nred hμm, map_sub, hq2 j (by omega), hnumA j (by omega), sub_self]
    all_goals exact hμm

/-- **The run's reading exists** under the same hypotheses (`readFinC`'s `sord` is `o′`). -/
theorem readFinC_some {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hmax : BasisFacts C B mc) {r : BElt K} (hd : r.d ≠ 0) {π : (Poly K)}
    {w : (PlaceWK K W)} [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck S C B π w)
    {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε) (o' : ℕ)
    (h0 : ∀ j < o', PowerSeries.coeff j (rhoW w (tp (r.d * denExcept B C.n C.n))) = 0)
    (hne : PowerSeries.coeff o' (rhoW w (tp (r.d * denExcept B C.n C.n))) ≠ 0)
    (hN : o' < w.e + w.ys.length) :
    ∃ v, Risch.GK.C4.readFinC C B r w = some v := by
  have hμm := monic_of_lc pc.μlc
  set Qd := r.d * denExcept B C.n C.n
  set T := w.e * Qd.natDegree + w.ys.length + 1
  have hdenA : Approx w.μ T (sevalQ w.μ T Qd (w.xs T)) (rhoW w (tp Qd)) := approx_sevalQ hμm le_rfl _ (approx_xs w T)
  have hoe : o' ≤ w.e * Qd.natDegree := by
    by_contra h
    exact hne (coeff_rhoW_high w (tp Qd) o' (by rw [← CPolynomial.natDegree_toPoly]; omega))
  have hso : sord w.μ T (sevalQ w.μ T Qd (w.xs T)) = o' :=
    Risch.G5.K.sord_eq_of_coeff hμm (L := T) (fun k hk => hdenA k hk) h0 hne (by omega) (by omega)
  obtain ⟨v, hv⟩ := resFinAt_some hmax hd pc hε o' h0 hne hN
  refine ⟨v, ?_⟩
  unfold Risch.GK.C4.readFinC
  simp only []
  rw [hso]
  exact hv

end Risch.GK.GCInt
