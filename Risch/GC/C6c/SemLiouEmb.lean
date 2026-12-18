import Risch.GC.C6c.SemDefs

/-!
# ADR 0065 C6c-6 toward S5: embeddings over every point (class C)

GI's closing step `GReal.mem_range_of_embeddings` needs `n` distinct embeddings over every `x ↦ α + t` and over
`x ↦ t⁻¹`, pole-free at `w`. GI gets them from a `GCert`; class C has none, so they come from C2's fibres:

* `embOver_fibreAt`, `embOver_infAt`: GI's `embOver_badfin`/`embOver_inf` restated for one checked fibre (no `GCert`),
  for a `w` pole-free at every `DPlace`;
* `embOver_transc`: at a point `α` transcendental over `ℚ`, `f(α, Y)` is separable (`f` separable over `ℚ(x)`, and
  `x ↦ α` extends to `ℚ(x)`), so its `n` simple roots give `n` Hensel places (GI's `embOver_good` without a cover);
* `embOver_alg`: at an algebraic `α`, C2's fibre over `α`'s minimal polynomial (`checkFibre_fibreC2`, through `ofK`);
* `embOver_inf_C`: C2's fibre over `t` on `C.atInf`, through Round 2's basis of `C.atInf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.Hyp
open scoped Differential

local notation "tp" => CPolynomial.toPoly

section GI

variable {inp : GInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]

/-- **One checked finite fibre gives embeddings over each root of its `π`** (GI's `embOver_badfin` without a
`GCert`). -/
theorem embOver_fibreAt {B : OrderBasis} {mc : MaxCert} (hmax : BasisFacts inp.C B mc) {fw : FibreW}
    (hfib : checkFibre inp.C B fw = true) (hn : 0 < inp.C.n) (α₀ : Ck) (hα₀ : α₀ ∈ rootsπ Ck fw) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α₀ k hk) w := by
  classical
  have hc1 : ∀ i, ev (fw.places.get i).μ (fw.places.get i).c ≠ 0 := fun i => by
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    intro h0
    have h := congrArg (ev (fw.places.get i).μ) pc.c_unit
    rw [ev_nred (monic_of_checkIrrQZ pc.μIrr), map_mul, h0, zero_mul, map_one] at h
    exact zero_ne_one h
  choose P hP using fun (i : Fin fw.places.length) (θ : rootsμ Ck fw i) => by
    have := fact_irr_get hfib i
    exact R.exists_witnessedPlace (fibEps hfib i) (fibEps_spec hfib i) (hc1 i)
      (placeCheck_get hfib i).e_pos θ.1 (mem_rootsμ hfib θ.2)
  have hP' : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((lmap (ρθ hfib i θ)).comp (fibEps hfib i)).comp (RingEquiv.refl (FF inp.C)).toRingHom :=
    fun i θ => by rw [hP i θ]; rfl
  set E := ∏ i : Fin fw.places.length, (fw.places.get i).e
  have hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hE0 : 0 < E := Finset.prod_pos fun i _ => (placeCheck_get hfib i).e_pos
  have hPx : ∀ i θ, (P i θ).φ R.x = algebraMap Ck (LaurentSeries Ck)
      ((tp (fw.places.get i).α).eval₂ (algebraMap ℚ Ck) θ.1) +
      HahnSeries.single ((fw.places.get i).e : ℤ) (cval hfib i θ) := by
    intro i θ
    have := fact_irr_get hfib i
    rw [← R.toFF_xF, ← RingHom.comp_apply, hP' i θ, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.refl_apply,
      eps_xF_eq (fibEps_spec hfib i), map_add, lmap_algebraMap, lmap_single, ρθ_ev_α]
    rfl
  refine ⟨E, hE0, embOver_fibre R hmax hfib (RingEquiv.refl _) P hP' hE hE0 rfl
    hn w (fun i θ => hw _) (fun α₀ => R.τfin α₀ E hE0) ?_ α₀ hα₀⟩
  intro α₁ _ a
  refine R.Kx_hom_ext (fun c => ?_) ?_
  · rw [RingHom.comp_apply, R.τfin_C, show algebraMap R.Kx L (algebraMap Ck R.Kx c) =
      algebraMap Ck L c from rfl, fσ, RingHom.comp_apply, (P _ _).φ_C, GCInt.C_eq_algebraMap,
      lsub_algebraMap]
  · rw [RingHom.comp_apply, R.τfin_x, show algebraMap R.Kx L (R.eψ RatFunc.X) = R.x from by
      rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X], fσ,
      RingHom.comp_apply, hPx]
    have hfilt := (Finset.mem_filter.1 a.2.1.2).2
    have hα : (tp (fw.places.get a.1).α).eval₂ (algebraMap ℚ Ck) (FIdx.θ a).1 = α₁ := hfilt
    rw [hα]
    refine lsub_shift_mono _ _ _ _ _ _ _ _ (Nat.div_mul_cancel (hE a.1)) ?_
    rw [mul_pow, lam_pow, (mem_nthRootsFinset (placeCheck_get hfib a.1).e_pos (1 : Ck)).1 a.2.2.2, mul_one,
      inv_mul_cancel₀ (cval_ne hfib _ _)]

/-- **The checked fibre over `t` of `C.atInf` gives embeddings over `x ↦ s⁻ᵏ`** (GI's `embOver_inf` without a
`GCert`). -/
theorem embOver_infAt {Bi : OrderBasis} {mci : MaxCert} (hmaxd : checkMaxAt inp.C.atInf Bi mci = true)
    {fw : FibreW} (hfib : checkFibre inp.C.atInf Bi fw = true) (hπ : fw.π = pX) (hn : 0 < inp.C.n) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w := by
  classical
  have hc1 : ∀ i, ev (fw.places.get i).μ (fw.places.get i).c ≠ 0 := fun i => by
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    intro h0
    have h := congrArg (ev (fw.places.get i).μ) pc.c_unit
    rw [ev_nred (monic_of_checkIrrQZ pc.μIrr), map_mul, h0, zero_mul, map_one] at h
    exact zero_ne_one h
  choose P hP using fun (i : Fin fw.places.length) (θ : rootsμ Ck fw i) => by
    have := fact_irr_get hfib i
    exact R.exists_witnessedPlaceInf (fibEps hfib i) (fibEps_spec hfib i) (hc1 i)
      (placeCheck_get hfib i).e_pos θ.1 (mem_rootsμ hfib θ.2)
  have hP' : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((lmap (ρθ hfib i θ)).comp (fibEps hfib i)).comp (phiInf inp.C).toRingHom := fun i θ => hP i θ
  set E := ∏ i : Fin fw.places.length, (fw.places.get i).e
  have hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hE0 : 0 < E := Finset.prod_pos fun i _ => (placeCheck_get hfib i).e_pos
  have hPx : ∀ i θ, (P i θ).φ R.x = (HahnSeries.single ((fw.places.get i).e : ℤ) (cval hfib i θ))⁻¹ := by
    intro i θ
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    rw [hπ] at pc
    rw [← R.toFF_xF, ← RingHom.comp_apply, hP' i θ, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀, map_inv₀,
      eps_t_eq (fibEps_spec hfib i) pc, lmap_single]
    rfl
  have h0 : (0 : Ck) ∈ rootsπ Ck fw := by
    rw [rootsπ, Multiset.mem_toFinset, hπ, pX, CPolynomial.X_toPoly, Polynomial.map_X, roots_X]
    exact Multiset.mem_singleton_self 0
  refine ⟨E, hE0, embOver_fibre R (checkMaxAt_basis hmaxd) hfib (phiInf inp.C) P hP' hE hE0 rfl
    hn w (fun i θ => hw _) (fun _ => R.τinf E hE0) ?_ 0 h0⟩
  intro α₁ _ a
  refine R.Kx_hom_ext (fun c => ?_) ?_
  · rw [RingHom.comp_apply, R.τinf_C, show algebraMap R.Kx L (algebraMap Ck R.Kx c) =
      algebraMap Ck L c from rfl, fσ, RingHom.comp_apply, (P _ _).φ_C, GCInt.C_eq_algebraMap,
      lsub_algebraMap]
  · rw [RingHom.comp_apply, R.τinf_x, show algebraMap R.Kx L (R.eψ RatFunc.X) = R.x from by
      rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X], fσ,
      RingHom.comp_apply, hPx]
    refine lsub_inv_mono _ _ _ _ _ _ _ (Nat.div_mul_cancel (hE a.1)) ?_
    rw [mul_pow, lam_pow, (mem_nthRootsFinset (placeCheck_get hfib a.1).e_pos (1 : Ck)).1 a.2.2.2,
      mul_one, inv_mul_cancel₀ (cval_ne hfib _ _)]

/-- At a point transcendental over `ℚ`, `f(α, Y)` is separable: `f` is separable over `ℚ(x)` and `x ↦ α` extends to
a ring hom `ℚ(x) → Ck`. -/
theorem fAt_separable_of_transc (α : Ck) (hα : Transcendental ℚ α) : (fAt (inp := inp) α).Separable := by
  have hinj : nonZeroDivisors ℚ[X] ≤ (nonZeroDivisors Ck).comap (eval₂RingHom (algebraMap ℚ Ck) α) :=
    fun p hp => mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hp ((transcendental_iff.1 hα) p (by rw [aeval_def]; exact h0))
  set σ := RatFunc.liftRingHom _ hinj
  have hσ : σ.comp (algebraMap ℚ[X] (RatFunc ℚ)) = eval₂RingHom (algebraMap ℚ Ck) α := RingHom.ext fun p => by
    have := RatFunc.liftRingHom_apply_div _ hinj p 1
    rw [map_one, div_one, map_one, div_one] at this
    exact this
  have hf : fAt (inp := inp) α = inp.C.toPolyK.map σ := by
    rw [fAt, Curve.toPolyK, Polynomial.map_map, hσ]
  rw [hf]
  exact (Fact.out : Irreducible inp.C.toPolyK).separable.map

/-- **At a transcendental point**: the `n` simple roots of `f(α, Y)` give `n` distinct Hensel embeddings over
`x ↦ α + t` (GI's `embOver_good`, with separability in place of the cover). -/
theorem embOver_transc (α : Ck) (hα : Transcendental ℚ α) (w : L) (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    R.EmbOver (R.τfin α 1 one_pos) w := by
  classical
  have hsep := fAt_separable_of_transc (inp := inp) α hα
  have hnd : (fAt (inp := inp) α).roots.Nodup := nodup_roots hsep
  set rts := (fAt (inp := inp) α).roots.toFinset
  have hrc : rts.card = inp.C.n := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, fAt_natDegree]
  let e := (Finset.equivFinOfCardEq hrc).symm
  have hroot : ∀ i, inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ Ck) α) (e i : Ck) = 0 := by
    intro i
    have := (e i).2
    rw [Multiset.mem_toFinset, mem_roots (fAt_monic α).ne_zero, IsRoot, fAt, eval_map] at this
    exact this
  have hder : ∀ i, (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ Ck) α) (e i : Ck) ≠ 0 := by
    intro i
    have h1 : (fAt (inp := inp) α).eval₂ (RingHom.id Ck) (e i : Ck) = 0 := by
      rw [eval₂_id, fAt, eval_map]; exact hroot i
    have := hsep.eval₂_derivative_ne_zero (RingHom.id Ck) h1
    rwa [eval₂_id, fAt, derivative_map, eval_map] at this
  choose p Z hZ0 hpx hpy hpw using fun i => R.exists_henselPlace α (e i) (hroot i) (hder i)
  refine ⟨fun i => (lsub 1 one_ne_zero 1 one_pos).comp (p i).φ, ?_, fun i => ?_, fun i => ?_⟩
  · intro i j hij
    have h1 := RingHom.congr_fun hij R.y
    simp only [RingHom.comp_apply] at h1
    have h2 := (lsub (1 : Ck) one_ne_zero 1 one_pos).injective h1
    rw [hpy, hpy] at h2
    have h3 := congrArg (fun z : LaurentSeries Ck => z.coeff 0) h2
    simp only [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0] at h3
    exact e.injective (Subtype.ext h3)
  · rw [GReal.τfin, RingHom.comp_assoc, DPlace.φ_comp_Kx R (p i) (isTransc_shift α) (hpx i)]
  · rw [RingHom.comp_apply, NN_lsub_iff]
    exact hw _

end GI

section Fibres

variable {inp : GInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]

/-- A generic fibre as ℚ's `FibreW` (`ofK` on every place). -/
def fibOfK (fw : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) : FibreW :=
  ⟨fw.π, fw.places.map C4.ofK, fw.sep⟩

lemma toK_fibOfK (fw : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) :
    Risch.GC.K.FibreW.toK (fibOfK fw) = fw := by
  rcases fw with ⟨π, ps, sep⟩
  simp only [Risch.GC.K.FibreW.toK, fibOfK, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id ps]
  exact List.map_congr_left fun w _ => C4.toK_ofK w

lemma checkFibre_fibOfK {C : Curve} {B : OrderBasis}
    {fw : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)}
    (h : Risch.GC.K.checkFibreK Risch.GC.K.irrQZ C B fw = true) : checkFibre C B (fibOfK fw) = true := by
  rw [Risch.GC.K.checkFibre_toK, toK_fibOfK]; exact h

/-- **At an algebraic point**: C2's fibre over `α`'s minimal polynomial (Round 2's basis of `C`). -/
theorem embOver_alg (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (α : Ck) (hα : IsAlgebraic ℚ α) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) : ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α k hk) w := by
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C (Fact.out) hn hl)
  have hmaxK : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hmax : BasisFacts inp.C B mc := checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C B mc hB
  have hint : IsIntegral ℚ α := hα.isIntegral
  obtain ⟨π, hπ⟩ : ∃ π : PQ, tp π = minpoly ℚ α := ⟨_, CPolynomial.toPoly_mk_toImpl _⟩
  have hπm : π.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly, hπ]; exact minpoly.monic hint
  have hπi : Irreducible (tp π) := by rw [hπ]; exact minpoly.irreducible hint
  have hfK := C2.checkFibre_fibreC2 C4.F Risch.GC.K.irrQZ hB hmaxK hspan π hπm hπi
  have hfib := checkFibre_fibOfK hfK
  have hαr : α ∈ rootsπ Ck (fibOfK (C2.fibreC2 C4.F Risch.GC.K.irrQZ inp.C B mc π)) := by
    classical
    have hπ' : (fibOfK (C2.fibreC2 C4.F Risch.GC.K.irrQZ inp.C B mc π)).π = π := C2.fibreC2_π _ _ _ _ _ π
    have hne : (tp π).map (algebraMap ℚ Ck) ≠ 0 := by rw [hπ]; exact ((minpoly.monic hint).map _).ne_zero
    rw [rootsπ, Multiset.mem_toFinset, hπ', mem_roots hne, IsRoot, eval_map, hπ, ← aeval_def, minpoly.aeval]
  exact embOver_fibreAt R hmax hfib (by omega) α hαr w hw

/-- **At infinity**: C2's fibre over `t` on `C.atInf` (Round 2's basis of `C.atInf`). -/
theorem embOver_inf_C (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) : ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w := by
  have : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf inp.C hl (Fact.out)⟩
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total (C := inp.C.atInf) hn (Risch.GC.R2.atInf_low_length inp.C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf (Fact.out) hn (Risch.GC.R2.atInf_low_length inp.C))
  have hmaxI : Risch.GC.K.BasisFacts inp.C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have hfK := C2.checkFibre_fibreC2 C4.F Risch.GC.K.irrQZ hBi hmaxI hspanI pX (by simp [pX])
    (by rw [show CPolynomial.toPoly (pX : PQ) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  exact embOver_infAt R (Risch.GC.K.checkMaxAt_of_checkMax hBi) (checkFibre_fibOfK hfK)
    (C2.fibreC2_π _ _ _ _ _ pX) (by omega) w hw

include R in
/-- **No poles at any `DPlace` ⇒ constant**, on a curve of valid shape with `F` irreducible over `ℚ(x)`. -/
theorem mem_range_of_NN (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) : w ∈ (algebraMap Ck L).range := by
  refine R.mem_range_of_embeddings w (fun α => ?_) (embOver_inf_C R hn hl w hw)
  by_cases hα : IsAlgebraic ℚ α
  · exact embOver_alg R hn hl α hα w hw
  · exact ⟨1, one_pos, embOver_transc R α hα w hw⟩

end Fibres

end Risch.GC.C6c
