import Risch.GK.C6c.SemHolds
import Risch.GK.GCInt.EmbedFib
import Risch.GK.GCInt.Complete
import Risch.GK.GCInt.GIS4
import Risch.GK.GCInt.ResInf
import Risch.GC.C6c.SemLiou

/-!
# ADR 0065 GK group 5 (over a constant field `K`): embeddings over every point (S5 `const_of_order_zero` over `K`)

Ported from `Risch/GC/C6c/SemLiouEmb.lean` and `Risch/GC/C6c/SemLiou.lean` (S5, S6), over `K` (ADR 0065 §28.49–§28.52,
route R): GI's closing step `GReal.mem_range_of_embeddings` (GK) with embeddings from C2's fibres over `K`
(`embOver_fibreAtK` at a point algebraic over `K`, `embOver_infAtK` at infinity; GK's `embOver_fibre`) and Hensel
places at a point transcendental over `K` (`embOver_transcK`). Internal, unsigned. The ℚ files are unchanged.

* `mem_range_of_NNK`: no poles at any `DPlace` ⇒ a constant;
* `const_of_order_zeroK` (S5), `elementary_iff_of_residueFree_K` (S6) for `AlgRealK` through `toGK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.Hyp Risch.Hyp.Laurent Risch.GC.K
open Risch.GCInt (DPlace lmap NN lsub)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicSLE (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section GI

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : GReal inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **One checked finite fibre gives embeddings over each root of its `π`** (GI's `embOver_badfin` without a
`GCert`). -/
theorem embOver_fibreAtK {B : OrderBasis K} {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts inp.C B mc) {fw : Risch.GC.K.FibreWK K Unit}
    (hfib : Risch.GC.K.checkFibreK (Risch.GK.C4.Sk K) inp.C B fw = true) (hn : 0 < inp.C.n) (α₀ : Ck) (hα₀ : α₀ ∈ rootsπ Ck fw) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α₀ k hk) w := by
  classical
  have hc1 : ∀ i, ev (fw.places.get i).μ (fw.places.get i).c ≠ 0 := fun i => by
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    intro h0
    have h := congrArg (ev (fw.places.get i).μ) pc.c_unit
    rw [Risch.GC.K.ev_nred (Risch.GC.K.monic_of_lc pc.μlc), map_mul, h0, zero_mul, map_one] at h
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
      ((tp (fw.places.get i).α).eval₂ (algebraMap K Ck) θ.1) +
      HahnSeries.single ((fw.places.get i).e : ℤ) (cval hfib i θ) := by
    intro i θ
    have := fact_irr_get hfib i
    rw [← R.toFF_xF, ← RingHom.comp_apply, hP' i θ, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.refl_apply,
      eps_xF_eq (fibEps_spec hfib i), map_add, Risch.GCInt.lmap_algebraMap, Risch.GCInt.lmap_single, ρθ_ev_α]
    rfl
  refine ⟨E, hE0, embOver_fibre R hmax hfib (RingEquiv.refl _) P hP' hE hE0 rfl
    hn w (fun i θ => hw _) (fun α₀ => R.τfin α₀ E hE0) ?_ α₀ hα₀⟩
  intro α₁ _ a
  refine R.Kx_hom_ext (fun c => ?_) ?_
  · rw [RingHom.comp_apply, R.τfin_C, show algebraMap R.Kx L (algebraMap Ck R.Kx c) =
      algebraMap Ck L c from rfl, fσ, RingHom.comp_apply, (P _ _).φ_C, Risch.GCInt.C_eq_algebraMap,
      Risch.GCInt.lsub_algebraMap]
  · rw [RingHom.comp_apply, R.τfin_x, show algebraMap R.Kx L (R.eψ RatFunc.X) = R.x from by
      rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X], fσ,
      RingHom.comp_apply, hPx]
    have hfilt := (Finset.mem_filter.1 a.2.1.2).2
    have hα : (tp (fw.places.get a.1).α).eval₂ (algebraMap K Ck) (FIdx.θ a).1 = α₁ := hfilt
    rw [hα]
    refine Risch.GCInt.lsub_shift_mono _ _ _ _ _ _ _ _ (Nat.div_mul_cancel (hE a.1)) ?_
    rw [mul_pow, lam_pow, (mem_nthRootsFinset (placeCheck_get hfib a.1).e_pos (1 : Ck)).1 a.2.2.2, mul_one,
      inv_mul_cancel₀ (cval_ne hfib _ _)]

/-- **The checked fibre over `t` of `C.atInf` gives embeddings over `x ↦ s⁻ᵏ`** (GI's `embOver_inf` without a
`GCert`). -/
theorem embOver_infAtK {Bi : OrderBasis K} {mci : MaxCert K} (hmaxd : Risch.GC.checkMaxAt inp.C.atInf Bi mci = true)
    {fw : Risch.GC.K.FibreWK K Unit} (hfib : Risch.GC.K.checkFibreK (Risch.GK.C4.Sk K) inp.C.atInf Bi fw = true) (hπ : fw.π = pXK) (hn : 0 < inp.C.n) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w := by
  classical
  have hc1 : ∀ i, ev (fw.places.get i).μ (fw.places.get i).c ≠ 0 := fun i => by
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    intro h0
    have h := congrArg (ev (fw.places.get i).μ) pc.c_unit
    rw [Risch.GC.K.ev_nred (Risch.GC.K.monic_of_lc pc.μlc), map_mul, h0, zero_mul, map_one] at h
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
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_xF, map_inv₀, map_inv₀,
      eps_t_eq (fibEps_spec hfib i) pc, Risch.GCInt.lmap_single]
    rfl
  have h0 : (0 : Ck) ∈ rootsπ Ck fw := by
    rw [rootsπ, Multiset.mem_toFinset, hπ, pXK, CPolynomial.X_toPoly, Polynomial.map_X, roots_X]
    exact Multiset.mem_singleton_self 0
  refine ⟨E, hE0, embOver_fibre R (Risch.GC.K.checkMaxAt_basis hmaxd) hfib (phiInf inp.C) P hP' hE hE0 rfl
    hn w (fun i θ => hw _) (fun _ => R.τinf E hE0) ?_ 0 h0⟩
  intro α₁ _ a
  refine R.Kx_hom_ext (fun c => ?_) ?_
  · rw [RingHom.comp_apply, R.τinf_C, show algebraMap R.Kx L (algebraMap Ck R.Kx c) =
      algebraMap Ck L c from rfl, fσ, RingHom.comp_apply, (P _ _).φ_C, Risch.GCInt.C_eq_algebraMap,
      Risch.GCInt.lsub_algebraMap]
  · rw [RingHom.comp_apply, R.τinf_x, show algebraMap R.Kx L (R.eψ RatFunc.X) = R.x from by
      rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X], fσ,
      RingHom.comp_apply, hPx]
    refine Risch.GCInt.lsub_inv_mono _ _ _ _ _ _ _ (Nat.div_mul_cancel (hE a.1)) ?_
    rw [mul_pow, lam_pow, (mem_nthRootsFinset (placeCheck_get hfib a.1).e_pos (1 : Ck)).1 a.2.2.2,
      mul_one, inv_mul_cancel₀ (cval_ne hfib _ _)]

/-- At a point transcendental over `ℚ`, `f(α, Y)` is separable: `f` is separable over `ℚ(x)` and `x ↦ α` extends to
a ring hom `ℚ(x) → Ck`. -/
theorem fAt_separable_of_transcK (α : Ck) (hα : Transcendental K α) : (fAt (inp := inp) α).Separable := by
  have hinj : nonZeroDivisors K[X] ≤ (nonZeroDivisors Ck).comap (eval₂RingHom (algebraMap K Ck) α) :=
    fun p hp => mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hp ((transcendental_iff.1 hα) p (by rw [aeval_def]; exact h0))
  set σ := RatFunc.liftRingHom _ hinj
  have hσ : σ.comp (algebraMap K[X] (RatFunc K)) = eval₂RingHom (algebraMap K Ck) α := RingHom.ext fun p => by
    have := RatFunc.liftRingHom_apply_div _ hinj p 1
    rw [map_one, div_one, map_one, div_one] at this
    exact this
  have hf : fAt (inp := inp) α = inp.C.toPolyK.map σ := by
    rw [fAt, Curve.toPolyK, Polynomial.map_map, hσ]
  rw [hf]
  exact (Fact.out : Irreducible inp.C.toPolyK).separable.map

/-- **At a transcendental point**: the `n` simple roots of `f(α, Y)` give `n` distinct Hensel embeddings over
`x ↦ α + t` (GI's `embOver_good`, with separability in place of the cover). -/
theorem embOver_transcK (α : Ck) (hα : Transcendental K α) (w : L) (hw : ∀ p : DPlace Ck L, NN (p.φ w)) :
    R.EmbOver (R.τfin α 1 one_pos) w := by
  classical
  have hsep := fAt_separable_of_transcK (inp := inp) α hα
  have hnd : (fAt (inp := inp) α).roots.Nodup := nodup_roots hsep
  set rts := (fAt (inp := inp) α).roots.toFinset
  have hrc : rts.card = inp.C.n := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, fAt_natDegree]
  let e := (Finset.equivFinOfCardEq hrc).symm
  have hroot : ∀ i, inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) (e i : Ck) = 0 := by
    intro i
    have := (e i).2
    rw [Multiset.mem_toFinset, mem_roots (fAt_monic α).ne_zero, IsRoot, fAt, eval_map] at this
    exact this
  have hder : ∀ i, (derivative inp.C.toPoly).eval₂ (Polynomial.eval₂RingHom (algebraMap K Ck) α) (e i : Ck) ≠ 0 := by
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
  · rw [RingHom.comp_apply, Risch.GCInt.NN_lsub_iff]
    exact hw _

end GI

section Fibres

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : GReal inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

open Risch.GK.C4 (Fk Sk FDk)

/-- **At an algebraic point** (over `K`): C2's fibre over `α`'s minimal polynomial over `K`. -/
theorem embOver_algK (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (α : Ck) (hα : IsAlgebraic K α) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) : ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α k hk) w := by
  obtain ⟨B, mc, -, hB⟩ := Risch.GC.R2.round2_total hn hl
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C (Fact.out) hn hl)
  have hmaxK : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure inp.C B mc hB
  have hint : IsIntegral K α := hα.isIntegral
  obtain ⟨π, hπ⟩ : ∃ π : Poly K, tp π = minpoly K α := ⟨_, CPolynomial.toPoly_mk_toImpl _⟩
  have hπm : π.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly, hπ]; exact minpoly.monic hint
  have hπi : Irreducible (tp π) := by rw [hπ]; exact minpoly.irreducible hint
  have hfK := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmaxK hspan π hπm hπi
  have hαr : α ∈ rootsπ Ck (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C B mc π) := by
    classical
    have hπ' : (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) inp.C B mc π).π = π := Risch.GK.C2.fibreC2_π _ _ _ _ _ _ π
    have hne : (tp π).map (algebraMap K Ck) ≠ 0 := by rw [hπ]; exact ((minpoly.monic hint).map _).ne_zero
    rw [rootsπ, Multiset.mem_toFinset, hπ', mem_roots hne, IsRoot, eval_map, hπ, ← aeval_def, minpoly.aeval]
  exact embOver_fibreAtK R hmaxK hfK (by omega) α hαr w hw

/-- **At infinity** (over `K`): C2's fibre over `t` on `C.atInf`. -/
theorem embOver_inf_K (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) : ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w := by
  have : Fact (Irreducible inp.C.atInf.toPolyK) := ⟨Risch.GC.R2.irreducible_atInf inp.C hl (Fact.out)⟩
  obtain ⟨Bi, mci, -, hBi⟩ := Risch.GC.R2.round2_total (C := inp.C.atInf) hn (Risch.GC.R2.atInf_low_length inp.C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr inp.C.atInf (Fact.out) hn (Risch.GC.R2.atInf_low_length inp.C))
  have hmaxI : Risch.GC.K.BasisFacts inp.C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure inp.C.atInf Bi mci hBi
  have hfK := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmaxI hspanI pXK (by simp [pXK])
    (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
        exact Polynomial.irreducible_X)
  exact embOver_infAtK R (Risch.GC.K.checkMaxAt_of_checkMax hBi) hfK
    (Risch.GK.C2.fibreC2_π _ _ _ _ _ _ pXK) (by omega) w hw

include R in
/-- **No poles at any `DPlace` ⇒ constant** (over `K`). -/
theorem mem_range_of_NNK (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (w : L)
    (hw : ∀ p : DPlace Ck L, NN (p.φ w)) : w ∈ (algebraMap Ck L).range := by
  refine R.mem_range_of_embeddings w (fun α => ?_) (embOver_inf_K R hn hl w hw)
  by_cases hα : IsAlgebraic K α
  · exact embOver_algK R hn hl α hα w hw
  · exact ⟨1, one_pos, embOver_transcK R α hα w hw⟩

end Fibres

section Semantic

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

include R in
/-- **S5 over `K`.** An element of order `0` at every `DPlace` is a constant. -/
theorem const_of_order_zeroK (hC : CHypK inp.C) (w : L) (hord : ∀ p : DPlace Ck L, (p.φ w).order = 0) :
    w′ = 0 := by
  obtain ⟨k, hk⟩ := mem_range_of_NNK (toGK R hC) hC.hn hC.hl w fun p => Or.inr (by rw [hord p])
  rw [← hk]
  exact R.const k

include R in
/-- **S6 over `K`.** If `g dx` has zero residue at every `DPlace`, `g` has an elementary integral (new constants
allowed) iff it has an antiderivative in `L`. -/
theorem elementary_iff_of_residueFree_K (hC : CHypK inp.C) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  constructor
  · intro he
    have hcomplete : ∀ w : L, w ≠ 0 → (∀ p : DPlace Ck L, True → (p.φ w).order = 0) → w′ = 0 :=
      fun w hw hord => const_of_order_zeroK R hC w fun p => hord p trivial
    exact Risch.GCInt.residueFree_of_family (fun _ => True) R.const R.constants hcomplete (fun p _ => h0 p) he
  · rintro ⟨v, hv⟩
    exact (Risch.hasElementaryIntegral_of_eq_deriv hv).anyConstants

end Semantic

end Risch.GK.C6c
