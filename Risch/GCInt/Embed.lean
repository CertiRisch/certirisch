import Risch.GCInt.Complete

/-!
# ADR 0032 stage GI3: the family's embeddings, at the good fibres

Off the listed fibres (`∀ k, πₖ(α) ≠ 0`), `f(α, Y)` has `n` distinct roots (`cover_fy_ne`: every root
is simple), and the `n` Hensel places through them are `n` distinct embeddings over `x ↦ α + t`
(`GReal.embOver_good`), pole-free at any `w` of order `0` at the family.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- A place is determined on `Ck(x)` by the image of `x`. -/
lemma DPlace.φ_comp_Kx (p : DPlace Ck L) {s : LaurentSeries Ck} (hs : IsTransc s) (hx : p.φ R.x = s) :
    p.φ.comp (algebraMap R.Kx L) = (expand s hs).comp R.eψ.symm.toRingHom := by
  have h : (p.φ.comp (algebraMap R.Kx L)).comp R.eψ.toRingHom = expand s hs := by
    refine Risch.G0.ringHom_ext_RF (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [show algebraMap R.Kx L (R.eψ (RatFunc.C c)) = R.ψ (RatFunc.C c) from rfl, R.ψ_C, p.φ_C,
        Hyp.expand_C, C_eq_algebraMap]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X, hx, Hyp.expand_X]
  refine RingHom.ext fun a => ?_
  have := RingHom.congr_fun h (R.eψ.symm a)
  simpa using this

/-- `f(α, Y)` over `Ck`. -/
noncomputable def fAt (α : Ck) : Ck[X] := inp.C.toPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ Ck) α)

lemma fAt_monic (α : Ck) : (fAt (inp := inp) α).Monic := (toPoly_monic' inp.C).map _

lemma fAt_natDegree (α : Ck) : (fAt (inp := inp) α).natDegree = inp.C.n := by
  rw [fAt, (toPoly_monic' inp.C).natDegree_map, toPoly_natDegree']

/-- Off the listed fibres, `f(α, Y)` has `n` distinct roots. -/
lemma card_roots_fAt {s : WSupp} {w : CoverW} (hv : inp.C.low.length = inp.C.n)
    (hcov : checkCover inp.C s w = true) (α : Ck)
    (hα : ∀ fw ∈ s.fins, (CPolynomial.toPoly fw.π).eval₂ (algebraMap ℚ Ck) α ≠ 0) :
    (fAt (inp := inp) α).roots.Nodup ∧ (fAt (inp := inp) α).roots.card = inp.C.n := by
  classical
  have h0 : fAt (inp := inp) α ≠ 0 := (fAt_monic α).ne_zero
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun β => ?_, ?_⟩
  · rw [count_roots]
    by_contra hlt
    push Not at hlt
    obtain ⟨hr, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot h0).1 hlt
    rw [IsRoot, fAt, eval_map] at hr
    rw [IsRoot, fAt, derivative_map, eval_map] at hd
    exact cover_fy_ne hv hcov α β hr hα hd
  · rw [IsAlgClosed.card_roots_eq_natDegree, fAt_natDegree]

/-- **The good fibres:** `n` distinct embeddings over `x ↦ α + t`, pole-free at `w`. -/
theorem GReal.embOver_good [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hv : inp.C.low.length = inp.C.n) (hcov : checkCover inp.C c.s c.cov = true) (α : Ck)
    (hα : ∀ fw ∈ c.s.fins, (CPolynomial.toPoly fw.π).eval₂ (algebraMap ℚ Ck) α ≠ 0) (w : L)
    (hw : ∀ p : DPlace Ck L, R.Fam c p → NN (p.φ w)) :
    R.EmbOver (R.τfin α 1 one_pos) w := by
  classical
  obtain ⟨hnd, hcard⟩ := card_roots_fAt hv hcov α hα
  set rts := (fAt (inp := inp) α).roots.toFinset
  have hrc : rts.card = inp.C.n := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  let e := (Finset.equivFinOfCardEq hrc).symm
  have hroot : ∀ i, inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ Ck) α) (e i : Ck) = 0 := by
    intro i
    have := (e i).2
    rw [Multiset.mem_toFinset, mem_roots (fAt_monic α).ne_zero, IsRoot, fAt, eval_map] at this
    exact this
  choose p Z hZ0 hpx hpy hpw using fun i => R.exists_henselPlace_of_cover hv hcov α hα (e i) (hroot i)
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
    refine hw _ (Or.inl ?_)
    rw [hpx i]
    exact NN_add (NN_algebraMap α) (Or.inr (by rw [order_T]; norm_num))

end Risch.GCInt
