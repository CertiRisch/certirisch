import Risch.GCInt.EmbedFib

/-!
# ADR 0032 stage GI3: completeness and GI-S4

The witnessed fibres instantiated (`embOver_fibre`): at each listed finite fibre (`Φ = id`,
`τ = τ_fin α₀ E`) and at S9's fibre at infinity (`Φ = phiInf`, `τ = τ_inf E`); with the good fibres
(`embOver_good`) and the closing step (`mem_range_of_embeddings`), an element of order `0` at every
place of the family is a constant (`GReal.complete`). GI-S4 follows from `residueFree_of_family`
with the family's residues (`GReal.res_fam`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

/-- Ring homs out of `Ck(x)` agreeing on `Ck` and on `x` are equal. -/
lemma GReal.Kx_hom_ext {T : Type*} [Field T] {g h : R.Kx →+* T}
    (hC : ∀ c : Ck, g (algebraMap Ck R.Kx c) = h (algebraMap Ck R.Kx c))
    (hx : g (R.eψ RatFunc.X) = h (R.eψ RatFunc.X)) : g = h := by
  have hc : ∀ c : Ck, R.eψ (RatFunc.C c) = algebraMap Ck R.Kx c := fun c =>
    Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl)
  have : g.comp R.eψ.toRingHom = h.comp R.eψ.toRingHom :=
    Risch.G0.ringHom_ext_RF (fun c => by simpa [hc] using hC c) (by simpa using hx)
  refine RingHom.ext fun a => ?_
  have := RingHom.congr_fun this (R.eψ.symm a)
  simpa using this

lemma lsub_algebraMap (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (c : Ck) :
    lsub l hl k hk (algebraMap Ck (LaurentSeries Ck) c) = algebraMap Ck (LaurentSeries Ck) c := by
  rw [← C_eq_algebraMap, HahnSeries.C_apply, lsub_single, mul_zero, zpow_zero, one_mul]

/-- `τ_fin α₀ E` on `Ck` and on `x`. -/
lemma GReal.τfin_C (α₀ : Ck) (E : ℕ) (hE : 0 < E) (c : Ck) :
    R.τfin α₀ E hE (algebraMap Ck R.Kx c) = algebraMap Ck (LaurentSeries Ck) c := by
  have hc : R.eψ.symm (algebraMap Ck R.Kx c) = RatFunc.C c :=
    R.eψ.symm_apply_eq.2 (Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl))
  rw [GReal.τfin, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hc, Hyp.expand_C, lsub_algebraMap]

lemma GReal.τfin_x (α₀ : Ck) (E : ℕ) (hE : 0 < E) :
    R.τfin α₀ E hE (R.eψ RatFunc.X) =
      algebraMap Ck (LaurentSeries Ck) α₀ + HahnSeries.single (E : ℤ) 1 := by
  rw [GReal.τfin, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Hyp.expand_X, map_add, lsub_algebraMap, T,
    lsub_single, mul_one, one_zpow, mul_one]

lemma GReal.τinf_C (E : ℕ) (hE : 0 < E) (c : Ck) :
    R.τinf E hE (algebraMap Ck R.Kx c) = algebraMap Ck (LaurentSeries Ck) c := by
  have hc : R.eψ.symm (algebraMap Ck R.Kx c) = RatFunc.C c :=
    R.eψ.symm_apply_eq.2 (Subtype.ext (by rw [R.eψ_apply, R.ψ_C]; rfl))
  rw [GReal.τinf, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, hc, Hyp.expand_C, lsub_algebraMap]

lemma GReal.τinf_x (E : ℕ) (hE : 0 < E) :
    R.τinf E hE (R.eψ RatFunc.X) = (HahnSeries.single (E : ℤ) (1 : Ck))⁻¹ := by
  rw [GReal.τinf, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Hyp.expand_X, map_inv₀, T, lsub_single,
    mul_one, one_zpow, mul_one]

lemma lmap_single {K K' : Type*} [Field K] [Field K'] (ρ : K →+* K') (e : ℤ) (c : K) :
    lmap ρ (HahnSeries.single e c) = HahnSeries.single e (ρ c) := by
  ext n
  rw [lmap_coeff]
  by_cases h : n = e
  · subst h; simp
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, map_zero]

lemma C_eq_algebraMap' {K : Type*} [Field K] (c : K) :
    HahnSeries.C c = algebraMap K (LaurentSeries K) c := by
  rw [HahnSeries.algebraMap_apply']
  first
  | exact (HahnSeries.ofPowerSeries_C _).symm
  | simp [HahnSeries.ofPowerSeries_C]

lemma lmap_algebraMap {K K' : Type*} [Field K] [Field K'] (ρ : K →+* K') (c : K) :
    lmap ρ (algebraMap K (LaurentSeries K) c) = algebraMap K' (LaurentSeries K') (ρ c) := by
  rw [← C_eq_algebraMap', ← C_eq_algebraMap', HahnSeries.C_apply, HahnSeries.C_apply, lmap_single]

/-- A witnessed expansion's `x(t) = α + c tᵉ`, as a Laurent series. -/
lemma eps_xF_eq {D : Curve} [Fact (Irreducible D.toPolyK)] {w : PlaceW}
    [Fact (Irreducible (tp w.μ))] {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε) :
    ε (xF D) = algebraMap _ (LaurentSeries (Kμ w.μ)) (ev w.μ w.α) +
      HahnSeries.single (w.e : ℤ) (ev w.μ w.c) := by
  have hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (ev w.μ w.α) +
      PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e) := by
    rw [hε.1]; ext g; rw [HahnSeries.map_coeff]; rfl
  rw [hx, map_add, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_C, ← C_eq_algebraMap' (ev w.μ w.α)]
  simp only [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- `lsub(λζ, k)` of `α₀ + c tᵉ`, when `k e = E` and `(λζ)ᵉ c = 1`. -/
lemma lsub_shift_mono (α₀ c l : Ck) (hl : l ≠ 0) (e k E : ℕ) (hk : 0 < k) (hkE : k * e = E)
    (hlc : l ^ e * c = 1) :
    lsub l hl k hk (algebraMap Ck (LaurentSeries Ck) α₀ + HahnSeries.single (e : ℤ) c) =
      algebraMap Ck (LaurentSeries Ck) α₀ + HahnSeries.single (E : ℤ) 1 := by
  rw [map_add, lsub_algebraMap, lsub_single, zpow_natCast, hlc, ← hkE]
  push_cast; rfl

/-! ### The listed finite fibres -/

theorem GReal.embOver_badfin (c : GCert) (hc : checkCurveG inp c = true)
    [Fact (Irreducible inp.C.toPolyK)] {fw : FibreW} (hfw : fw ∈ c.s.fins) (α₀ : Ck)
    (hα₀ : α₀ ∈ rootsπ Ck fw) (w : L) (hw : ∀ p : DPlace Ck L, R.Fam c p → NN (p.φ w)) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α₀ k hk) w := by
  classical
  have hmax := checkMaxAt_basis (checkCurveG_max hc)
  have hs := checkCurveG_supp hc
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hs
  have hfib : checkFibre inp.C c.B fw = true := hs.1.1.1.2 fw hfw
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
  -- `φ_{i,θ}(x) = αᵢ(θ) + c tᵉ`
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
    (checkCurveG_n_pos hc) w (fun i θ => hw _ (Or.inl ?_)) (fun α₀ => R.τfin α₀ E hE0) ?_ α₀ hα₀⟩
  · rw [hPx]
    refine NN_add (NN_algebraMap _) (Or.inr ?_)
    rw [HahnSeries.order_single (cval_ne hfib i θ)]; positivity
  · intro α₁ _ a
    refine R.Kx_hom_ext (fun c => ?_) ?_
    · rw [RingHom.comp_apply, R.τfin_C, show algebraMap R.Kx L (algebraMap Ck R.Kx c) =
        algebraMap Ck L c from rfl, fσ, RingHom.comp_apply, (P _ _).φ_C, C_eq_algebraMap,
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

lemma lsub_inv_mono (c l : Ck) (hl : l ≠ 0) (e k E : ℕ) (hk : 0 < k) (hkE : k * e = E)
    (hlc : l ^ e * c = 1) :
    lsub l hl k hk (HahnSeries.single (e : ℤ) c)⁻¹ = (HahnSeries.single (E : ℤ) (1 : Ck))⁻¹ := by
  rw [map_inv₀, lsub_single, zpow_natCast, hlc, ← hkE]
  push_cast; rfl

/-! ### The fibre at infinity -/

theorem GReal.embOver_inf (c : GCert) (hc : checkCurveG inp c = true)
    [Fact (Irreducible inp.C.toPolyK)] (w : L) (hw : ∀ p : DPlace Ck L, R.Fam c p → NN (p.φ w)) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τinf k hk) w := by
  classical
  have hs := checkCurveG_supp hc
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hs
  have hmaxd : checkMaxAt inp.C.atInf c.Bi c.mci = true := hs.1.1.1.1.2
  have hfib : checkFibre inp.C.atInf c.Bi c.s.inf = true := hs.1.1.2
  have hπ : c.s.inf.π = pX := hs.1.2
  have hc1 : ∀ i, ev (c.s.inf.places.get i).μ (c.s.inf.places.get i).c ≠ 0 := fun i => by
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    intro h0
    have h := congrArg (ev (c.s.inf.places.get i).μ) pc.c_unit
    rw [ev_nred (monic_of_checkIrrQZ pc.μIrr), map_mul, h0, zero_mul, map_one] at h
    exact zero_ne_one h
  choose P hP using fun (i : Fin c.s.inf.places.length) (θ : rootsμ Ck c.s.inf i) => by
    have := fact_irr_get hfib i
    exact R.exists_witnessedPlaceInf (fibEps hfib i) (fibEps_spec hfib i) (hc1 i)
      (placeCheck_get hfib i).e_pos θ.1 (mem_rootsμ hfib θ.2)
  have hP' : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((lmap (ρθ hfib i θ)).comp (fibEps hfib i)).comp (phiInf inp.C).toRingHom := fun i θ => hP i θ
  set E := ∏ i : Fin c.s.inf.places.length, (c.s.inf.places.get i).e
  have hE : ∀ i : Fin c.s.inf.places.length, (c.s.inf.places.get i).e ∣ E := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hE0 : 0 < E := Finset.prod_pos fun i _ => (placeCheck_get hfib i).e_pos
  -- `φ_{i,θ}(x) = (c tᵉ)⁻¹`
  have hPx : ∀ i θ, (P i θ).φ R.x = (HahnSeries.single ((c.s.inf.places.get i).e : ℤ) (cval hfib i θ))⁻¹ := by
    intro i θ
    have := fact_irr_get hfib i
    have pc := placeCheck_get hfib i
    rw [hπ] at pc
    rw [← R.toFF_xF, ← RingHom.comp_apply, hP' i θ, RingHom.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, phiInf_xF, map_inv₀, map_inv₀,
      eps_t_eq (fibEps_spec hfib i) pc, lmap_single]
    rfl
  have h0 : (0 : Ck) ∈ rootsπ Ck c.s.inf := by
    rw [rootsπ, Multiset.mem_toFinset, hπ, pX, CPolynomial.X_toPoly, Polynomial.map_X, roots_X]
    exact Multiset.mem_singleton_self 0
  refine ⟨E, hE0, embOver_fibre R (checkMaxAt_basis hmaxd) hfib (phiInf inp.C) P hP' hE hE0 rfl
    (checkCurveG_n_pos hc) w (fun i θ => hw _ (Or.inr ?_)) (fun _ => R.τinf E hE0) ?_ 0 h0⟩
  · have := fact_irr_get hfib i
    exact ⟨c.s.inf.places.get i, List.get_mem _ _, this, fibEps hfib i, θ.1, mem_rootsμ hfib θ.2,
      fibEps_spec hfib i, hP' i θ⟩
  · intro α₁ _ a
    refine R.Kx_hom_ext (fun c => ?_) ?_
    · rw [RingHom.comp_apply, R.τinf_C, show algebraMap R.Kx L (algebraMap Ck R.Kx c) =
        algebraMap Ck L c from rfl, fσ, RingHom.comp_apply, (P _ _).φ_C, C_eq_algebraMap,
        lsub_algebraMap]
    · rw [RingHom.comp_apply, R.τinf_x, show algebraMap R.Kx L (R.eψ RatFunc.X) = R.x from by
        rw [show algebraMap R.Kx L (R.eψ RatFunc.X) = R.ψ RatFunc.X from rfl, R.ψ_X], fσ,
        RingHom.comp_apply, hPx]
      refine lsub_inv_mono _ _ _ _ _ _ _ (Nat.div_mul_cancel (hE a.1)) ?_
      rw [mul_pow, lam_pow, (mem_nthRootsFinset (placeCheck_get hfib a.1).e_pos (1 : Ck)).1 a.2.2.2,
        mul_one, inv_mul_cancel₀ (cval_ne hfib _ _)]

/-! ### Completeness -/

lemma checkCurveG_cover {c : GCert} (hc : checkCurveG inp c = true) : checkCover inp.C c.s c.cov = true := by
  simp only [checkCurveG, Bool.and_eq_true] at hc; exact hc.2

/-- **"No zeros or poles at the family ⇒ constant"** (GI3). -/
theorem GReal.complete (c : GCert) (hc : checkCurveG inp c = true) :
    letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
    ∀ w : L, w ≠ 0 → (∀ p : DPlace Ck L, R.Fam c p → (p.φ w).order = 0) → w′ = 0 := by
  letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  intro w _ hord
  have hw : ∀ p : DPlace Ck L, R.Fam c p → NN (p.φ w) := fun p hp => by
    by_cases h0 : p.φ w = 0
    · exact Or.inl h0
    · exact Or.inr (by rw [hord p hp])
  have hfin : ∀ α : Ck, ∃ (k : ℕ) (hk : 0 < k), R.EmbOver (R.τfin α k hk) w := by
    intro α
    by_cases hgood : ∀ fw ∈ c.s.fins, (CPolynomial.toPoly fw.π).eval₂ (algebraMap ℚ Ck) α ≠ 0
    · exact ⟨1, one_pos, R.embOver_good c (checkCurveG_valid hc) (checkCurveG_cover hc) α hgood w hw⟩
    · push Not at hgood
      obtain ⟨fw, hfw, hπα⟩ := hgood
      have hs := checkCurveG_supp hc
      simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hs
      have hfib : checkFibre inp.C c.B fw = true := hs.1.1.1.2 fw hfw
      have hα : α ∈ rootsπ Ck fw := by
        classical
        by_cases hr : 0 < fw.places.length
        · have pc := placeCheck_get hfib ⟨0, hr⟩
          rw [rootsπ, Multiset.mem_toFinset, mem_roots ((monic_of_checkIrrQZ pc.πIrr).map _).ne_zero,
            IsRoot, eval_map]
          exact hπα
        · have h2 := (checkFibre_spec hfib).2.1
          have hnil : fw.places = [] := List.length_eq_zero_iff.1 (by omega)
          rw [hnil] at h2; simp at h2
          exact absurd h2 (checkCurveG_n_pos hc).ne
      exact R.embOver_badfin c hc hfw α hα w hw
  obtain ⟨k, hk⟩ := R.mem_range_of_embeddings w hfin (R.embOver_inf c hc w hw)
  rw [← hk]; exact R.const k

/-! ## GI-S4 -/

/-- **GI-S4 (GI2 + GI3), residue-free Liouville on a general curve.** With a checked curve, a
remainder `r` with no finite poles of `r dx` (`checkNil`) and no residue at the places over `∞`
(`checkResInf`): if `r` has an elementary integral (new constants allowed), it has an antiderivative
in `L`. -/
theorem residueFree_algebraic (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) (hn : checkNil inp.C c.mc c.hw.r c.k c.Q = true)
    (hi : checkResInf inp.C c = true)
    (he : HasElementaryIntegralAnyConstants L (R.eVal c.B c.hw.r)) :
    ∃ v : L, v′ = R.eVal c.B c.hw.r := by
  letI : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  exact residueFree_of_family (R.Fam c) R.const R.constants (R.complete c hc) (R.res_fam c hc hh hn hi) he

end Risch.GCInt
