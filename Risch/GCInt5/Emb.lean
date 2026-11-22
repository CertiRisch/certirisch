import Risch.GCInt5.Sound

/-!
# ADR 0035 (GI5a): GI5-S7c, the embedding form (ii″e) under `checkCurveG`

A refactor of ADR 0032's `embOver_fibre`, `GReal.embOver_badfin` and `GReal.embOver_inf`
(`Risch/GCInt/EmbedFib.lean`, `Risch/GCInt/GIS4.lean`) without their `NN w` conjunct, keeping the
embeddings' shape: over every root `α` of a listed fibre (and over `∞`) the `n` embeddings
`fσ a = lsub(λζ, E/e) ∘ φ_{i,θ}` are injective and over `τ`, and each `φ_{i,θ}` (from
`exists_witnessedPlace`/`Inf`) goes through the listed witness `(false, k, i)` (resp. `(true, 0, i)`).
ADR 0032's signed-off lemmas are unchanged.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

/-! ## The fibre's embeddings, with their shape -/

section Main

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]
  {D : Curve} [Fact (Irreducible D.toPolyK)] {Bd : OrderBasis} {mcd : MaxCert}
  (hmaxd : BasisFacts D Bd mcd) {fw : FibreW} (hfib : checkFibre D Bd fw = true)
  (Φ : FF inp.C ≃+* FF D) (P : ∀ i, rootsμ Ck fw i → DPlace Ck L)
  (hP : ∀ i θ, (P i θ).φ.comp R.toFF = ((lmap (ρθ hfib i θ)).comp (fibEps hfib i)).comp Φ.toRingHom)
  {E : ℕ} (hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E) (hE0 : 0 < E)

include hP hmaxd in
/-- **A witnessed fibre gives `n` distinct embeddings over each root of `π`, each a substitution
after a place through a listed witness** (`embOver_fibre` without `NN w`). -/
theorem embThrough_fibre (s : WSupp) (hDn : D.n = inp.C.n) (hn : 0 < inp.C.n)
    (hT : ∀ i θ, ∃ A ∈ s.idx, R.Through s A (P i θ)) (τ : Ck → (R.Kx →+* LaurentSeries Ck))
    (hτ : ∀ α₀ ∈ rootsπ Ck fw, ∀ a : FIdx fw α₀, (fσ hfib P hE hE0 a).comp (algebraMap R.Kx L) = τ α₀) :
    ∀ α₀ ∈ rootsπ Ck fw, R.EmbThrough s (τ α₀) := by
  classical
  have hr : 0 < fw.places.length := by
    by_contra h0
    have h2 := (checkFibre_spec hfib).2.1
    have hnil : fw.places = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hnil] at h2
    simp at h2; omega
  have hle : ∀ α₀ ∈ rootsπ Ck fw, Fintype.card (FIdx fw α₀) ≤ inp.C.n := fun α₀ hα =>
    card_FIdx_le R hmaxd hfib Φ P hP hE hE0 α₀ (τ α₀) (hτ α₀ hα)
  have hsum := sum_card_FIdx (Ck := Ck) hfib
  rw [hDn, ← card_rootsπ (Ck := Ck) hfib hr, mul_comm] at hsum
  have heq := all_eq_of_sum _ _ _ hle hsum
  intro α₀ hα
  let e := Fintype.equivFinOfCardEq (heq α₀ hα)
  refine ⟨fun i => fσ hfib P hE hE0 (e.symm i), ?_, fun i => hτ α₀ hα _, fun i => ?_⟩
  · exact (fσ_injective R hmaxd hfib Φ P hP hE hE0 α₀).comp e.symm.injective
  · obtain ⟨A, hA, hTA⟩ := hT (e.symm i).1 (e.symm i).θ
    exact ⟨A, hA, _, hTA, _, _, _, _, rfl⟩

end Main

/-! ## Listed indices and `Through` -/

section Index

lemma mem_idx_fin (s : WSupp) {k i : ℕ} (hk : k < s.fins.length)
    (hi : i < (s.fins.getD k default).places.length) : (false, k, i) ∈ s.idx := by
  simp only [WSupp.idx, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inl ⟨k, hk, i, hi, rfl⟩

lemma mem_idx_inf (s : WSupp) {i : ℕ} (hi : i < s.inf.places.length) : (true, 0, i) ∈ s.idx := by
  simp only [WSupp.idx, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr ⟨i, hi, rfl⟩

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)]

/-- A place through a finite witness `w` is `Through` any index whose witness is `w`. -/
lemma GReal.through_fin (s : WSupp) {k i : ℕ} {w : PlaceW} (hA : s.placeAt (false, k, i) = w)
    [hw : Fact (Irreducible (tp w.μ))] (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (ε : FF inp.C →+* LaurentSeries (Kμ w.μ)) (hε : IsExpansion inp.C w (RingEquiv.refl _) ε)
    (p : DPlace Ck L) (hp : p.φ.comp R.toFF = (lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε) :
    R.Through s (false, k, i) p := by
  subst hA
  exact ⟨θ, hθ, hw, ε, hε, hp⟩

/-- A place through a witness over `∞` is `Through` any index whose witness it is. -/
lemma GReal.through_inf (s : WSupp) {i : ℕ} {w : PlaceW} (hA : s.placeAt (true, 0, i) = w)
    [hw : Fact (Irreducible (tp w.μ))] (θ : Ck) (hθ : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)) (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    (p : DPlace Ck L)
    (hp : p.φ.comp R.toFF =
      ((lmap (AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ)).comp ε).comp (phiInf inp.C).toRingHom) :
    R.Through s (true, 0, i) p := by
  subst hA
  exact ⟨θ, hθ, hw, ε, hε, hp⟩

end Index

/-! ## The listed fibres and `∞` -/

section Listed

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)

theorem GReal.embThrough_badfin (c : GCert) (hc : checkCurveG inp c = true)
    [Fact (Irreducible inp.C.toPolyK)] {fw : FibreW} (hfw : fw ∈ c.s.fins) (α₀ : Ck)
    (hα₀ : α₀ ∈ rootsπ Ck fw) :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbThrough c.s (R.τfin α₀ k hk) := by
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
  obtain ⟨k, hk, hkfw⟩ := List.mem_iff_getElem.1 hfw
  have hT : ∀ i θ, ∃ A ∈ c.s.idx, R.Through c.s A (P i θ) := by
    intro i θ
    have := fact_irr_get hfib i
    have hlen : i.1 < (c.s.fins.getD k default).places.length := by
      rw [List.getD_eq_getElem _ _ hk, hkfw]; exact i.2
    have hpa : c.s.placeAt (false, k, i.1) = fw.places.get i := by
      simp only [WSupp.placeAt, Bool.false_eq_true, ite_false]
      rw [List.getD_eq_getElem _ _ hlen]
      simp only [List.getD_eq_getElem _ _ hk, hkfw, List.get_eq_getElem]
    exact ⟨(false, k, i.1), mem_idx_fin c.s hk hlen,
      R.through_fin c.s hpa θ.1 (mem_rootsμ hfib θ.2) (fibEps hfib i) (fibEps_spec hfib i) _ (hP i θ)⟩
  refine ⟨E, hE0, embThrough_fibre R hmax hfib (RingEquiv.refl _) P hP' hE hE0 c.s rfl
    (checkCurveG_n_pos hc) hT (fun α₀ => R.τfin α₀ E hE0) ?_ α₀ hα₀⟩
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

theorem GReal.embThrough_inf (c : GCert) (hc : checkCurveG inp c = true)
    [Fact (Irreducible inp.C.toPolyK)] :
    ∃ (k : ℕ) (hk : 0 < k), R.EmbThrough c.s (R.τinf k hk) := by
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
  have hT : ∀ i θ, ∃ A ∈ c.s.idx, R.Through c.s A (P i θ) := by
    intro i θ
    have := fact_irr_get hfib i
    have hpa : c.s.placeAt (true, 0, i.1) = c.s.inf.places.get i := by
      simp only [WSupp.placeAt, ite_true]
      rw [List.getD_eq_getElem _ _ i.2]; rfl
    exact ⟨(true, 0, i.1), mem_idx_inf c.s i.2,
      R.through_inf c.s hpa θ.1 (mem_rootsμ hfib θ.2) (fibEps hfib i) (fibEps_spec hfib i) _ (hP i θ)⟩
  refine ⟨E, hE0, embThrough_fibre R (checkMaxAt_basis hmaxd) hfib (phiInf inp.C) P hP' hE hE0 c.s rfl
    (checkCurveG_n_pos hc) hT (fun _ => R.τinf E hE0) ?_ 0 h0⟩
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

/-- **GI5-S7c. (ii″e), stated once under `checkCurveG`** (v4: brief check M-1). For every
listed finite fibre, every root `α` of its `π`, and `∞`: `K > 0` and `n` injective embeddings of
`L` over `τ_fin α K` (resp. `τ_inf K`), each `lsub ∘ q.φ` with `q` through a listed witness. It is a
fact about the checked support, not about an exit; GI5-S7 and GI5-S7b cite it. Proof: ADR 0032's
`GReal.embOver_badfin`/`embOver_inf` (`Risch/GCInt/GIS4.lean`) without their `NN w` conjunct,
with each `exists_witnessedPlace` place shown `Through` its index. -/
theorem GReal.listedEmb (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] (c : GCert)
    (hc : checkCurveG inp c = true) : R.ListedEmb c.s :=
  ⟨fun _ hfw α hα => R.embThrough_badfin c hc hfw α hα, R.embThrough_inf c hc⟩

end Listed

end Risch.GCInt
