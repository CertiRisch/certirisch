import Risch.G0F.Eval
import Risch.G0.Param

/-!
# ADR 0031 (G0-F), stage F2: S3 `checkParamF_irreducible`, S4 `paramF_pins`

ADR 0009's `IsParam` (for `Yⁿ − A`) generalized to any `F ∈ k(x)[w]` of degree `n ≥ 1`
(`IsParamF`): `F(u, v) = 0` under `x ↦ u`, a coordinate `t = Σ cᵢ(u)·vⁱ`, and
`max(deg num u, deg den u) = n`. Then `F` is irreducible, `k(x)[w]/(F) ≃ k(t)`, and in any field a
root `y` of `F(x, ·)` pins the ring hom `k(t) → L` with `u ↦ x`, `v ↦ y`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Polynomial Risch.G0

section Core

variable {k : Type*} [Field k]

/-- **A checked general parametrization, in Mathlib's terms.** -/
structure IsParamF (F : (RatFunc k)[X]) (cs : List (RatFunc k)) (u v : RatFunc k)
    (hu : ¬∃ c, u = RatFunc.C c) : Prop where
  hn : 1 ≤ F.natDegree
  hF : F.eval₂ (substRF u hu).toRingHom v = 0
  hcoord : coordVal (substRF u hu).toRingHom cs v = RatFunc.X
  hdeg : max u.num.natDegree u.denom.natDegree = F.natDegree

variable {F : (RatFunc k)[X]} {cs : List (RatFunc k)} {u v : RatFunc k}
  {hu : ¬∃ c, u = RatFunc.C c}

theorem IsParamF.irreducible (h : IsParamF F cs u v hu) : Irreducible F := by
  set σ := substRF u hu
  set E := σ.fieldRange
  have hσX : σ RatFunc.X = u := substRF_X u hu
  have hE : E = IntermediateField.adjoin k {u} := by
    show σ.fieldRange = _
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
      Set.image_singleton, hσX]
  have hfin : Module.finrank E (RatFunc k) = F.natDegree := by
    rw [hE, RatFunc.finrank_eq_max_natDegree, h.hdeg]
  have : FiniteDimensional E (RatFunc k) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact h.hn)
  have htop : IntermediateField.adjoin E {v} = ⊤ := by
    have hS : (IntermediateField.adjoin E {v}).toSubfield = ⊤ := by
      apply subfield_top
      · intro c
        exact (IntermediateField.adjoin E {v}).algebraMap_mem ⟨RatFunc.C c, ⟨RatFunc.C c, by
          simp [σ, ← RatFunc.algebraMap_eq_C]⟩⟩
      · rw [← h.hcoord]
        unfold coordVal
        refine Subfield.list_sum_mem _ ?_
        intro z hz
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
        refine Subfield.mul_mem _ ?_ (Subfield.pow_mem _ ?_ _)
        · exact (IntermediateField.adjoin E {v}).algebraMap_mem ⟨σ p.1, ⟨p.1, rfl⟩⟩
        · exact IntermediateField.subset_adjoin E {v} (Set.mem_singleton v)
    ext z
    simp only [IntermediateField.mem_top, iff_true]
    have : z ∈ (IntermediateField.adjoin E {v}).toSubfield := hS ▸ Subfield.mem_top z
    exact this
  have hint : IsIntegral E v := Algebra.IsIntegral.isIntegral v
  have hdeg : (minpoly E v).natDegree = F.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top', hfin]
  -- `F` mapped to `E` along `σ : k(x) ≃ E`
  let φ₀ : RatFunc k →+* E :=
    { toFun := fun a => ⟨σ a, a, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hφinj : Function.Injective φ₀ := φ₀.injective
  have hφsurj : Function.Surjective φ₀ := by
    rintro ⟨z, a, rfl⟩
    exact ⟨a, rfl⟩
  let φ := RingEquiv.ofBijective φ₀ ⟨hφinj, hφsurj⟩
  set Q : E[X] := F.map φ₀
  have hF0 : F ≠ 0 := fun h0 => by have := h.hn; rw [h0, natDegree_zero] at this; omega
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff hφinj).mpr hF0
  have hQdeg : Q.natDegree = F.natDegree := natDegree_map_eq_of_injective hφinj F
  have hQv : aeval v Q = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap E (RatFunc k)).comp φ₀ = σ.toRingHom := by ext a; rfl
    rw [this]; exact h.hF
  obtain ⟨g, hg⟩ := minpoly.dvd E v hQv
  have hmin0 : minpoly E v ≠ 0 := minpoly.ne_zero hint
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hQ0 hg
  have hgdeg : g.natDegree = 0 := by
    have := natDegree_mul hmin0 hg0
    rw [← hg, hQdeg, hdeg] at this; omega
  have hgu : IsUnit g := by
    rw [eq_C_of_natDegree_eq_zero hgdeg] at hg0 ⊢
    exact isUnit_C.mpr (IsUnit.mk0 _ (fun h0 => hg0 (by rw [h0, map_zero])))
  have hQirr : Irreducible Q := by
    rw [hg]; exact (irreducible_mul_isUnit hgu).mpr (minpoly.irreducible hint)
  have hmap : Polynomial.mapEquiv φ F = Q := rfl
  rw [← MulEquiv.irreducible_iff (Polynomial.mapEquiv φ), hmap]
  exact hQirr

/-- `F` vanishes at `v` under `σ`. -/
lemma IsParamF.eval₂ (h : IsParamF F cs u v hu) : F.eval₂ (substRF u hu).toRingHom v = 0 := h.hF

/-- **The isomorphism** `k(x)[w]/(F) ≃+* k(t)`, `x ↦ u`, `w ↦ v`. -/
noncomputable def IsParamF.equiv (h : IsParamF F cs u v hu) :
    letI := Fact.mk h.irreducible
    AdjoinRoot F ≃+* RatFunc k :=
  letI := Fact.mk h.irreducible
  RingEquiv.ofBijective (AdjoinRoot.lift (substRF u hu).toRingHom v h.eval₂) ⟨RingHom.injective _, by
    have hS : (AdjoinRoot.lift (substRF u hu).toRingHom v h.eval₂).fieldRange = ⊤ := by
      apply subfield_top
      · intro c
        exact ⟨AdjoinRoot.of _ (RatFunc.C c), by
          rw [AdjoinRoot.lift_of]; exact substRF_C c⟩
      · refine ⟨coordVal (AdjoinRoot.of _) cs (AdjoinRoot.root _), ?_⟩
        rw [coordVal_map, AdjoinRoot.lift_root]
        convert h.hcoord using 2
        ext g; simp
    intro z
    have : z ∈ (AdjoinRoot.lift (substRF u hu).toRingHom v h.eval₂).fieldRange :=
      hS ▸ Subfield.mem_top z
    exact this⟩

lemma IsParamF.equiv_of (h : IsParamF F cs u v hu) (g : RatFunc k) :
    letI := Fact.mk h.irreducible
    h.equiv (AdjoinRoot.of _ g) = substRF u hu g := by
  simp [IsParamF.equiv]

lemma IsParamF.equiv_root (h : IsParamF F cs u v hu) :
    letI := Fact.mk h.irreducible
    h.equiv (AdjoinRoot.root _) = v := by
  simp [IsParamF.equiv, AdjoinRoot.lift_root]

/-- **Existence and uniqueness (S4's core).** In any field `L`, a ring hom `ev : k(x) → L` and a
root `y` of `F(ev x, ·)` (coefficients by `ev`) give exactly one ring hom `ρ : k(t) → L` with
`ρ u = ev X` and `ρ v = y` (both agree with `ev` on the constants automatically for `k = ℚ`; here
the agreement on constants is a hypothesis of uniqueness). -/
theorem IsParamF.exists_unique (h : IsParamF F cs u v hu) {L : Type*} [Field L]
    (ev : RatFunc k →+* L) (y : L) (hy : F.eval₂ ev y = 0)
    (hC : ∀ (ρ : RatFunc k →+* L) c, ρ (RatFunc.C c) = ev (RatFunc.C c)) :
    ∃! ρ : RatFunc k →+* L, ρ u = ev RatFunc.X ∧ ρ v = y := by
  let _ := Fact.mk h.irreducible
  let χ := AdjoinRoot.lift ev y hy
  have hsu : h.equiv.symm u = AdjoinRoot.of _ RatFunc.X := by
    rw [RingEquiv.symm_apply_eq, h.equiv_of, substRF_X]
  have hsv : h.equiv.symm v = AdjoinRoot.root _ := by
    rw [RingEquiv.symm_apply_eq, h.equiv_root]
  refine ⟨χ.comp h.equiv.symm.toRingHom, ⟨?_, ?_⟩, ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hsu]
    simp [χ, AdjoinRoot.lift_of]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hsv]
    simp [χ, AdjoinRoot.lift_root]
  · rintro ρ ⟨hu', hv'⟩
    -- `ρ ∘ equiv` agrees with `χ` on `of` (by `ρ ∘ σ = ev`, both fixing constants and `X`) and on
    -- `root`
    have hσ : ρ.comp (substRF u hu).toRingHom = ev := by
      refine ringHom_ext_RF (fun c => ?_) ?_
      · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substRF_C, hC]
      · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substRF_X, hu']
    have hext : ρ.comp h.equiv.toRingHom = χ := by
      refine AdjoinRoot.ringHom_ext (RingHom.ext fun g => ?_) ?_
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          h.equiv_of]
        rw [show ρ (substRF u hu g) = (ρ.comp (substRF u hu).toRingHom) g from rfl, hσ]
        simp [χ]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          h.equiv_root, hv']
        simp [χ, AdjoinRoot.lift_root]
    ext z
    have := congrArg (fun f => f (h.equiv.symm z)) hext
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at this
    rw [this]; rfl

end Core

/-! ## From `checkParamF` to `IsParamF` -/

section Bridge

/-- The factor's polynomial `Σ C(cᵢ)·wⁱ` over `ℚ(x)` (S3's). -/
noncomputable def polyF (Fl : List (Lvl 0)) : (RatFunc ℚ)[X] :=
  (Fl.zipIdx.map fun p => Polynomial.C (toR0 p.1) * Polynomial.X ^ p.2).sum

lemma polyFrom_coeff : ∀ (l : List (Lvl 0)) (n i : ℕ),
    ((l.zipIdx n).map fun (p : Lvl 0 × ℕ) => Polynomial.C (toR0 p.1) * Polynomial.X ^ p.2).sum.coeff i =
      if n ≤ i then toR0 (l.getD (i - n) 0) else 0
  | [], n, i => by split_ifs <;> simp
  | a :: l, n, i => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, coeff_add, coeff_C_mul_X_pow,
      polyFrom_coeff l (n + 1) i]
    by_cases h1 : i = n
    · subst h1; simp
    · by_cases h2 : n ≤ i
      · have h3 : n + 1 ≤ i := by omega
        simp only [h1, if_false, zero_add, h3, if_true, h2]
        rw [show i - n = (i - (n + 1)) + 1 by omega, List.getD_cons_succ]
      · simp only [h1, if_false, zero_add, h2, show ¬ (n + 1 ≤ i) by omega]

lemma polyF_coeff (Fl : List (Lvl 0)) (i : ℕ) : (polyF Fl).coeff i = toR0 (Fl.getD i 0) := by
  rw [polyF, polyFrom_coeff]; simp

/-- `degW` reads the last nonzero coefficient: beyond it every coefficient is `0`, and (when it
is positive) it is not `0`. -/
lemma degW_spec (Fl : List (Lvl 0)) :
    (∀ i, degW Fl < i → Fl.getD i 0 = 0) ∧ (1 ≤ degW Fl → Fl.getD (degW Fl) 0 ≠ 0) := by
  set t := Fl.reverse.takeWhile (· = 0)
  set dr := Fl.reverse.dropWhile (· = 0)
  have hsplit : Fl.reverse = t ++ dr := (List.takeWhile_append_dropWhile).symm
  have hFl : Fl = dr.reverse ++ t.reverse := by
    rw [← List.reverse_append, ← hsplit, List.reverse_reverse]
  have ht0 : ∀ x ∈ t, x = 0 := fun x hx => by
    have := List.mem_takeWhile_imp hx; simpa using this
  have hlen : Fl.length = dr.length + t.length := by
    rw [hFl]; simp
  have hdW : degW Fl = Fl.length - 1 - t.length := rfl
  have hzero : ∀ i, dr.length ≤ i → Fl.getD i 0 = 0 := by
    intro i hi
    rw [hFl, List.getD_append_right _ _ _ _ (by rw [List.length_reverse]; exact hi),
      List.length_reverse]
    by_cases h : i - dr.length < t.reverse.length
    · rw [List.getD_eq_getElem _ _ h]
      exact ht0 _ (List.mem_reverse.mp (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (by omega)]
  constructor
  · intro i hi
    apply hzero
    omega
  · intro h1
    have hpos : 0 < dr.length := by omega
    have hd : degW Fl = dr.length - 1 := by omega
    have hne : dr ≠ [] := List.ne_nil_of_length_pos hpos
    have hh := List.head_dropWhile_not (fun x : Lvl 0 => decide (x = 0)) hne
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
    rw [hd, hFl, List.getD_append _ _ _ _ (by rw [List.length_reverse]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega), List.getElem_reverse]
    have h00 : dr.length - 1 - (dr.length - 1) = 0 := by omega
    simp only [h00]
    have hhy : (List.dropWhile (fun x : Lvl 0 => decide (x = 0)) Fl.reverse).head hne = y := by
      simp only [show List.dropWhile (fun x : Lvl 0 => decide (x = 0)) Fl.reverse = dr from rfl, hy,
        List.head_cons]
    rw [hhy] at hh
    simp only [hy, List.getElem_cons_zero]
    simpa using hh

lemma natDegree_polyF (Fl : List (Lvl 0)) (h1 : 1 ≤ degW Fl) : (polyF Fl).natDegree = degW Fl := by
  obtain ⟨hz, hnz⟩ := degW_spec Fl
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyF_coeff, hz i (by exact_mod_cast hi), map_zero]
  · rw [polyF_coeff]
    intro h0
    exact hnz h1 (toR0_injective (by rw [h0, map_zero]))

lemma eval₂_polyF {L : Type*} [CommSemiring L] (f : RatFunc ℚ →+* L) (Fl : List (Lvl 0)) (y : L) :
    (polyF Fl).eval₂ f y = (Fl.zipIdx.map fun p => f (toR0 p.1) * y ^ p.2).sum := by
  rw [polyF, eval₂_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp

/-- A checked factor is a general parametrization in Mathlib's terms. -/
theorem checkParamF_isParamF {fa : Factor} (h : checkParamF fa = true) :
    ∃ hu : ¬∃ q, toR0 fa.X = RatFunc.C q,
      IsParamF (polyF fa.F) (fa.coord.map toR0) (toR0 fa.X) (toR0 fa.W) hu := by
  simp only [checkParamF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hF⟩, hcoord⟩, hdeg⟩ := h
  have hX : 1 ≤ degX fa.X := hdeg ▸ hn
  have hnat := natDegree_polyF fa.F hn
  refine ⟨not_const_of_degX fa.X hX, by rw [hnat]; exact hn, ?_, ?_, ?_⟩
  · rw [eval₂_polyF, ← map_zero toR0, ← hF, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [toR0_subst _ _ hX]
  · rw [coordVal_toR0, ← toR0_x, ← hcoord, evalCoord, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [toR0_subst _ _ hX]
  · rw [← degX_eq, hdeg, hnat]

end Bridge

section Statements

universe u

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S3 (a certified factor is irreducible).** `checkParamF` ⇒ `F` irreducible over `ℚ(x)`
(ADR 0009's G1b with `F` for `Yⁿ − a`). S4 needs only this (review L-3). -/
theorem checkParamF_irreducible {fa : Factor} (h : checkParamF fa = true) :
    Irreducible ((fa.F.zipIdx.map fun p => Polynomial.C (toR0 p.1) *
      Polynomial.X ^ p.2).sum : Polynomial (RatFunc ℚ)) := by
  obtain ⟨hu, hp⟩ := checkParamF_isParamF h
  exact hp.irreducible

/-- **S4 (the source equation pins `ρ`).** For a certified factor and any root `w` of `F(x, ·)`
in a realization, exactly one ring hom `ρ : ℚ(s) → L` has `ρ(X) = x` and `ρ(W) = w`; it sends
`s ↦ coord(x, w)`. (ADR 0009's `IsParam.realize` and `checkParam_unique`, with `F`.) -/
theorem paramF_pins {inp : G0FInput} {fa : Factor} (h : checkParamF fa = true)
    (R : G0FRealization inp C L) (w : L) (hw : fa.evalAt R.ev w = 0) :
    ∃! ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = w := by
  obtain ⟨hu, hp⟩ := checkParamF_isParamF h
  let e : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  have he : ∀ g, e g = toR0 g := fun _ => rfl
  let ev' : RatFunc ℚ →+* L := R.ev.comp e.symm.toRingHom
  have hev' : ∀ g, ev' (toR0 g) = R.ev g := fun g => by
    simp only [ev', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← he, RingEquiv.symm_apply_apply]
  have hy : (polyF fa.F).eval₂ ev' w = 0 := by
    rw [eval₂_polyF, ← hw, Factor.evalAt]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [hev']
  have hC : ∀ (ρ : RatFunc ℚ →+* L) c, ρ (RatFunc.C c) = ev' (RatFunc.C c) := fun ρ c => by
    have := RingHom.ext_rat (ρ.comp RatFunc.C) (ev'.comp RatFunc.C)
    exact congrArg (fun f => f c) this
  obtain ⟨ρ', ⟨hρu, hρv⟩, huniq⟩ := hp.exists_unique ev' w hy hC
  have hxX : ev' RatFunc.X = R.ev (Lvl.x 0) := by rw [← toR0_x, hev']
  refine ⟨ρ'.comp e.toRingHom, ⟨?_, ?_⟩, ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he, hρu, hxX]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he, hρv]
  · rintro ρ ⟨h1, h2⟩
    have := huniq (ρ.comp e.symm.toRingHom) ⟨by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← he,
        RingEquiv.symm_apply_apply, h1, hxX], by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← he,
        RingEquiv.symm_apply_apply, h2]⟩
    ext g
    have hg := congrArg (fun f => f (e g)) this
    simpa [RingHom.comp_apply] using hg

end Statements

end Risch.G0F
