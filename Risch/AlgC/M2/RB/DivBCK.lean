import Risch.AlgC.M2.RB.BCK
import Risch.AlgC.M2.PlaceOver

/-!
# ADR 0058 part B, B5: `divBCK`, the relative base change of divisors (M2-D12, M2-S7Kc)

Part A's `DivBC.lean` one level up (`K → K'` along `ι`). `C'` is any curve over `K'`: a place `Q'`
of `C'` lies over a place `Q` of `C` with index `e` (`LiesOverK`) when some ring hom
`ιF : FF C → FF C'` with `x ↦ x`, `y ↦ y`, `c ↦ ι c` (`RelMapK`; unique, `ffHom_extK`) has
`v_{Q'} ∘ ιF = v_Q^e`, `e ≥ 1`. If no such `ιF` exists, nothing lies over anything and `divBCK` is `0`.

* `place_pow_injK`, `exists_uniformizerK` (part A's, over `K`);
* `liesOverK_unique`, `finite_liesOverK`;
* **M2-D12 `divBCK`'s body**: `Q' ↦ e·D(Q)` when `Q'` lies over `Q` with index `e`, else `0`;
* **M2-S7Kc `divBCK_spec`** (signed text verbatim).
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

set_option linter.unusedSectionVars false

section OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma val_xF_le_oneK (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    Risch.GC.K.Place.val C (.inl v) (xF C) ≤ 1 := by
  rw [Risch.GC.K.Place.val, xF_eq_algebraMapK]
  exact v.valuation_le_one _

lemma one_lt_val_xFK (w : Risch.GC.K.InfPlace C) : 1 < Risch.GC.K.Place.val C (.inr w) (xF C) := by
  rw [Risch.GC.K.Place.val, Risch.GC.K.phiInf_xF, map_inv₀]
  have hx := xF_eq_algebraMapK C.atInf
  have hlt : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
    rw [hx]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
  have hne : w.1.valuation (FF C.atInf) (xF C.atInf) ≠ 0 := by
    rw [Valuation.ne_zero_iff, hx]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (Risch.GC.K.OC C.atInf) (FF C.atInf))).2 ?_
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C.atInf))).2 X_ne_zero
  exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hne, hlt⟩

/-- Place values over `K` agree up to powers only for equal places, with equal powers. -/
lemma place_pow_injK (P P' : Risch.GC.K.Place C) {e e' : ℕ} (he : 1 ≤ e) (he' : 1 ≤ e')
    (h : ∀ z : FF C, Risch.GC.K.Place.val C P z ^ e = Risch.GC.K.Place.val C P' z ^ e') :
    P = P' ∧ e = e' := by
  rcases P with v | w <;> rcases P' with v' | w'
  · obtain ⟨rfl, rfl⟩ := pow_val_inj (F := FF C) v v' he he' h
    exact ⟨rfl, rfl⟩
  · exfalso
    have h1 := h (xF C)
    have hl : Risch.GC.K.Place.val C (.inl v) (xF C) ^ e ≤ 1 := pow_le_one' (val_xF_le_oneK C v) e
    have hr : 1 < Risch.GC.K.Place.val C (.inr w') (xF C) ^ e' :=
      one_lt_pow₀ (one_lt_val_xFK C w') (by omega)
    rw [h1] at hl
    exact absurd hl (not_le.2 hr)
  · exfalso
    have h1 := h (xF C)
    have hl : Risch.GC.K.Place.val C (.inl v') (xF C) ^ e' ≤ 1 := pow_le_one' (val_xF_le_oneK C v') e'
    have hr : 1 < Risch.GC.K.Place.val C (.inr w) (xF C) ^ e :=
      one_lt_pow₀ (one_lt_val_xFK C w) (by omega)
    rw [← h1] at hl
    exact absurd hl (not_le.2 hr)
  · have h' : ∀ z : FF C.atInf,
        w.1.valuation (FF C.atInf) z ^ e = w'.1.valuation (FF C.atInf) z ^ e' := fun z => by
      have := h ((Risch.GC.K.phiInf C).symm z)
      simpa only [Risch.GC.K.Place.val, RingEquiv.apply_symm_apply] using this
    obtain ⟨hw, rfl⟩ := pow_val_inj (F := FF C.atInf) w.1 w'.1 he he' h'
    exact ⟨congrArg Sum.inr (Subtype.ext hw), rfl⟩

/-- A uniformizer at each place over `K`. -/
lemma exists_uniformizerK (P : Risch.GC.K.Place C) :
    ∃ z : FF C, Risch.GC.K.Place.val C P z = WithZero.exp (-1) := by
  rcases P with v | w
  · exact v.valuation_exists_uniformizer (FF C)
  · obtain ⟨π, hπ⟩ := w.1.valuation_exists_uniformizer (FF C.atInf)
    exact ⟨(Risch.GC.K.phiInf C).symm π,
      by simp only [Risch.GC.K.Place.val, RingEquiv.apply_symm_apply, hπ]⟩

end OverK

section LiesOverK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)] (C' : Curve K')
  [Fact (Irreducible C'.toPolyK)]

/-- `ιF : FF C → FF C'` extends `ι` and fixes `x`, `y`. -/
def RelMapK (ιF : FF C →+* FF C') : Prop :=
  ιF (xF C) = xF C' ∧ ιF (yF C) = yF C' ∧ ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c)

variable {ι C C'} in
lemma relMapK_unique {ιF ιF' : FF C →+* FF C'} (h : RelMapK ι C C' ιF) (h' : RelMapK ι C C' ιF') :
    ιF = ιF' :=
  ffHom_extK C _ _ (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
    (fun c => (h.2.2 c).trans (h'.2.2 c).symm)

/-- `Q'` lies over `Q` with index `e`: `v_{Q'} ∘ ιF = v_Q^e`, `e ≥ 1`, through the map `ιF`. -/
def LiesOverK (Q' : Risch.GC.K.Place C') (Q : Risch.GC.K.Place C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∃ ιF : FF C →+* FF C', RelMapK ι C C' ιF ∧
    ∀ z : FF C, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z ^ e

variable {ι C C'} in
lemma liesOverK_unique {Q' : Risch.GC.K.Place C'} {Q Q₁ : Risch.GC.K.Place C} {e e₁ : ℕ}
    (h : LiesOverK ι C C' Q' Q e) (h₁ : LiesOverK ι C C' Q' Q₁ e₁) : Q = Q₁ ∧ e = e₁ := by
  obtain ⟨he, ιF, hF, hv⟩ := h
  obtain ⟨he₁, ιF₁, hF₁, hv₁⟩ := h₁
  obtain rfl := relMapK_unique hF hF₁
  exact place_pow_injK C Q Q₁ he he₁ fun z => (hv z).symm.trans (hv₁ z)

lemma finite_liesOverK (Q : Risch.GC.K.Place C) :
    {Q' : Risch.GC.K.Place C' | ∃ e, LiesOverK ι C C' Q' Q e}.Finite := by
  classical
  by_cases hex : ∃ ιF : FF C →+* FF C', RelMapK ι C C' ιF
  · obtain ⟨ιF, hF⟩ := hex
    obtain ⟨z, hz⟩ := exists_uniformizerK C Q
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h0 : Risch.GC.K.Place.val C Q 0 = 0 := by
        rcases Q with v | w <;> simp [Risch.GC.K.Place.val]
      rw [h0] at hz
      exact WithZero.zero_ne_coe hz
    refine (finite_val_ne_one C' ((map_ne_zero_iff _ ιF.injective).2 hz0)).subset ?_
    rintro Q' ⟨e, he1, ιF', hF', he⟩
    obtain rfl := relMapK_unique hF' hF
    simp only [Set.mem_setOf_eq]
    rw [he, hz, ← WithZero.exp_nsmul]
    intro h1
    rw [← WithZero.exp_zero, WithZero.exp_inj] at h1
    simp at h1
    omega
  · refine Set.finite_empty.subset ?_
    rintro Q' ⟨e, -, ιF, hF, -⟩
    exact absurd ⟨ιF, hF⟩ hex

/-- The places of `C'` over the support of `D`. -/
noncomputable def bcSuppK (D : Risch.GC.K.Divisor C) : Finset (Risch.GC.K.Place C') :=
  (Set.Finite.biUnion (s := (D.support : Set (Risch.GC.K.Place C))) D.support.finite_toSet
    fun Q _ => finite_liesOverK ι C C' Q).toFinset

open Classical in
/-- `Q' ↦ e·D(Q)` if `Q'` lies over `Q` with index `e`, else `0`. -/
noncomputable def divBCFunK (D : Risch.GC.K.Divisor C) (Q' : Risch.GC.K.Place C') : ℤ :=
  if h : ∃ Q e, LiesOverK ι C C' Q' Q e then (h.choose_spec.choose : ℤ) * D h.choose else 0

lemma divBCFunK_mem (D : Risch.GC.K.Divisor C) (Q' : Risch.GC.K.Place C')
    (h : divBCFunK ι C C' D Q' ≠ 0) : Q' ∈ bcSuppK ι C C' D := by
  classical
  unfold divBCFunK at h
  split_ifs at h with hex
  · simp only [bcSuppK, Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe,
      Finsupp.mem_support_iff]
    exact ⟨hex.choose, right_ne_zero_of_mul h, hex.choose_spec.choose, hex.choose_spec.choose_spec⟩
  · exact absurd rfl h

lemma divBCFunK_eq (D : Risch.GC.K.Divisor C) {Q' : Risch.GC.K.Place C'} {Q : Risch.GC.K.Place C}
    {e : ℕ} (h : LiesOverK ι C C' Q' Q e) : divBCFunK ι C C' D Q' = (e : ℤ) * D Q := by
  classical
  have hex : ∃ Q e, LiesOverK ι C C' Q' Q e := ⟨Q, e, h⟩
  unfold divBCFunK
  rw [dif_pos hex]
  obtain ⟨hQ, he⟩ := liesOverK_unique hex.choose_spec.choose_spec h
  rw [he, hQ]

end LiesOverK

/-- **M2-D12 (new; D1). Relative base change of divisors** `K → K'` along `ι : K →+* K'`: at a
place `Q'` over `Q` with index `e`, `e·D(Q)` (M2-D10 over `K`). Body: S5c's, pinned by M2-S7Kc
(review 2's M-2). -/
noncomputable def divBCK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (D : Risch.GC.K.Divisor C) :
    Risch.GC.K.Divisor C' :=
  Finsupp.onFinset (bcSuppK ι C C' D) (divBCFunK ι C C' D) (divBCFunK_mem ι C C' D)

/-- **M2-S7Kc (new; `divBC_spec` (part A's M2-S7b) relative to `K ⊆ K'`; review 2's M-2: `divBCK`'s
defining property).** At a `K'`-place `Q'` over the `K`-place `Q` with index `e`, through any map `ιF` of function
fields extending `ι` and fixing `x`, `y`: `divBCK D Q' = e·D(Q)`. With M2-S7Kd this pins `divBCK`
(`divBCK := 0` fails it at any `Q'` over a `Q` with `D(Q) ≠ 0`). -/
theorem divBCK_spec {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (ιF : FF C →+* FF C') (hx : ιF (xF C) = xF C') (hy : ιF (yF C) = yF C')
    (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c))
    (D : Risch.GC.K.Divisor C) (Q' : Risch.GC.K.Place C') (Q : Risch.GC.K.Place C) (e : ℕ) (he : 1 ≤ e)
    (hQ : ∀ z : FF C, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z ^ e) :
    divBCK ι C C' D Q' = (e : ℤ) * D Q := by
  rw [divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι C C' D ⟨he, ιF, ⟨hx, hy, hc⟩, hQ⟩]

end Risch.AlgC.M2
