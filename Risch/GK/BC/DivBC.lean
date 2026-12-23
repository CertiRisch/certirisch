import Risch.GK.BC.BCMap
import Risch.AlgC.M2.FinSupp
import Risch.AlgC.M2.ValPow

/-!
# ADR 0065 GK group 4: lying over along `φ : K₀ →+* K` (generic part of `Risch/AlgC/M2/DivBC.lean`)

`LiesOver φ C Q P e`: the place `Q` of `mapC φ C` lies over the place `P` of `C` with index `e ≥ 1`
(`v_Q ∘ bcMap φ C = v_P^e`), on the generic places `Risch.GC.K.Place`; `liesOver_unique`. The ℚ file's `LiesOver`
(on ℚ's `Place.val`, equal to the generic one by `Risch.K0.Wrap.placeVal_eq`) is its instance at `Rat.castHom K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.BC

open Polynomial CompPoly Risch.GC IsDedekindDomain

/-! ### Powers of valuations at height-one primes -/

section Pow

variable {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F] [IsFractionRing A F]

lemma pow_lt_one_iff_of_le_one {x : WithZero (Multiplicative ℤ)} (hx : x ≤ 1) {e : ℕ} (he : 1 ≤ e) :
    x ^ e < 1 ↔ x < 1 := by
  constructor
  · intro h
    rcases lt_or_eq_of_le hx with h' | rfl
    · exact h'
    · simp at h
  · intro h
    calc x ^ e ≤ x ^ 1 := pow_le_pow_right_of_le_one' hx he
      _ = x := pow_one x
      _ < 1 := h

/-- Two height-one primes with equal powers of their valuations are equal, with equal powers. -/
lemma pow_val_inj (v v' : HeightOneSpectrum A) {e e' : ℕ} (he : 1 ≤ e) (he' : 1 ≤ e')
    (h : ∀ z : F, v.valuation F z ^ e = v'.valuation F z ^ e') : v = v' ∧ e = e' := by
  have hv : v = v' := by
    ext a
    rw [← v.valuation_lt_one_iff_mem (K := F), ← v'.valuation_lt_one_iff_mem (K := F),
      ← pow_lt_one_iff_of_le_one (v.valuation_le_one a) he,
      ← pow_lt_one_iff_of_le_one (v'.valuation_le_one a) he', h]
  subst hv
  refine ⟨rfl, ?_⟩
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have := h π
  rw [hπ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at this
  simp only [smul_neg, nsmul_eq_mul, mul_one, neg_inj, Nat.cast_inj] at this
  exact this

end Pow

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]
variable (C : Curve K₀) [Fact (Irreducible C.toPolyK)]

lemma xF_eq_algebraMap :
    xF C = algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap K₀[X] (Risch.GC.K.OC C) X) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K₀[X] (RatFunc K₀) (FF C),
    RatFunc.algebraMap_X]
  rfl

lemma val_xF_le_one (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    Risch.GC.K.Place.val C (.inl v) (xF C) ≤ 1 := by
  rw [Risch.GC.K.Place.val, xF_eq_algebraMap]
  exact v.valuation_le_one _

lemma one_lt_val_xF [Fact (Irreducible C.atInf.toPolyK)] (w : Risch.GC.K.InfPlace C) :
    1 < Risch.GC.K.Place.val C (.inr w) (xF C) := by
  rw [Risch.GC.K.Place.val, Risch.GC.K.phiInf_xF, map_inv₀]
  have hx : xF C.atInf = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
      (algebraMap K₀[X] (Risch.GC.K.OC C.atInf) X) := xF_eq_algebraMap C.atInf
  have hlt : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
    rw [hx]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
  have hne : w.1.valuation (FF C.atInf) (xF C.atInf) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    rw [hx]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (Risch.GC.K.OC C.atInf) (FF C.atInf))).2 ?_
    refine (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K₀[X] (Risch.GC.K.OC C.atInf))).2 X_ne_zero
  exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hne, hlt⟩

/-- Place values agree up to powers only for equal places, with equal powers. -/
lemma place_pow_inj [Fact (Irreducible C.atInf.toPolyK)] (P P' : Risch.GC.K.Place C) {e e' : ℕ} (he : 1 ≤ e)
    (he' : 1 ≤ e') (h : ∀ z : FF C, Risch.GC.K.Place.val C P z ^ e = Risch.GC.K.Place.val C P' z ^ e') :
    P = P' ∧ e = e' := by
  rcases P with v | w <;> rcases P' with v' | w'
  · obtain ⟨rfl, rfl⟩ := pow_val_inj (F := FF C) v v' he he' h
    exact ⟨rfl, rfl⟩
  · exfalso
    have h1 := h (xF C)
    have hl : Risch.GC.K.Place.val C (.inl v) (xF C) ^ e ≤ 1 := pow_le_one' (val_xF_le_one C v) e
    have hr : 1 < Risch.GC.K.Place.val C (.inr w') (xF C) ^ e' := one_lt_pow₀ (one_lt_val_xF C w') (by omega)
    rw [h1] at hl
    exact absurd hl (not_le.2 hr)
  · exfalso
    have h1 := h (xF C)
    have hl : Risch.GC.K.Place.val C (.inl v') (xF C) ^ e' ≤ 1 := pow_le_one' (val_xF_le_one C v') e'
    have hr : 1 < Risch.GC.K.Place.val C (.inr w) (xF C) ^ e := one_lt_pow₀ (one_lt_val_xF C w) (by omega)
    rw [← h1] at hl
    exact absurd hl (not_le.2 hr)
  · have h' : ∀ z : FF C.atInf, w.1.valuation (FF C.atInf) z ^ e = w'.1.valuation (FF C.atInf) z ^ e' :=
      fun z => by
        have := h ((Risch.GC.K.phiInf C).symm z)
        simpa only [Risch.GC.K.Place.val, RingEquiv.apply_symm_apply] using this
    obtain ⟨hw, rfl⟩ := pow_val_inj (F := FF C.atInf) w.1 w'.1 he he' h'
    exact ⟨congrArg Sum.inr (Subtype.ext hw), rfl⟩

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (φ : K₀ →+* K) [Fact (Irreducible (CM.mapC φ C).toPolyK)]

/-- `Q` lies over `P` with index `e`: `v_Q ∘ bcMap φ C = v_P^e`, `e ≥ 1`. -/
def LiesOver (Q : Risch.GC.K.Place (CM.mapC φ C)) (P : Risch.GC.K.Place C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ z : FF C, Risch.GC.K.Place.val (CM.mapC φ C) Q (bcMap φ C z) = Risch.GC.K.Place.val C P z ^ e

variable {C φ}

lemma liesOver_unique [Fact (Irreducible C.atInf.toPolyK)] {Q : Risch.GC.K.Place (CM.mapC φ C)}
    {P P' : Risch.GC.K.Place C} {e e' : ℕ} (h : LiesOver C φ Q P e) (h' : LiesOver C φ Q P' e') :
    P = P' ∧ e = e' :=
  place_pow_inj C P P' h.1 h'.1 fun z => (h.2 z).symm.trans (h'.2 z)

end Risch.GK.BC
