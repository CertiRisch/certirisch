import Risch.AlgC.M2.BCMap
import Risch.AlgC.M2.FinSupp
import Risch.AlgC.M2.ValPow

/-!
# ADR 0058 part A, S3: `divBC`, the base change of divisors (M2-D10, M2-S7b)

`LiesOver K C Q P e`: the place `Q` of `C.baseChange K` lies over the place `P` of `C` with index
`e ≥ 1`: `v_Q ∘ bcMap = v_P^e` (the ADR's "`Q` lies over `P` with index `e` iff `v_Q ∘ ι = v_P^e`",
with `ι = bcMap`, `bcMap_unique`).

* `liesOver_unique`: `P` and `e` are determined by `Q` (two places with powers of the same valuation are
  equal: `pow_val_inj`; a finite and an infinite place differ at `x`, `val_xF_le_one`, `one_lt_val_xF`).
* `finite_liesOver`: finitely many `Q` lie over a given `P` (a uniformizer of `P` maps to a nonzero
  function with `val ≠ 1` at each of them, `finite_val_ne_one`).
* **M2-D10 `divBC`'s body**: `Q ↦ e·D(P)` when `Q` lies over `P` with index `e`, else `0`
  (`Finsupp.onFinset` on the fibres over `D`'s support).
* **M2-S7b `divBC_spec`**, from `liesOver_unique` and `bcMap_unique`.
-/

namespace Risch.AlgC.M2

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

/-! ### `x` at finite and infinite places -/

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma xF_eq_algebraMap :
    xF C = algebraMap (OC C) (FF C) (algebraMap ℚ[X] (OC C) X) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C),
    RatFunc.algebraMap_X]
  rfl

lemma val_xF_le_one (v : HeightOneSpectrum (OC C)) : Place.val C (.inl v) (xF C) ≤ 1 := by
  rw [Place.val, xF_eq_algebraMap]
  exact v.valuation_le_one _

lemma one_lt_val_xF (w : InfPlace C) : 1 < Place.val C (.inr w) (xF C) := by
  rw [Place.val, phiInf_xF, map_inv₀]
  have hx : xF C.atInf = algebraMap (OC C.atInf) (FF C.atInf) (algebraMap ℚ[X] (OC C.atInf) X) :=
    xF_eq_algebraMap C.atInf
  have hlt : w.1.valuation (FF C.atInf) (xF C.atInf) < 1 := by
    rw [hx]; exact (w.1.valuation_lt_one_iff_mem _).2 w.2
  have hne : w.1.valuation (FF C.atInf) (xF C.atInf) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    rw [hx]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (OC C.atInf) (FF C.atInf))).2 ?_
    refine (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] (OC C.atInf))).2 X_ne_zero
  exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 hne, hlt⟩

/-- Place values agree up to powers only for equal places, with equal powers. -/
lemma place_pow_inj (P P' : Place C) {e e' : ℕ} (he : 1 ≤ e) (he' : 1 ≤ e')
    (h : ∀ z : FF C, Place.val C P z ^ e = Place.val C P' z ^ e') : P = P' ∧ e = e' := by
  rcases P with v | w <;> rcases P' with v' | w'
  · obtain ⟨rfl, rfl⟩ := pow_val_inj (F := FF C) v v' he he' h
    exact ⟨rfl, rfl⟩
  · exfalso
    have h1 := h (xF C)
    have hl : Place.val C (.inl v) (xF C) ^ e ≤ 1 := pow_le_one' (val_xF_le_one C v) e
    have hr : 1 < Place.val C (.inr w') (xF C) ^ e' := one_lt_pow₀ (one_lt_val_xF C w') (by omega)
    rw [h1] at hl
    exact absurd hl (not_le.2 hr)
  · exfalso
    have h1 := h (xF C)
    have hl : Place.val C (.inl v') (xF C) ^ e' ≤ 1 := pow_le_one' (val_xF_le_one C v') e'
    have hr : 1 < Place.val C (.inr w) (xF C) ^ e := one_lt_pow₀ (one_lt_val_xF C w) (by omega)
    rw [← h1] at hl
    exact absurd hl (not_le.2 hr)
  · have h' : ∀ z : FF C.atInf, w.1.valuation (FF C.atInf) z ^ e = w'.1.valuation (FF C.atInf) z ^ e' :=
      fun z => by
        have := h ((phiInf C).symm z)
        simpa only [Place.val, RingEquiv.apply_symm_apply] using this
    obtain ⟨hw, rfl⟩ := pow_val_inj (F := FF C.atInf) w.1 w'.1 he he' h'
    exact ⟨congrArg Sum.inr (Subtype.ext hw), rfl⟩

/-- A uniformizer at each place. -/
lemma exists_uniformizer (P : Place C) : ∃ z : FF C, Place.val C P z = WithZero.exp (-1) := by
  rcases P with v | w
  · exact v.valuation_exists_uniformizer (FF C)
  · obtain ⟨π, hπ⟩ := w.1.valuation_exists_uniformizer (FF C.atInf)
    exact ⟨(phiInf C).symm π, by simp only [Place.val, RingEquiv.apply_symm_apply, hπ]⟩

/-! ### Lying over -/

variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- `Q` lies over `P` with index `e`: `v_Q ∘ bcMap = v_P^e`, `e ≥ 1`. -/
def LiesOver (Q : Risch.GC.K.Place (C.baseChange K)) (P : Place C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (bcMap K C z) = Place.val C P z ^ e

variable {C K}

lemma liesOver_unique {Q : Risch.GC.K.Place (C.baseChange K)} {P P' : Place C} {e e' : ℕ}
    (h : LiesOver C K Q P e) (h' : LiesOver C K Q P' e') : P = P' ∧ e = e' :=
  place_pow_inj C P P' h.1 h'.1 fun z => (h.2 z).symm.trans (h'.2 z)

variable (C K)

lemma finite_liesOver (P : Place C) :
    {Q : Risch.GC.K.Place (C.baseChange K) | ∃ e, LiesOver C K Q P e}.Finite := by
  obtain ⟨z, hz⟩ := exists_uniformizer C P
  have hz0 : z ≠ 0 := by
    rintro rfl
    have h0 : Place.val C P 0 = 0 := by rcases P with v | w <;> simp [Place.val]
    rw [h0] at hz
    exact WithZero.zero_ne_coe hz
  refine (finite_val_ne_one (C.baseChange K) ((map_ne_zero_iff _ (bcMap K C).injective).2 hz0)).subset ?_
  rintro Q ⟨e, he1, he⟩
  simp only [Set.mem_setOf_eq]
  rw [he, hz, ← WithZero.exp_nsmul]
  intro h1
  rw [← WithZero.exp_zero, WithZero.exp_inj] at h1
  simp at h1
  omega

/-- The places of the base change over the support of `D`. -/
noncomputable def bcSupp (D : Divisor C) : Finset (Risch.GC.K.Place (C.baseChange K)) :=
  (Set.Finite.biUnion (s := (D.support : Set (Place C))) D.support.finite_toSet
    fun P _ => finite_liesOver C K P).toFinset

open Classical in
/-- `Q ↦ e·D(P)` if `Q` lies over `P` with index `e`, else `0`. -/
noncomputable def divBCFun (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K)) : ℤ :=
  if h : ∃ P e, LiesOver C K Q P e then (h.choose_spec.choose : ℤ) * D h.choose else 0

lemma divBCFun_mem (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K)) (h : divBCFun C K D Q ≠ 0) :
    Q ∈ bcSupp C K D := by
  classical
  unfold divBCFun at h
  split_ifs at h with hex
  · simp only [bcSupp, Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe,
      Finsupp.mem_support_iff]
    exact ⟨hex.choose, right_ne_zero_of_mul h, hex.choose_spec.choose, hex.choose_spec.choose_spec⟩
  · exact absurd rfl h

lemma divBCFun_eq (D : Divisor C) {Q : Risch.GC.K.Place (C.baseChange K)} {P : Place C} {e : ℕ}
    (h : LiesOver C K Q P e) : divBCFun C K D Q = (e : ℤ) * D P := by
  classical
  have hex : ∃ P e, LiesOver C K Q P e := ⟨P, e, h⟩
  unfold divBCFun
  rw [dif_pos hex]
  obtain ⟨hP, he⟩ := liesOver_unique hex.choose_spec.choose_spec h
  rw [he, hP]

/-- **M2-D10 (new; base change of divisors, ℚ → `K`).** `D` pulled back to the curve over `K`:
at a place `Q` over `P` with ramification index `e`, `e·D(P)` (M2-S7a, M2-S7b state this now; lead,
2026-11-28). Its body is S3's, signed off with S3. -/
noncomputable def divBC (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (D : Divisor C) : Risch.GC.K.Divisor (C.baseChange K) :=
  Finsupp.onFinset (bcSupp C K D) (divBCFun C K D) (divBCFun_mem C K D)

/-- **M2-S7b (new; `divBC`'s defining property, review M-5).** At a place `Q` over `P` with index
`e`, `divBC D Q = e·D(P)`. With M2-S7a (`K` algebraic) it determines `divBC D` at every place (so M2-S7 has content
before `divBC`'s body, S3). -/
theorem divBC_spec (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K))
    (P : Place C) (e : ℕ) (he : 1 ≤ e)
    (hQ : ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e) :
    divBC K C D Q = (e : ℤ) * D P := by
  rw [bcMap_unique K C ι hx hy] at hQ
  rw [divBC, Finsupp.onFinset_apply, divBCFun_eq C K D ⟨he, hQ⟩]

end Risch.AlgC.M2
