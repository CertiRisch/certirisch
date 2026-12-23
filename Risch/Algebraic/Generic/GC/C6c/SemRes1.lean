import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Risch.Certificate.Checker
import Risch.DifferentialAlgebra.Elementary
import Risch.Lint.DroppedHyp
import Risch.Rational.LogResultant
import Risch.Structure.Switch
import Risch.Tower.Level
import Risch.Tower.ModelOver
import Risch.Algebraic.Generic.GCInt.Family
import Risch.Algebraic.Generic.Hyp.Laurent

/-!
# Generic declarations from `SemRes1`

The declarations of `Risch.GC.C6c.SemRes1` (ADR 0065 C6c-6 (C6-4): residues at a `DPlace` through a uniformizer
(generic)) that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They
live here so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Laurent
variable {K : Type*} [Field K]

lemma coeff_order_ne {f : LaurentSeries K} (hf : f ≠ 0) : f.coeff f.order ≠ 0 :=
  fun h => hf (HahnSeries.coeff_order_eq_zero.1 h)

lemma ot_of_coeff {f : LaurentSeries K} {k : ℤ} (h : ∀ n < k, f.coeff n = 0) :
    ((k : ℤ) : WithTop ℤ) ≤ f.orderTop := by
  by_contra hlt
  push Not at hlt
  have hf : f ≠ 0 := by rintro rfl; simp at hlt
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf] at hlt
  have hlt' : f.order < k := by exact_mod_cast hlt
  exact (coeff_order_ne hf) (h _ hlt')

lemma coeff_of_ot {f : LaurentSeries K} {k : ℤ} (h : ((k : ℤ) : WithTop ℤ) ≤ f.orderTop) {n : ℤ} (hn : n < k) :
    f.coeff n = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hn) h)

lemma res_eq_zero_of_ot {f : LaurentSeries K} (h : (0 : WithTop ℤ) ≤ f.orderTop) : res f = 0 :=
  coeff_of_ot (k := 0) (by exact_mod_cast h) (by norm_num)

lemma res_mul_of_ot {f g : LaurentSeries K} (hf : (0 : WithTop ℤ) ≤ f.orderTop) (hg : (0 : WithTop ℤ) ≤ g.orderTop) :
    res (f * g) = 0 := by
  refine res_eq_zero_of_ot ?_
  rw [HahnSeries.orderTop_mul]
  exact le_trans (by simp) (add_le_add hf hg)

lemma ot_ld_of_ot {f : LaurentSeries K} (hf : (0 : WithTop ℤ) ≤ f.orderTop) : (0 : WithTop ℤ) ≤ (ld f).orderTop := by
  refine ot_of_coeff (k := 0) fun n hn => ?_
  rw [ld, coeff_derivative]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [coeff_of_ot (k := 0) (by exact_mod_cast hf) h1, mul_zero]
  · rw [h1, Int.cast_zero, zero_mul]

lemma ot_ld_ge {f : LaurentSeries K} {k : ℤ} (hf : ((k : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    ((k - 1 : ℤ) : WithTop ℤ) ≤ (ld f).orderTop := by
  refine ot_of_coeff fun n hn => ?_
  rw [ld, coeff_derivative, coeff_of_ot hf (by omega), mul_zero]

end Laurent
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Laurent
variable {K : Type*} [Field K]
variable [CharZero K]

/-- `ord (ld f) = ord f − 1` when `ord f ≠ 0`. -/
lemma order_ld {f : LaurentSeries K} (hf : f ≠ 0) (h0 : f.order ≠ 0) :
    ld f ≠ 0 ∧ (ld f).order = f.order - 1 := by
  have hc : (ld f).coeff (f.order - 1) ≠ 0 := by
    rw [ld, coeff_derivative, sub_add_cancel]
    exact mul_ne_zero (by exact_mod_cast h0) (coeff_order_ne hf)
  have hne : ld f ≠ 0 := fun h => hc (by rw [h]; rfl)
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  have h1 := ot_ld_ge (f := f) (k := f.order) (by rw [HahnSeries.order_eq_orderTop_of_ne_zero hf])
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1
  exact_mod_cast h1

lemma ot_ld_div {f : LaurentSeries K} (hf : f ≠ 0) : ((-1 : ℤ) : WithTop ℤ) ≤ (ld f / f).orderTop := by
  rw [div_eq_mul_inv, HahnSeries.orderTop_mul]
  have hi : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hoi : f⁻¹.order = -f.order := by
    have := HahnSeries.order_mul hf hi
    rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
    omega
  have h1 := ot_ld_ge (f := f) (k := f.order) (by rw [HahnSeries.order_eq_orderTop_of_ne_zero hf])
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hi, hoi]
  calc ((-1 : ℤ) : WithTop ℤ) = ((f.order - 1 : ℤ) : WithTop ℤ) + ((-f.order : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; congr 1; ring
    _ ≤ _ := add_le_add_left h1 _

end Laurent
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Rel
variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] (E : F →+* L) (V : Valuation F (WithZero (Multiplicative ℤ)))

/-- `p` sees `V` with index `e` through `E` (M1's `DOver`, for any field and valuation). -/
def RelV (p : DPlace Ck L) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : F) (j : ℤ), a ≠ 0 → V a = WithZero.exp (-j) → (p.φ (E a)).order = (e : ℤ) * j

end Rel
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Rel
variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] (E : F →+* L) (V : Valuation F (WithZero (Multiplicative ℤ)))
variable {E V}

omit [CharZero Ck] in
lemma phi_ne (p : DPlace Ck L) (E : F →+* L) {a : F} (ha : a ≠ 0) : p.φ (E a) ≠ 0 :=
  (map_ne_zero _).2 ((map_ne_zero _).2 ha)

lemma RelV.order_eq {p : DPlace Ck L} {e : ℕ} (h : RelV E V p e) {a : F} (ha : a ≠ 0) :
    (p.φ (E a)).order = (e : ℤ) * (-(V a).log) :=
  h.2 a _ ha (by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff V).2 ha)])

lemma RelV.ot_nonneg {p : DPlace Ck L} {e : ℕ} (h : RelV E V p e) {a : F} (ha : V a ≤ 1) :
    (0 : WithTop ℤ) ≤ (p.φ (E a)).orderTop := by
  by_cases h0 : a = 0
  · rw [h0, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (phi_ne p E h0), h.order_eq h0]
  have hv : (V a).log ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff V).2 h0)]; simpa using ha
  have : (0 : ℤ) ≤ (e : ℤ) * (-(V a).log) := mul_nonneg (by positivity) (by omega)
  exact_mod_cast this

lemma RelV.ot_pos {p : DPlace Ck L} {e : ℕ} (h : RelV E V p e) {a : F} (ha : V a < 1) :
    ((1 : ℤ) : WithTop ℤ) ≤ (p.φ (E a)).orderTop := by
  by_cases h0 : a = 0
  · rw [h0, map_zero, map_zero, HahnSeries.orderTop_zero]; exact le_top
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (phi_ne p E h0), h.order_eq h0]
  have hv : (V a).log < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log ((Valuation.ne_zero_iff V).2 h0)]; simpa using ha
  have : (1 : ℤ) ≤ (e : ℤ) * (-(V a).log) := by
    have := h.1; nlinarith
  exact_mod_cast this

lemma RelV.coeff0_of_lt {p : DPlace Ck L} {e : ℕ} (h : RelV E V p e) {a : F} (ha : V a < 1) :
    (p.φ (E a)).coeff 0 = 0 :=
  coeff_of_ot (h.ot_pos ha) (by norm_num)

/-- An element whose order at `p` exceeds `−e` has `V ≤ 1`. -/
lemma RelV.val_le_one {p : DPlace Ck L} {e : ℕ} (h : RelV E V p e) {a : F} (ha : a ≠ 0)
    (ho : 1 - (e : ℤ) ≤ (p.φ (E a)).order) : V a ≤ 1 := by
  rw [h.order_eq ha] at ho
  have h1 := h.1
  have hl : 0 ≤ -(V a).log := by
    by_contra hneg; push Not at hneg
    have : (e : ℤ) * (-(V a).log) ≤ (e : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  rw [← WithZero.exp_log ((Valuation.ne_zero_iff V).2 ha), ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

/-- **Matching the constant terms.** Two places related to `V` that one of them cannot tell apart on `b, b'`
(`V ≤ 1`) cannot be told apart by the other. -/
theorem coeff0_match {p p₂ : DPlace Ck L} {e e₂ : ℕ} (h : RelV E V p e) (h₂ : RelV E V p₂ e₂) {b b' : F}
    (hb : V b ≤ 1) (hb' : V b' ≤ 1) (hc : (p₂.φ (E b)).coeff 0 = (p₂.φ (E b')).coeff 0) :
    (p.φ (E b)).coeff 0 = (p.φ (E b')).coeff 0 := by
  have hd : V (b - b') ≤ 1 := (Valuation.map_sub V b b').trans (max_le hb hb')
  have hc' : (p₂.φ (E (b - b'))).coeff 0 = 0 := by
    rw [map_sub, map_sub, HahnSeries.coeff_sub, hc, sub_self]
  have hlt : V (b - b') < 1 := by
    rcases lt_or_eq_of_le hd with hl | he
    · exact hl
    exfalso
    have h0 : b - b' ≠ 0 := by intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
    have ho := h₂.order_eq h0
    rw [he, WithZero.log_one, neg_zero, mul_zero] at ho
    exact coeff_order_ne (phi_ne p₂ E h0) (by rw [ho]; exact hc')
  have := h.coeff0_of_lt hlt
  rwa [map_sub, map_sub, HahnSeries.coeff_sub, sub_eq_zero] at this

end Rel
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Red
variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] {E : F →+* L} {D : F → F}

lemma ld_phi (p : DPlace Ck L) {E : F →+* L} {D : F → F} (hE : ∀ a, E (D a) = (E a)′) (a : F) :
    ld (p.φ (E a)) = p.φ (E (D a)) * p.w := by
  rw [p.deriv, hE]

end Red
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Red
variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] {E : F →+* L} {V : Valuation F (WithZero (Multiplicative ℤ))}

lemma RelV.order_z {p : DPlace Ck L} {e : ℕ} (h : RelV E V p e) {z : F} (hz : V z = WithZero.exp (-1)) :
    z ≠ 0 ∧ (p.φ (E z)).order = e := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
  exact ⟨hz0, by rw [h.2 z 1 hz0 hz, mul_one]⟩

end Red
end Risch.GC.C6c

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Risch.GC.C6c
open Risch.GCInt Risch.Hyp.Laurent HahnSeries
open scoped Differential
section Red
variable {Ck L : Type} [Field Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
variable {F : Type} [Field F] {E : F →+* L} {V : Valuation F (WithZero (Multiplicative ℤ))} {D : F → F}

/-- **The reduction** (by the pole order `N` of `c` in the uniformizer `z`). -/
theorem res_red_aux (hE : ∀ a, E (D a) = (E a)′) {z : F} (hz : V z = WithZero.exp (-1)) {p₀ : DPlace Ck L}
    {e₀ : ℕ} (h₀ : RelV E V p₀ e₀) :
    ∀ (N : ℕ) (c : F), V c ≤ WithZero.exp (N : ℤ) →
      ∃ b : F, V b ≤ 1 ∧ ∀ (p : DPlace Ck L) (e : ℕ), RelV E V p e →
        res (p.φ (E c) * ld (p.φ (E z))) = (e : Ck) * (p.φ (E b)).coeff 0 := by
  have hz0 : z ≠ 0 := (h₀.order_z hz).1
  have hzle : V z ≤ 1 := by rw [hz, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  -- `(E z)′ ≠ 0`
  have hz' : (E z)′ ≠ 0 := by
    intro h0
    obtain ⟨hne, -⟩ := order_ld (phi_ne p₀ E hz0)
      (by rw [(h₀.order_z hz).2]; have := h₀.1; omega)
    apply hne
    rw [p₀.deriv, h0, map_zero, zero_mul]
  intro N
  induction N with
  | zero =>
    intro c hc
    refine ⟨0, by simp, fun p e h => ?_⟩
    rw [map_zero, map_zero, HahnSeries.coeff_zero, mul_zero]
    exact res_mul_of_ot (h.ot_nonneg (by simpa using hc)) (ot_ld_of_ot (h.ot_nonneg hzle))
  | succ M ih =>
    intro c hc
    set c₀ := c * z ^ (M + 1) with hc₀
    have hVc₀ : V c₀ ≤ 1 := by
      rw [hc₀, Valuation.map_mul, Valuation.map_pow, hz, ← WithZero.exp_nsmul]
      calc V c * WithZero.exp ((M + 1) • (-1 : ℤ)) ≤ WithZero.exp ((M + 1 : ℕ) : ℤ) *
            WithZero.exp ((M + 1) • (-1 : ℤ)) := mul_le_mul_left hc _
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hcz : c = c₀ * (z ^ (M + 1))⁻¹ := by
      rw [hc₀, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0), mul_one]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · -- simple pole: `res(c₀·dz/z) = e·c₀(0)`
      subst hM
      refine ⟨c₀, hVc₀, fun p e h => ?_⟩
      have hφz := phi_ne p E hz0
      set f := p.φ (E z)
      set g := p.φ (E c₀)
      have hg0 := h.ot_nonneg hVc₀
      have hsplit : g = HahnSeries.C (g.coeff 0) + (g - HahnSeries.C (g.coeff 0)) := by ring
      have hh : ((1 : ℤ) : WithTop ℤ) ≤ (g - HahnSeries.C (g.coeff 0)).orderTop := by
        refine ot_of_coeff fun n hn => ?_
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h1 | h1
        · rw [coeff_of_ot (k := 0) (by exact_mod_cast hg0) h1, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
        · rw [h1, HahnSeries.coeff_single_same, sub_self]
      have e1 : p.φ (E c) * ld f = g * (ld f / f) := by
        rw [hcz, zero_add, pow_one, map_mul, map_mul, map_inv₀, map_inv₀]; ring
      rw [e1, hsplit, add_mul, res_add, res_smul, res_logDeriv hφz, (h.order_z hz).2]
      have h2 : res ((g - HahnSeries.C (g.coeff 0)) * (ld f / f)) = 0 := by
        refine res_eq_zero_of_ot ?_
        rw [HahnSeries.orderTop_mul]
        calc (0 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; rfl
          _ ≤ _ := add_le_add hh (ot_ld_div hφz)
      rw [h2, add_zero]
      push_cast; ring_nf
    · -- pole of order `M + 1 ≥ 2`
      set c₁ := D c₀ / D z * (z ^ M)⁻¹ * ((M : F))⁻¹ with hc₁
      set u := c₀ * (z ^ M)⁻¹ * ((M : F))⁻¹ with hu
      have hML : (M : L) ≠ 0 := by
        rw [← map_natCast (algebraMap Ck L)]
        exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega))
      have hM0 : (M : F) ≠ 0 := by
        intro h0
        have := congrArg E h0
        rw [map_natCast, map_zero] at this
        exact hML this
      have hDz : E (D z) ≠ 0 := by rw [hE]; exact hz'
      -- the identity `c·z′ = c₁·z′ − u′` in `L`
      have hid : E c * (E z)′ = E c₁ * (E z)′ - (E u)′ := by
        have hzL : E z ≠ 0 := (map_ne_zero _).2 hz0
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rw [hc₁, hu, hcz]
        simp only [map_mul, map_inv₀, map_div₀, map_pow, map_natCast, hE]
        simp only [Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_natCast,
          smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        field_simp
        push_cast
        ring_nf
      -- `V(dc₀/dz) ≤ 1` (through `p₀`)
      have hVq : V (D c₀ / D z) ≤ 1 := by
        by_cases hq : D c₀ = 0
        · rw [hq, zero_div, map_zero]; exact zero_le
        have hq0 : D c₀ / D z ≠ 0 := div_ne_zero hq (fun h0 => hDz (by rw [h0, map_zero]))
        refine h₀.val_le_one hq0 ?_
        have hld0 : ld (p₀.φ (E c₀)) ≠ 0 := by
          rw [ld_phi p₀ hE]
          exact mul_ne_zero ((map_ne_zero _).2 ((map_ne_zero _).2 hq)) p₀.w_ne
        obtain ⟨hldz, hordz⟩ := order_ld (phi_ne p₀ E hz0)
          (by rw [(h₀.order_z hz).2]; have := h₀.1; omega)
        have e2 : p₀.φ (E (D c₀ / D z)) = ld (p₀.φ (E c₀)) / ld (p₀.φ (E z)) := by
          rw [ld_phi p₀ hE, ld_phi p₀ hE, map_div₀, map_div₀, mul_div_mul_right _ _ p₀.w_ne]
        rw [e2, div_eq_mul_inv, HahnSeries.order_mul hld0 (inv_ne_zero hldz)]
        have hinv : (ld (p₀.φ (E z)))⁻¹.order = -(ld (p₀.φ (E z))).order := by
          have := HahnSeries.order_mul hldz (inv_ne_zero hldz)
          rw [mul_inv_cancel₀ hldz, HahnSeries.order_one] at this
          omega
        rw [hinv, hordz, (h₀.order_z hz).2]
        have h1 : (0 : ℤ) ≤ (ld (p₀.φ (E c₀))).order := by
          have := ot_ld_of_ot (h₀.ot_nonneg hVc₀)
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hld0] at this
          exact_mod_cast this
        omega
      have hVM : V ((M : F))⁻¹ ≤ 1 := by
        refine h₀.val_le_one (inv_ne_zero hM0) ?_
        rw [map_inv₀, map_natCast, ← map_natCast (algebraMap Ck L), ← map_inv₀, p₀.φ_C, HahnSeries.order_C]
        have := h₀.1; omega
      have hVc₁ : V c₁ ≤ WithZero.exp (M : ℤ) := by
        rw [hc₁, Valuation.map_mul, Valuation.map_mul, Valuation.map_inv, Valuation.map_pow, hz,
          ← WithZero.exp_nsmul, ← WithZero.exp_neg]
        calc V (D c₀ / D z) * WithZero.exp (-(M • (-1 : ℤ))) * V ((M : F))⁻¹ ≤
              1 * WithZero.exp (-(M • (-1 : ℤ))) * 1 :=
              mul_le_mul' (mul_le_mul_left hVq _) hVM
          _ = WithZero.exp (M : ℤ) := by simp
      obtain ⟨b, hb, hres⟩ := ih c₁ hVc₁
      refine ⟨b, hb, fun p e h => ?_⟩
      have key : p.φ (E c) * ld (p.φ (E z)) = p.φ (E c₁) * ld (p.φ (E z)) - ld (p.φ (E u)) := by
        rw [p.deriv, p.deriv]
        calc p.φ (E c) * (p.φ ((E z)′) * p.w) = p.φ (E c * (E z)′) * p.w := by rw [map_mul]; ring
          _ = p.φ (E c₁ * (E z)′ - (E u)′) * p.w := by rw [hid]
          _ = _ := by rw [map_sub, map_mul]; ring
      have hsub : ∀ f g : LaurentSeries Ck, res (f - g) = res f - res g := fun f g => HahnSeries.coeff_sub ..
      rw [key, hsub, res_deriv, sub_zero, hres p e h]

/-- **The reduction.** Every `g ∈ F` has `b ∈ F` (`V b ≤ 1`) with `res_p(E g) = e·(p.φ(E b))₀` at every place `p`
related to `V` (index `e`). -/
theorem res_red (hE : ∀ a, E (D a) = (E a)′) {z : F} (hz : V z = WithZero.exp (-1)) {p₀ : DPlace Ck L}
    {e₀ : ℕ} (h₀ : RelV E V p₀ e₀) (g : F) :
    ∃ b : F, V b ≤ 1 ∧ ∀ (p : DPlace Ck L) (e : ℕ), RelV E V p e → p.res (E g) = (e : Ck) * (p.φ (E b)).coeff 0 := by
  have hz0 : z ≠ 0 := (h₀.order_z hz).1
  have hz' : (E z)′ ≠ 0 := by
    intro h0
    obtain ⟨hne, -⟩ := order_ld (phi_ne p₀ E hz0)
      (by rw [(h₀.order_z hz).2]; have := h₀.1; omega)
    apply hne
    rw [p₀.deriv, h0, map_zero, zero_mul]
  have hDz : D z ≠ 0 := fun h0 => hz' (by rw [← hE, h0, map_zero])
  set c := g / D z
  obtain ⟨N, hN⟩ : ∃ N : ℕ, V c ≤ WithZero.exp (N : ℤ) := by
    by_cases hc : c = 0
    · exact ⟨0, by rw [hc, map_zero]; exact zero_le⟩
    refine ⟨(V c).log.toNat, ?_⟩
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff V).2 hc), WithZero.exp_le_exp, WithZero.log_exp]
    omega
  obtain ⟨b, hb, h⟩ := res_red_aux hE hz h₀ N c hN
  refine ⟨b, hb, fun p e hp => ?_⟩
  rw [← h p e hp, DPlace.res, p.deriv, ← mul_assoc, ← map_mul, ← hE, ← map_mul, div_mul_cancel₀ g hDz]

end Red
end Risch.GC.C6c
