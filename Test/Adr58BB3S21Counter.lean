import Risch.AlgC.M2.RB.Sanity
import Risch.AlgC.M1.ResZeroIff

/-!
# ADR 0058 part B, B3 (trigger T7, 2026-11-30): M2-S21 `res_root` as signed is false

M2-S21 (Appendix A) says every residue of the `y^{≥1}` part at a `DPlace` is `0` or a root of
`resPoly (upper (red inp))`. A `DPlace` (`Risch/GCInt/Family.lean`) does not normalize its parameter:
composing `φ` with `t ↦ t²` (`sub2`) gives a `DPlace` (`w₂ = 2t·w(t²)`) whose residues are twice
`p`'s (`res_double`). So a nonzero residue `r` would make `2ᵏ·r` a root for every `k`, which a nonzero
polynomial forbids. Entry 1.1.3.4:423 (`∫ x dx/(√(1 − x³)(4 − x³))`) is in `S₂`, has a nonzero
residue (`resZero` is false, M1-S13⁰'s `resZero_iff`) and `resPoly (upper (red inp)) ≠ 0`.
-/

open Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.Hyp.Laurent HahnSeries CompPoly

set_option linter.unusedSectionVars false

namespace Adr58BB3S21Counter

section Double

variable {Ck : Type} [Field Ck] [CharZero Ck]

/-- `2·` on `ℤ`. -/
def f2 : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

lemma f2_inj : Function.Injective f2 := fun a b h => by
  simp only [f2, AddMonoidHom.coe_mulLeft] at h; omega

lemma f2_le (a b : ℤ) : f2 a ≤ f2 b ↔ a ≤ b := by
  simp only [f2, AddMonoidHom.coe_mulLeft]; omega

/-- The substitution `t ↦ t²`. -/
noncomputable def sub2 : LaurentSeries Ck →+* LaurentSeries Ck :=
  HahnSeries.embDomainRingHom f2 f2_inj f2_le

lemma sub2_coeff_even (x : LaurentSeries Ck) (a : ℤ) : (sub2 x).coeff (2 * a) = x.coeff a := by
  have := HahnSeries.embDomain_coeff (f := ⟨⟨f2, f2_inj⟩, f2_le _ _⟩) (x := x) (a := a)
  simpa [sub2, HahnSeries.embDomainRingHom, f2] using this

lemma sub2_coeff_odd (x : LaurentSeries Ck) (b : ℤ) (hb : ¬ 2 ∣ b) : (sub2 x).coeff b = 0 := by
  have := HahnSeries.embDomain_of_notMem_range (f := ⟨⟨f2, f2_inj⟩, f2_le _ _⟩) (x := x) (b := b)
    (by rintro ⟨a, rfl⟩; exact hb ⟨a, rfl⟩)
  simpa [sub2, HahnSeries.embDomainRingHom] using this

lemma sub2_injective : Function.Injective (sub2 (Ck := Ck)) := fun x y h => by
  ext a; rw [← sub2_coeff_even x a, ← sub2_coeff_even y a, h]

lemma sub2_C (k : Ck) : sub2 (HahnSeries.C k) = HahnSeries.C k := by
  ext b
  by_cases hb : 2 ∣ b
  · obtain ⟨a, rfl⟩ := hb
    rw [sub2_coeff_even, HahnSeries.C_apply]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [HahnSeries.coeff_single_of_ne ha, HahnSeries.coeff_single_of_ne (by omega)]
  · rw [sub2_coeff_odd _ _ hb, HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne (by rintro rfl; exact hb ⟨0, rfl⟩)]

/-- The chain rule for `t ↦ t²`. -/
lemma ld_sub2 (x : LaurentSeries Ck) : ld (sub2 x) = sub2 (ld x) * single 1 (2 : Ck) := by
  ext n
  rw [coeff_derivative, HahnSeries.coeff_mul_single]
  by_cases h : 2 ∣ (n + 1)
  · obtain ⟨a, ha⟩ := h
    rw [ha, sub2_coeff_even, show n - 1 = 2 * (a - 1) by omega, sub2_coeff_even, coeff_derivative,
      show a - 1 + 1 = a by ring]
    push_cast; ring
  · rw [sub2_coeff_odd _ _ h, sub2_coeff_odd _ (n - 1) (by omega), mul_zero, zero_mul]

variable {L : Type} [Field L] [Differential L] [Algebra Ck L]

/-- **The doubled place**: `φ` followed by `t ↦ t²`. -/
noncomputable def DPlace.double (p : DPlace Ck L) : DPlace Ck L where
  φ := sub2.comp p.φ
  φ_C k := by rw [RingHom.comp_apply, p.φ_C, sub2_C]
  w := sub2 p.w * single 1 (2 : Ck)
  w_ne := mul_ne_zero (fun h => p.w_ne (sub2_injective (h.trans (map_zero _).symm)))
    (by rw [Ne, HahnSeries.single_eq_zero_iff]; exact two_ne_zero)
  deriv z := by
    rw [RingHom.comp_apply, RingHom.comp_apply, ld_sub2, p.deriv, map_mul, mul_assoc]

/-- **Its residues are doubled.** -/
lemma res_double (p : DPlace Ck L) (z : L) : (DPlace.double p).res z = 2 * p.res z := by
  show Risch.Hyp.Laurent.res (sub2 (p.φ z) * (sub2 p.w * single 1 (2 : Ck))) = _
  rw [← mul_assoc, ← map_mul, Risch.Hyp.Laurent.res, HahnSeries.coeff_mul_single,
    show (-1 : ℤ) - 1 = 2 * (-1) by norm_num, sub2_coeff_even, DPlace.res, Risch.Hyp.Laurent.res, mul_comm]

lemma res_double_iter (p : DPlace Ck L) (z : L) (k : ℕ) :
    (DPlace.double^[k] p).res z = 2 ^ k * p.res z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', res_double, ih, pow_succ]; ring

end Double

/-- Entry 1.1.3.4:423: `x/(√(1 − x³)(4 − x³)) = x·y/((1 − x³)(4 − x³))` on `y² = 1 − x³`. -/
def inp423 : AlgInput := ⟨⟨2, [pX ^ 3 - 1, 0]⟩, [0, pX], (1 - pX ^ 3) * (4 - pX ^ 3)⟩

lemma superM1_423 : superM1 inp423.C = true := by native_decide
lemma den_423 : inp423.den ≠ 0 := by native_decide
lemma resZero_423 : resZero inp423 = false := by native_decide
lemma resPoly_423 : resPoly (upper (red inp423)) ≠ 0 := by native_decide

/-- M2-S21's signed text (Appendix A), quantified over its parameters. -/
def SignedS21 : Prop :=
  ∀ {inp : AlgInput} (_ : Risch.AlgC.M2.S2 inp) (_ : inp.num.length ≤ inp.C.n)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
    p.res (R.gVal - g0Val R) = 0 ∨ cval (p.res (R.gVal - g0Val R)) (resPoly (upper (red inp))) = 0

/-- **M2-S21 as signed is false.** -/
theorem not_signedS21 : ¬ SignedS21 := by
  intro h
  have hnot : ¬ ResidueFree inp423 := by
    rw [← resZero_iff inp423 superM1_423 den_423, resZero_423]; exact Bool.false_ne_true
  simp only [ResidueFree, not_forall] at hnot
  obtain ⟨Ck, L, _, _, _, _, _, _, _, R, p, hp⟩ := hnot
  have hg0 : g0Val R = 0 := by
    simp only [g0Val, show inp423.num.getD 0 0 = 0 from rfl]
    rw [show R.vx 0 = 0 from by simp [AlgReal.vx]]; exact zero_div _
  rw [← sub_zero R.gVal, ← hg0] at hp
  set r := p.res (R.gVal - g0Val R)
  set P : Polynomial Ck := (CPolynomial.toPoly (resPoly (upper (red inp423)))).map (algebraMap ℚ Ck)
  have hP : P ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (algebraMap ℚ Ck).injective]
    intro h0; exact resPoly_423 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (2 : Ck) ^ k * r)
  · intro a b hab
    have h2 : (2 : Ck) ^ a = 2 ^ b := mul_right_cancel₀ hp hab
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2)
  · intro k
    have hk := h ⟨superM1_423, den_423⟩ (by decide) R (DPlace.double^[k] p)
    rw [res_double_iter] at hk
    rcases hk with h0 | h0
    · rcases mul_eq_zero.1 h0 with h2 | h2
      · exact absurd h2 (pow_ne_zero _ two_ne_zero)
      · exact absurd h2 hp
    · simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, P, Polynomial.eval_map]
      exact h0

end Adr58BB3S21Counter
