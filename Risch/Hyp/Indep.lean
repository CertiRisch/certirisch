import Risch.Hyp.Exists

/-!
# ADR 0011 S4: H11 and H12, the verdicts do not depend on the witness

Both are statements about the checks alone; they are proved in a realization over the algebraic
closure of `ℚ` (H10).
- **H11** (`checkInf_indep`): two Hermite witnesses' remainders `c_r/y` differ by a derivative
  (`((h₂ − h₁)·y)′`), so their residues at infinity agree (S2), and `resInfQ` is that residue up to
  a nonzero factor (`res_place4'`).
- **H12** (`checkLin_consistent`): a solution `b` for one certificate makes the other's `c_r/y`
  a derivative, so H6 bounds an antiderivative and H7 excludes its inconsistency vector.
-/

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial
open scoped Differential

/-- The curve check reads only `P`, `s`, `t`. -/
lemma checkCurve_with_h {inp : HypInput} (c : HypCert) (h : Lvl 0) :
    checkCurve inp { c with h := h } = checkCurve inp c := rfl

lemma crOf_with_h {inp : HypInput} (c c' : HypCert) :
    crOf inp { c with h := c'.h } = crOf inp c' := rfl

/-- **H11 (the residue refusal does not depend on the witness)** (ADR 0011, signed off). Two
Hermite witnesses that both leave polynomial numerators give the same verdict at infinity. -/
theorem checkInf_indep {inp : HypInput} {c₁ c₂ : HypCert} (h₁ : checkCurve inp c₁ = true)
    (hp₁ : isPoly (crOf inp c₁) = true) (hp₂ : isPoly (crOf inp c₂) = true) :
    checkInf inp c₁ = checkInf inp c₂ := by
  by_cases hodd : pdeg inp.P % 2 = 1
  · rw [checkInf, checkInf, hodd, show ((1 : ℕ) == 1) = true from rfl, Bool.true_or,
      Bool.true_or]
  have he : Even (pdeg inp.P) := Nat.even_iff.mpr (by omega)
  have h0' : pdeg inp.P % 2 = 0 := by omega
  rw [checkInf, checkInf, h0']
  simp only [show ((0 : ℕ) == 1) = false from rfl, Bool.false_or]
  set C := AlgebraicClosure ℚ
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_hypRealization h₁ C
  obtain ⟨h0, hh0⟩ := IsAlgClosed.exists_pow_nat_eq
    ((pcoeff inp.P (pdeg inp.P) : ℚ) : C) two_pos
  have hh0' : h0 ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero, eq_comm, Rat.cast_eq_zero] at hh0
    exact lc_ne_zero h₁ hh0
  set c₂' : HypCert := { c₁ with h := c₂.h }
  have h₂' : checkCurve inp c₂' = true := h₁
  have hp₂' : isPoly (crOf inp c₂') = true := hp₂
  set p := place4' h₁ he h0 hh0
  have r1 := res_place4' h₁ R he h0 hh0 hp₁
  have r2 := res_place4' h₁ R he h0 hh0 hp₂'
  have hdiff : R.ev (crOf inp c₁) / R.y =
      R.ev (crOf inp c₂') / R.y + ((R.ev c₂.h - R.ev c₁.h) * R.y)′ := by
    rw [← R.sub_deriv_eq_cr h₁, ← R.sub_deriv_eq_cr h₂', sub_mul, Derivation.map_sub]
    ring
  have hres : p.res h₁ R (R.ev (crOf inp c₁) / R.y) = p.res h₁ R (R.ev (crOf inp c₂') / R.y) := by
    rw [hdiff, Place.res_add, Place.res_deriv, add_zero]
  rw [r1, r2] at hres
  have : ((resInfQ inp.P (crOf inp c₁) : ℚ) : C) = ((resInfQ inp.P (crOf inp c₂') : ℚ) : C) := by
    exact mul_left_cancel₀ (inv_ne_zero hh0') (neg_inj.mp hres)
  have hq := Rat.cast_injective this
  rw [hq]; rfl

/-- **H12 (the linear verdict does not depend on the witness)** (ADR 0011, signed off). If two
checked certificates both pass every check, they agree on the answer kind: no `sol` next to an
`incons`. -/
theorem checkLin_consistent {inp : HypInput} {c₁ c₂ : HypCert}
    (h₁ : checkCurve inp c₁ && checkSrcH inp && isPoly (crOf inp c₁) && checkInf inp c₁ &&
      checkLin inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true)
    {b : Lvl 0} (hb : c₁.lin = .sol b) : ∀ lam, c₂.lin ≠ .incons lam := by
  intro lam hl
  simp only [Bool.and_eq_true] at h₁ h₂
  obtain ⟨⟨⟨⟨hc₁, -⟩, -⟩, -⟩, hlin₁⟩ := h₁
  obtain ⟨⟨⟨⟨hc₂, -⟩, hp₂⟩, -⟩, hlin₂⟩ := h₂
  simp only [checkLin, hb, Bool.and_eq_true, decide_eq_true_eq] at hlin₁
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_hypRealization hc₁ (AlgebraicClosure ℚ)
  have hv : ((R.ev b + R.ev c₁.h - R.ev c₂.h) * R.y)′ = R.ev (crOf inp c₂) / R.y := by
    rw [← R.sub_deriv_eq_cr hc₂]
    have h1 := R.deriv_b_y hc₁ hlin₁.2
    rw [← R.sub_deriv_eq_cr hc₁] at h1
    rw [sub_mul, add_mul, Derivation.map_sub, Derivation.map_add, h1]
    ring
  obtain ⟨-, bC, -, hdeg, heq⟩ := antideriv_poly_bound hc₂ R hp₂ hv
  exact checkLin_incons_sound hc₂ hl hlin₂ bC hdeg heq

end Risch.Hyp
