import Risch.Hyp.Split
import Risch.Hyp.EvenPart

/-!
# ADR 0011 S4: H8, soundness of `rischHyp`

**H8** (`rischHyp_sound`, signed off): every answer holds in every realization, for every
producer. The answers carry their checks, so:
- `integral`: `B·y = ((h + b)·y)′` (H3 and the checked identity `2P·b′ + P′·b = 2c_r`), and the
  even part splits off (H4);
- `notElementary`: an elementary integral of the source would give one of `B·y` (H4, H2), so of
  `c_r/y = B·y − (h·y)′`; H5 then gives an antiderivative in `L`, H6 bounds it, and H7 (the
  inconsistency vector) excludes it.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Hyp

open Risch Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Identities

variable {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true) (R : HypRealization inp C L)
include hc

lemma P_ne_zero : inp.P ≠ 0 := by
  intro h0
  have h3 : 3 ≤ pdeg inp.P := by
    simp only [checkCurve, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1.2
  rw [h0] at h3
  have : pdeg (0 : Lvl 0) = 0 := by rw [pdeg_eq, numQ]; rfl
  omega

lemma HypRealization.y_ne_zero : R.y ≠ 0 := by
  intro h0
  apply (_root_.map_ne_zero R.ev).mpr (P_ne_zero hc)
  rw [← R.rad, h0]; ring

/-- `(h·y)′ = (h′ + h·P′/(2P))·y`. -/
lemma HypRealization.deriv_mul_y (g : Lvl 0) :
    (R.ev g * R.y)′ = R.ev (D0 g + g * D0 inp.P / (2 * inp.P)) * R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  obtain ⟨-, hy⟩ := R.deriv (P_ne_zero hc) g
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy, (R.deriv (P_ne_zero hc) g).1]
  simp only [map_add, map_mul, map_div₀, map_ofNat]
  ring

/-- `B·y − (h·y)′ = c_r/y`. -/
lemma HypRealization.sub_deriv_eq_cr :
    R.ev inp.B * R.y - (R.ev c.h * R.y)′ = R.ev (crOf inp c) / R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hy := R.y_ne_zero hc
  rw [R.deriv_mul_y hc, crOf, map_mul, ← R.rad]
  simp only [map_add, map_sub, map_mul, map_div₀, map_ofNat]
  field_simp

/-- With the checked identity `2P·b′ + P′·b = 2c_r`: `(b·y)′ = c_r/y`. -/
lemma HypRealization.deriv_b_y {b : Lvl 0} (hb : Lop inp.P b = 2 * crOf inp c) :
    (R.ev b * R.y)′ = R.ev (crOf inp c) / R.y := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hy := R.y_ne_zero hc
  have hPe : R.ev inp.P ≠ 0 := (_root_.map_ne_zero R.ev).mpr (P_ne_zero hc)
  have hL := congrArg R.ev hb
  simp only [Lop, map_add, map_mul, map_ofNat] at hL
  rw [R.deriv_mul_y hc, eq_div_iff hy, mul_assoc, ← sq, R.rad]
  simp only [map_add, map_mul, map_div₀, map_ofNat]
  field_simp
  linear_combination hL

/-- The source value is `A + B·y`. -/
lemma HypRealization.srcVal_eq (hs : checkSrcH inp = true) :
    R.srcVal = R.ev inp.A + R.ev inp.B * R.y := by
  unfold checkSrcH at hs
  split at hs
  · rename_i u hu
    simp only [decide_eq_true_eq] at hs
    rw [HypRealization.srcVal, toH_sound R hu, hs.1, hs.2]
  · exact absurd hs (by simp)

end Identities

/-- An elementary integral of `f` gives one of `f − v′`. -/
lemma hasElementaryIntegralAnyConstants_sub_deriv {inp : HypInput} (R : HypRealization inp C L)
    {f : L} (v : L) (h : HasElementaryIntegralAnyConstants L f) :
    HasElementaryIntegralAnyConstants L (f - v′) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hf := liouville_anyConstants R.constantsAlgClosed h
  have hv : HasLF L (-v′) := ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, -v,
    by simp⟩
  rw [sub_eq_add_neg]
  exact (hasElementaryIntegral_of_hasLF (HasLF.add hf hv)).anyConstants

/-- A source accepted by `checkSrcH` names no generator (`toH` refuses `gen`). -/
lemma toH_hasGen {P : Lvl 0} {e : Risch.G0.XYExpr} {u : HElt} (he : toH P e = some u) :
    e.hasGen = false := by
  induction e generalizing u with
  | x => rfl
  | y => rfl
  | gen i => cases he
  | rat q => rfl
  | add a b iha ihb =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha, ihb hb]
  | neg a iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha]
  | mul a b iha ihb =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha, ihb hb]
  | inv a iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨va, ha, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha]
  | pow a k iha =>
    simp only [toH, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, -⟩ := he
    simp [Risch.G0.XYExpr.hasGen, iha ha]

lemma checkSrcH_hasGen {inp : HypInput} (h : checkSrcH inp = true) : inp.src.hasGen = false := by
  unfold checkSrcH at h
  split at h
  · next u hu => exact toH_hasGen hu
  · cases h

/-- H8 under E7's body as signed off before ADR 0011 amendment A (`HoldsOdd`, the even part left
as an integrand): the proof of H8, which S-E3 (`holds_iff_holdsOdd`) turns into H8 itself. -/
theorem rischHyp_soundOdd (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).HoldsOdd R := by
  generalize rischHyp prod inp = r
  rcases r with ⟨c, h, ⟨b, hb⟩⟩ | ⟨c, h, ⟨lam, hl⟩⟩ | why
  · -- integral
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, hlin⟩ := h
    simp only [checkLin, hb, Bool.and_eq_true, decide_eq_true_eq] at hlin
    refine ⟨checkSrcH_hasGen hsrc, ?_⟩
    rw [hb, LinWit.solVal, R.srcVal_eq hcur hsrc, add_mul, Derivation.map_add,
      R.deriv_b_y hcur hlin.2, ← R.sub_deriv_eq_cr hcur]
    ring
  · -- notElementary
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hcur, hsrc⟩, hfin⟩, hinf⟩, hlin⟩ := h
    refine ⟨checkSrcH_hasGen hsrc, ?_⟩
    show ¬ HasElementaryIntegralAnyConstants L R.srcVal
    rw [R.srcVal_eq hcur hsrc]
    intro hany
    have hB := (hasElementaryIntegral_odd_iff hcur R).2.mp hany
    have hcr := hasElementaryIntegralAnyConstants_sub_deriv R (R.ev c.h * R.y) hB
    rw [R.sub_deriv_eq_cr hcur] at hcr
    have hinf' : pdeg inp.P % 2 = 1 ∨ resInfQ inp.P (crOf inp c) = 0 := by
      simp only [checkInf, Bool.or_eq_true, beq_iff_eq] at hinf; exact hinf
    obtain ⟨v, hv⟩ := residueFree_algebraic hcur R hfin hinf' hcr
    obtain ⟨-, bC, -, hdeg, heq⟩ := antideriv_poly_bound hcur R hfin hv
    exact checkLin_incons_sound hcur hl hlin bC hdeg heq
  · -- refused
    trivial

/-- **H8 (soundness)** (ADR 0011, signed off; its meaning E7 amended by amendment A, 2026-11-20).
Every answer holds in every realization, for every producer. -/
theorem rischHyp_sound (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).Holds R :=
  (EvenPart.HypResult.holds_iff_holdsOdd R _).2 (rischHyp_soundOdd prod inp R)

/-- **H8′** (F3, signed off 2026-11-10; the corollary). An `integral` answer gives an elementary integral of the source
(H4 for the even part). -/
theorem rischHyp_hasElementaryIntegral (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) {c : HypCert}
    {h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) && checkInf inp c &&
      checkLin inp c = true} {hb : ∃ b, c.lin = .sol b}
    (he : rischHyp prod inp = .integral c h hb) : HasElementaryIntegral L R.srcVal := by
  have hid := rischHyp_soundOdd prod inp R
  rw [he] at hid
  replace hid := hid.2
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcur, hsrc⟩, -⟩, -⟩, -⟩ := h
  have hBy : R.ev inp.B * R.y = ((R.ev c.h + R.ev c.lin.solVal) * R.y)′ := by
    have := hid; rw [R.srcVal_eq hcur hsrc] at this; exact add_left_cancel this
  rw [R.srcVal_eq hcur hsrc]
  exact (hasElementaryIntegral_odd_iff hcur R).1.mpr (hasElementaryIntegral_of_eq_deriv hBy.symm)

end Risch.Hyp
