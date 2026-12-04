import Risch.AlgC.M3.BridgeId3

/-!
# ADR 0060 stage S4: the K1 texts of the bridge at infinity (D-S2 at `∞`)

`ordK_bridge_infσ3`: the producer's branch at `u` meets M3-S13 (`infDatumK1_spec`, `f ≠ 0` from the Bézout
pair), so it is a place (`branch_place`), `OverPlσ3`'s place (`branch_overPl`), and `ordK3` there is the
branch's order.
-/

section
namespace Risch.G5.K
open Risch.GC Risch.GC.K
open Polynomial Risch.GC CompPoly IsDedekindDomain
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
set_option quotPrecheck false in
local notation "ιA" => algebraMap (Polynomial K) (FF C)
/-- **M3-K1-ordK_bridge_infσ (`ordK_bridge_infσ`; source: D-S2 at '∞').** Generated K1 text (ADR 0060 part 2). -/
theorem ordK_bridge_infσ3 {p : ℕ} [Fact p.Prime] (σ : K →+* PadicAlgCl p) (f : (Poly K)) (hf : Risch.GC.K.superF C = some f)
    (gw : (GoodWK K)) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (w : Risch.GC.K.InfPlace C)
    (z : FF C) (b : Fin C.n → Polynomial K) (hz : InRK C z b) (hz0 : z ≠ 0) (u : Risch.AlgC.M3.PtK3 (PadicAlgCl p))
    (hu : Risch.AlgC.M3.OverPlσ3 σ C f (.inr w) u) :
    Risch.AlgC.M3.ordK3 C.n (toKKσ σ (CPolynomial.toPoly f)) (fun k => toKKσ σ (b k)) u =
      ((-(WithZero.log (Risch.GC.K.Place.val C (.inr w) z)) : ℤ) : WithTop ℤ) := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero, CPolynomial.derivative_zero, mul_zero, add_zero] at hgw
    exact zero_ne_one hgw
  obtain ⟨hV, -, -⟩ := superF_validK hf
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have htp0 : CPolynomial.toPoly f ≠ 0 := fun h => hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  set F := toKKσ σ (CPolynomial.toPoly f) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 htp0
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, toKKσ, natDegree_map_eq_of_injective σ.injective, CPolynomial.natDegree_toPoly]
  have hnK : (C.n : PadicAlgCl p) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  obtain ⟨he, -, -, hpt⟩ := infDatumK1_spec C.n F hnK hF0
  cases u with
  | inl _ => exact absurd hu (by simp [OverPlσ3])
  | inr u0 =>
  obtain ⟨hR, hP⟩ := hu
  have hR' : (infDatumK1 C.n F).R.IsRoot u0 := by
    have h1 : (infDatumK1 C.n F).R = ((infDatumK1 C.n (CPolynomial.toPoly f)).R).map σ := by
      show X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff = _
      rw [show (infDatumK1 C.n (CPolynomial.toPoly f)).R =
        X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff from rfl,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hF, toKKσ,
        natDegree_map_eq_of_injective σ.injective, leadingCoeff_map_of_injective σ.injective]
    rw [h1]; exact hR
  obtain ⟨hcurve, hXo, hzo, hzv, hunif⟩ := hpt u0 hR'
  set X' := ((infDatumK1 C.n F).br u0).1 with hX'
  set Y' := ((infDatumK1 C.n F).br u0).2 with hY'
  have heK : (infDatumK1 C.n F).e = C.n / Nat.gcd C.n f.natDegree := by
    show C.n / Nat.gcd C.n F.natDegree = _; rw [hFd]
  have hab : (infDatumK1 C.n F).a = (zExpK1 C.n f.natDegree).1 ∧
      (infDatumK1 C.n F).b = (zExpK1 C.n f.natDegree).2 := by
    show (zExpK1 C.n F.natDegree).1 = _ ∧ (zExpK1 C.n F.natDegree).2 = _; rw [hFd]; exact ⟨rfl, rfl⟩
  rw [heK] at hXo
  rw [hab.1, hab.2] at hzo hzv
  have hX : Risch.Hyp.IsTransc X' := isTransc_of_neg (by exact_mod_cast he.trans_eq heK) hXo
  have hY : Y' ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : PadicAlgCl p →+* LaurentSeries (PadicAlgCl p)).comp σ) X' := by
    rw [hcurve, hF, toKKσ, Polynomial.eval₂_map]
  have hbr := branch_overPl hf hf0 σ X' Y' hX hY u0 hXo hzo hzv hunif w hP z hz0
  have hΦz : branchEmb hf σ X' Y' hX hY z = evalBr (fun k => toKKσ σ (b k)) ((infDatumK1 C.n F).br u0) := by
    rw [hz, map_sum, evalBr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, branchEmb_y, ← IsScalarTower.algebraMap_apply, branchEmb_poly, toKKσ,
      Polynomial.eval₂_map]
  have hΦ0 : branchEmb hf σ X' Y' hX hY z ≠ 0 := (_root_.map_ne_zero _).2 hz0
  show Risch.AlgC.M3.ordInf (infDatumK1 C.n F) (fun k => toKKσ σ (b k)) u0 = _
  rw [Risch.AlgC.M3.ordInf, ← hΦz, ← HahnSeries.order_eq_orderTop_of_ne_zero hΦ0, hbr]
end Risch.G5.K
end
