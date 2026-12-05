import Risch.AlgC.M3.InfCount3
import Risch.AlgC.M3.RiemDA3

/-!
# ADR 0060 stage S4: M3-S7 `inf_wdegK_all` (pole bounds at every place at infinity), verbatim

The route (cyclic-specific, through the K1 model rather than the automorphism `y ↦ ζy` over `K(ζₙ)`): over
`Ck = K̄`, every point `.inr u` lies over a place `w` at infinity (`over_inr_exists`), where the order of `z`
is `−log v_w(z)` (`ordK3_bridge_inf_gen`, the bridge at infinity over any algebraically closed `Ck`) and
`log v_w(x) = e` (`log_val_x_of_over`). So the bound at every `w` is `ord ≥ −e·M` at every `.inr u`, and
`weight_le_inf3` turns that into `e·deg bⱼ + β·j ≤ e·M`; multiplying by `g` gives the text.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.G5 Risch.NumField
open scoped Differential

section Gen

open Polynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- `superF`'s polynomial is nonzero (`Yⁿ` is reducible for `n ≥ 2`). -/
lemma superF_ne_zero3 {f : Poly K} (hf : Risch.GC.K.superF C = some f) : f ≠ 0 := by
  rintro rfl
  have hn := Risch.G5.K.two_le_n_of_superFK hf
  have hirr : Irreducible C.toPoly :=
    (Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K) (Risch.GC.K.toPoly_monic C)).2
      (Fact.out : Irreducible C.toPolyK)
  rw [Risch.G5.K.toPoly_of_superFK C hf, CPolynomial.toPoly_zero, Polynomial.C_0, sub_zero,
    show C.n = (C.n - 1) + 1 by omega, pow_succ] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · exact Polynomial.not_isUnit_X ((isUnit_pow_iff (by omega : C.n - 1 ≠ 0)).1 h)
  · exact Polynomial.not_isUnit_X h

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **The bridge at infinity over any algebraically closed `Ck`** (`ordK_bridge_infσ3`'s proof, which reads
nothing of `PadicAlgCl p`). -/
theorem ordK3_bridge_inf_gen (σ : K →+* Ck) {f : Poly K} (hf : Risch.GC.K.superF C = some f) (hf0 : f ≠ 0)
    (w : Risch.GC.K.InfPlace C) (z : FF C) (b : Fin C.n → Polynomial K) (hz : Risch.G5.K.InRK C z b)
    (hz0 : z ≠ 0) (u0 : Ck) (hu : OverPlσ3 σ C f (.inr w) (.inr u0)) :
    ordK3 C.n ((CPolynomial.toPoly f).map σ) (fun k => (b k).map σ) (.inr u0) =
      ((-(WithZero.log (Risch.GC.K.Place.val C (.inr w) z)) : ℤ) : WithTop ℤ) := by
  classical
  obtain ⟨hV, -, -⟩ := superF_validK hf
  have hn2 : 2 ≤ C.n := by
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  have htp0 : CPolynomial.toPoly f ≠ 0 := fun h =>
    hf0 (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  set F := (CPolynomial.toPoly f).map σ with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 htp0
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, natDegree_map_eq_of_injective σ.injective, CPolynomial.natDegree_toPoly]
  have hnK : (C.n : Ck) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  obtain ⟨he, -, -, hpt⟩ := infDatumK1_spec C.n F hnK hF0
  obtain ⟨hR, hP⟩ := hu
  have hR' : (infDatumK1 C.n F).R.IsRoot u0 := by
    have h1 : (infDatumK1 C.n F).R = ((infDatumK1 C.n (CPolynomial.toPoly f)).R).map σ := by
      show X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff = _
      rw [show (infDatumK1 C.n (CPolynomial.toPoly f)).R =
        X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff from rfl,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hF,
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
  have hY : Y' ^ C.n = (CPolynomial.toPoly f).eval₂ ((HahnSeries.C : Ck →+* LaurentSeries Ck).comp σ) X' := by
    rw [hcurve, hF, Polynomial.eval₂_map]
  have hbr := branch_overPl hf hf0 σ X' Y' hX hY u0 hXo hzo hzv hunif w hP z hz0
  have hΦz : branchEmb hf σ X' Y' hX hY z = evalBr (fun k => (b k).map σ) ((infDatumK1 C.n F).br u0) := by
    rw [hz, map_sum, evalBr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, branchEmb_y, ← IsScalarTower.algebraMap_apply, branchEmb_poly, Polynomial.eval₂_map]
  have hΦ0 : branchEmb hf σ X' Y' hX hY z ≠ 0 := (_root_.map_ne_zero _).2 hz0
  show ordInfDatum (infDatumK1 C.n F) (fun k => (b k).map σ) u0 = _
  rw [ordInfDatum, ← hΦz, ← HahnSeries.order_eq_orderTop_of_ne_zero hΦ0, hbr]

end Gen

/-- **M3-S7 (`inf_wdegK` at every place at infinity, through `y ↦ ζy`).** If `z ∈ R` has, at **every**
place at infinity, a pole no worse than `x^M`'s, then every coordinate satisfies
`n·deg bⱼ + j·deg f ≤ n·M` (spike C4a, C4d: the bound read at one place alone fails, `y − x²` on
`y² = x⁴ + 1`). -/
theorem inf_wdegK_all {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (b : Fin C.n → Polynomial K) (z : FF C) (hz : Risch.G5.K.InRK C z b) (M : ℕ)
    (hval : ∀ w : Risch.GC.K.InfPlace C,
      Risch.GC.K.Place.val C (.inr w) z ≤ Risch.GC.K.Place.val C (.inr w) (xF C) ^ M) :
    ∀ j : Fin C.n, b j ≠ 0 → C.n * (b j).natDegree + (j : ℕ) * f.natDegree ≤ C.n * M := by
  classical
  intro j hj
  have hf0 := superF_ne_zero3 hf
  have hn := Risch.G5.K.two_le_n_of_superFK hf
  let _ : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set σ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K) with hσ
  have htp0 : CompPoly.CPolynomial.toPoly f ≠ 0 := fun h =>
    hf0 (CompPoly.CPolynomial.toPoly_injective (h.trans CompPoly.CPolynomial.toPoly_zero.symm))
  set F := (CompPoly.CPolynomial.toPoly f).map σ with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 htp0
  have hFd : F.natDegree = f.natDegree := by
    rw [hF, Polynomial.natDegree_map_eq_of_injective σ.injective, CompPoly.CPolynomial.natDegree_toPoly]
  have hnK : (C.n : AlgebraicClosure K) ≠ 0 := by exact_mod_cast (show C.n ≠ 0 by omega)
  have hz0 : z ≠ 0 := Risch.G5.K.ne_zero_of_inRK C hf hz (fun h => hj (congrFun h j))
  set g := Nat.gcd C.n f.natDegree with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set e := C.n / g with he
  set β := f.natDegree / g with hβ
  have heg : e * g = C.n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = f.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hroot : ∀ u, (infDatumK1 C.n F).R.IsRoot u →
      ((infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R.map σ).IsRoot u := by
    intro u hu
    have h1 : (infDatumK1 C.n F).R = ((infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R).map σ := by
      show Polynomial.X ^ Nat.gcd C.n F.natDegree - Polynomial.C F.leadingCoeff = _
      rw [show (infDatumK1 C.n (CompPoly.CPolynomial.toPoly f)).R =
        Polynomial.X ^ Nat.gcd C.n (CompPoly.CPolynomial.toPoly f).natDegree -
          Polynomial.C (CompPoly.CPolynomial.toPoly f).leadingCoeff from rfl,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hF,
        Polynomial.natDegree_map_eq_of_injective σ.injective, Polynomial.leadingCoeff_map_of_injective σ.injective]
    rw [← h1]; exact hu
  have key : ∀ u, (infDatumK1 C.n F).R.IsRoot u →
      ((-((e * M : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ ordK3 C.n F (fun k => (b k).map σ) (.inr u) := by
    intro u hu
    obtain ⟨w, hw⟩ := over_inr_exists hf hf0 σ u (hroot u hu)
    rw [ordK3_bridge_inf_gen σ hf hf0 w z b hz hz0 u hw]
    have hx := log_val_x_of_over hf hf0 σ u w hw
    have hvz : Risch.GC.K.Place.val C (.inr w) z ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 hz0)
    have hvx : Risch.GC.K.Place.val C (.inr w) (xF C) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((RingEquiv.map_ne_zero_iff _).2 (Risch.GC.K.xF_ne_zero C))
    have hle : WithZero.log (Risch.GC.K.Place.val C (.inr w) z) ≤ (M : ℤ) * e := by
      rw [WithZero.log_le_iff_le_exp hvz]
      calc Risch.GC.K.Place.val C (.inr w) z ≤ Risch.GC.K.Place.val C (.inr w) (xF C) ^ M := hval w
        _ = WithZero.exp ((M : ℤ) * e) := by
          rw [← WithZero.exp_log hvx, hx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact WithTop.coe_le_coe.2 (by push_cast; linarith)
  have hbj : (b j).map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).2 hj
  have hw := weight_le_inf3 C.n hnK F hF0 (fun k => (b k).map σ) (e * M) key j hbj
  rw [hFd, Polynomial.natDegree_map_eq_of_injective σ.injective] at hw
  generalize (b j).natDegree = a at hw ⊢
  generalize (j : ℕ) = jj at hw ⊢
  change e * a + β * jj ≤ e * M at hw
  have h2 := Nat.mul_le_mul_right g hw
  rw [← heg, ← hβg]
  nlinarith [h2]

end Risch.AlgC.M3
