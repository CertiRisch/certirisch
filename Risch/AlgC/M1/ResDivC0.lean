import Risch.AlgC.M1.ResDivPt
import Risch.AlgC.M1.DPlaceEx

/-!
# ADR 0054 stage M1e: the remainder's `y⁰` coordinate vanishes at the roots of `D` (M1-S19)

`c₀/D` is a derivative (`up_decomp`), so its residue at a place through a root `α` of `D`,
`e·c₀(α)/D′(α)` (`DPlace.res_fin`; a place by `exists_dplace`), is `0`: `c₀(α) = 0` (`c0_root`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.Hyp Polynomial HahnSeries
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)
local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)

/-- `c0_root` from its inputs (generalized in place, ADR 0060 S3). -/
theorem c0_root_of {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {T : PQ} (hT : superF inp.C = some T)
    (hsq : Squarefree (tp T)) (hd1 : 1 ≤ T.natDegree) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) (R : AlgReal inp Ck L) (hirr : Irreducible R.fK) (α : Ck)
    (hα : (mC (tp (hermOf inp.C (gOf inp)).r.d)).eval α = 0) :
    (mC (tp (lget (hermOf inp.C (gOf inp)).r.c 0))).eval α = 0 := by
  classical
  have hn2 : 2 ≤ inp.C.n := two_le_n_of_superF hT
  have hdeg := R.deg_of hirr
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ‹Fact (Irreducible inp.C.toPolyK)›
  set HW := hermOf inp.C (gOf inp) with hHW
  have hh := checkHerm_hermOf_of hT hsq hd1 (gOf inp) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDsep : (mC (tp HW.r.d)).Separable :=
    Polynomial.Separable.map (show (tp HW.r.d).Separable from hcop)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((tCk (Ck := Ck) T).eval α) (by omega : 0 < inp.C.n)
  obtain ⟨p, Dp, hpψ, -, -⟩ := exists_dplace_of R hirr hdeg hT hsq hd1 α β hβ
  have hx : p.φ R.x = Dp.s := by rw [← R.ψ_X, hpψ, Hyp.expand_X]
  have hsα : (1 : WithTop ℤ) ≤ (Dp.s - Cc α).orderTop := by
    rw [Dp.hse]; exact_mod_cast Dp.he
  have hc0 : Dp.s.coeff 0 = α := by
    have := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := Dp.s - Cc α) (i := 0) (lt_of_lt_of_le (by norm_num) hsα)
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_eq_zero] at this
    exact this
  have hx0 : (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop := by
    rw [hx, show Dp.s = (Dp.s - Cc α) + Cc α by ring]
    refine le_trans (le_min (le_trans (by norm_num) hsα) ?_) HahnSeries.min_orderTop_le_orderTop_add
    by_cases h0 : α = 0
    · rw [h0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · rw [HahnSeries.C_apply, HahnSeries.orderTop_single h0]; rfl
  have hse : (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (Dp.e : WithTop ℤ) := by
    rw [hx, hc0]; exact Dp.hse
  have hres := DPlace.res_fin_of R hdeg p hT hx0 Dp.he hse 1 (fun _ => mC (tp (lget HW.r.c 0))) hDsep
  rw [hx, hc0, if_pos hα] at hres
  obtain ⟨-, hr0⟩ := up_decomp_of hT hsq hd1 hd hlen R hdeg
  have hlhs : (∑ k ∈ Finset.range 1, R.ψ (algebraMap Ck[X] (RatFunc Ck) ((fun _ => mC (tp (lget HW.r.c 0))) k)) *
      R.y ^ k) / R.ψ (algebraMap Ck[X] (RatFunc Ck) (mC (tp HW.r.d))) =
      (-(R.ψ (algebraMap Ck[X] (RatFunc Ck) (mC (tp (lget HW.h.c 0))) /
        algebraMap Ck[X] (RatFunc Ck) (mC (tp HW.h.d)))))′ := by
    rw [Finset.sum_range_one, pow_zero, mul_one, ← map_div₀, hr0, map_neg]
  rw [hlhs, DPlace.res_deriv, Finset.sum_range_one, pow_zero, mul_one] at hres
  have hD'0 : (mC (tp HW.r.d)).derivative.eval α ≠ 0 := by
    intro h0
    exact hDsep.aeval_derivative_ne_zero (x := α) (by rw [Polynomial.coe_aeval_eq_eval]; exact hα)
      (by rw [Polynomial.coe_aeval_eq_eval]; exact h0)
  have he0 : ((Dp.e : ℤ) : Ck) ≠ 0 := by have := Dp.he; exact_mod_cast (by omega : Dp.e ≠ 0)
  rcases mul_eq_zero.1 ((div_eq_zero_iff.1 hres.symm).resolve_right hD'0) with h | h
  · exact absurd h he0
  · exact h

theorem c0_root {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) (R : AlgReal inp Ck L) (α : Ck)
    (hα : (mC (tp (hermOf inp.C (gOf inp)).r.d)).eval α = 0) :
    (mC (tp (lget (hermOf inp.C (gOf inp)).r.c 0))).eval α = 0 := by
  obtain ⟨T, -, -, hT, hsq, hd1, -⟩ := superM1_in hS
  exact c0_root_of hT hsq hd1 hd hlen R (R.fK_irreducible hS) α hα

end Risch.AlgC.M1
