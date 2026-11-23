import Risch.AlgC.M1.ResRational

/-!
# ADR 0054 stage M1e: M1-S22 `res_upper_branch` (amendment C: with `num.length ≤ n`)

At a place where `y` has nonzero order, the `y^{≥1}` part `g − g₀` has no residue (Trager
pp. 62–63). The route is the lead's (amendment C item 1), not the automorphism argument. By
`up_decomp`, `g − g₀ = h′ + Σₖ cₖ yᵏ/D`. Then:
- **at a finite place** `y` has positive order, so `y(0) = 0` and the remainder's value is `c₀(α)`.
  That vanishes when `D(α) = 0`, because `c₀/D` is a derivative (no residue).
- **at a place over `∞`**, `res_inf_y` covers the terms with `k ≥ 1`, and `k = 0` is a derivative.

Amendment C's counterexample (`Test/Adr54Cex.lean`) shows `hlen` is needed.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- **M1-S22 (no residues of the `y^{≥1}` part at branch places; Trager pp. 62–63; amendment C).**
At a place where `y` has nonzero order (over a root of `T`, or at infinity), the residue of
`(g − g₀) dx` is `0`, for an input with at most `n` coordinates. -/
theorem res_upper_branch {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hy : (p.φ R.y).order ≠ 0) : p.res (R.gVal - g0Val R) = 0 := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, -⟩ := infData_facts hS
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf inp.C (gOf inp)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf inp.C (gOf inp)).r.d).Separable from hcop)
  obtain ⟨hup, hr0⟩ := up_decomp hS hd hlen R
  rw [hup, DPlace.res_add, DPlace.res_deriv, zero_add]
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · -- a finite place: `y(0) = 0`
    obtain ⟨hY0, -⟩ := DPlace.y_reg hS R p hT hx
    have hy0 : (p.φ R.y).coeff 0 = 0 := by
      have hne : p.φ R.y ≠ 0 := by
        intro h0; rw [h0] at hy; exact hy (by simp)
      have hpos : (0 : WithTop ℤ) < (p.φ R.y).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at hY0 ⊢
        exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne (WithTop.coe_le_coe.1 hY0) (Ne.symm hy))
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop hpos
    rw [DPlace.res_fin hS R p hT hx he hse _ _ hDrs, hy0]
    split_ifs with hroot
    · -- `c₀(α) = 0`: `c₀/D` is a derivative
      have h := congrArg p.res hr0
      rw [map_div₀ R.ψ] at h
      rw [DPlace.res_fin_rat hS R p hT hx he hse _ hDrs, if_pos hroot, ← neg_one_mul,
        show (-1 : L) = algebraMap Ck L (-1) by simp, DPlace.res_const_mul, DPlace.res_deriv, mul_zero] at h
      have hd' : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf inp.C (gOf inp)).r.d)).derivative.eval ((p.φ R.x).coeff 0) ≠ 0 := by
        have := hDrs.aeval_derivative_ne_zero (x := (p.φ R.x).coeff 0) (by rw [coe_aeval_eq_eval]; exact hroot)
        rwa [coe_aeval_eq_eval] at this
      have he0 : (e : Ck) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
      have hc0 : (Polynomial.map (algebraMap ℚ Ck) (tp (lget (hermOf inp.C (gOf inp)).r.c 0))).eval ((p.φ R.x).coeff 0) = 0 :=
        ((mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hd')).resolve_left he0)
      have hn : 0 < inp.C.n := by obtain ⟨_, _, hn2, _⟩ := infData_facts hS; omega
      rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, mul_zero])
        (fun h => absurd (Finset.mem_range.2 hn) h), pow_zero, mul_one, hc0, mul_zero, zero_div]
    · rfl
  · -- over `∞`
    rw [Finset.sum_div, DPlace.res_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [mul_div_right_comm, ← map_div₀]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
        DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
    · exact res_inf_y hS R p he hx hk1 (Finset.mem_range.1 hk) _

end Risch.AlgC.M1
