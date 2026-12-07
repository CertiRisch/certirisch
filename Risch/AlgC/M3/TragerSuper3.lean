import Risch.AlgC.M1.TragerSuper
import Risch.AlgC.M3.ResRational3
import Risch.AlgC.M3.ResInf3
import Risch.AlgC.M3.Bodies

/-!
# ADR 0060 S6a: `trager_super3` (M1-S9 on K1)

Milestone 1's proof reads `superM1` once: the `y^{≥1}` part's residues are rational (`res_upper_rat`). On K1 the
places at infinity differ: the `yᵏ` terms with `(n/g) ∣ k` can have nonzero residues there (`∫ x/√(x⁴+1)` has
`±1/2` at `∞±`), so milestone 1's "all zero at infinity" does not hold. The residue of `g − g₀` at a place at infinity
is `res g − res g₀`, rational because `g`'s residues are (the hypothesis) and `g₀`'s are at infinity
(`res_g0_inf_rat`). At finite places milestone 1's argument runs on its `_of` lemmas.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly Risch.AlgC.M3
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **The residues of the `y^{≥1}` part are rational** on K1 (`num.length ≤ n`, rational residues of `g`). -/
lemma res_upper_rat3 {inp : AlgInput} (hS : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) (R : AlgReal inp Ck L)
    (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R) ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, hd2⟩ := M2.kumSqf_shape hS hT
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · -- a finite place: milestone 1's argument
    have hU := (roots_of_res_rat_of hT hsq (by omega) hd hlen hT R (R.fK_irreducible_E (checkEis_eisOf_kum _ hS))
      (R.deg3 hS) hres).2
    have hh := checkHerm_hermOf_of hT hsq (by omega) (gOf inp) hd
    obtain ⟨-, hcop⟩ := herm_sound hh
    have hDrs : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf inp.C (gOf inp)).r.d)).Separable :=
      Polynomial.Separable.map (show (tp (hermOf inp.C (gOf inp)).r.d).Separable from hcop)
    obtain ⟨hup, -⟩ := up_decomp_of hT hsq (by omega) hd hlen R (R.deg3 hS)
    rw [← mem_Q_iff, hup, DPlace.res_add, DPlace.res_deriv, zero_add]
    haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
    obtain ⟨-, hYn⟩ := DPlace.y_reg_of R (R.deg3 hS) p hT hx
    rw [DPlace.res_fin_of R (R.deg3 hS) p hT hx he hse _ _ hDrs]
    split_ifs with hroot
    · have hmem : (p.φ R.y).coeff 0 ∈ ((X ^ inp.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval
          ((p.φ R.x).coeff 0)) : Ck[X]).roots) := by
        rw [mem_roots (X_pow_sub_C_ne_zero (by omega) _)]
        simp [hYn]
      have h := (mem_Q_iff _).2 (hU _ ((mem_roots hDrs.ne_zero).2 hroot) _ hmem)
      have heQ : (e : Ck) ∈ RingHom.fieldRange (algebraMap ℚ Ck) := by
        rw [show (e : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact ⟨_, rfl⟩
      rw [mul_div_assoc]
      exact mul_mem heQ h
    · exact zero_mem _
  · -- a place at infinity: `res g − res g₀`
    have h1 := (mem_Q_iff _).2 (hres p)
    have h2 := (mem_Q_iff _).2 (res_g0_inf_rat hS hd R p he hx)
    rw [← mem_Q_iff, DPlace.res_sub]
    exact sub_mem h1 h2

/-- **M3-K1-trager_super (`trager_super`; source: M1-S9 [Trager's step on G5's curves, rational residues; generalizes 'trager_core'; amendment
C],).** Generated K1 text (ADR 0060 part 2). -/
theorem trager_super3 {inp : AlgInput} (hS : S1K inp) (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R) := by
  obtain ⟨⟨hk, hd⟩, hrat⟩ := hS
  exact trager_super_of Ck L R (res_upper_rat3 hk hd hlen R (hrat Ck L R)) hel

end Risch.AlgC.M1
