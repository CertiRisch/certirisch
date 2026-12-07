import Risch.AlgC.M2.RB.RemBlocks

/-!
# ADR 0058 part B, B4: `bReduce` preserves the remainder's value (T11 at B4, fix 3)
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {J : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- Exact division by a monic `g` dividing `p` (`p %ₘ g = 0`): `p = g·(p /ₘ g)`. -/
lemma eq_mul_divByMonic {p g : PQ} (hg : g.monic) (h : p.modByMonic g = 0) : p = g * p.divByMonic g := by
  apply CPolynomial.toPoly_injective
  have hm := (CPolynomial.monic_toPoly_iff g).1 hg
  have h1 := Polynomial.modByMonic_add_div (tp p) (tp g)
  have h2 := congrArg CPolynomial.toPoly h
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hg, CPolynomial.toPoly_zero] at h2
  rw [CPolynomial.toPoly_mul, CPolynomial.divByMonic_toPoly_eq_divByMonic _ _ hg]
  rw [h2, zero_add] at h1
  exact h1.symm

/-- **`bReduce` keeps the denominator nonzero and the value** (from the Eisenstein check alone). -/
theorem eVal_bReduce_E (hS : checkEis J.C (eisOf J.C) = true) (R : AlgReal J Ck L) (e : BElt) (hd : e.d ≠ 0) :
    (bReduce e).d ≠ 0 ∧ (R.toGE hS).eVal (powB J.C.n) (bReduce e) = (R.toGE hS).eVal (powB J.C.n) e := by
  unfold bReduce
  dsimp only
  set g := e.c.foldl (fun g c => (CPolynomial.normXgcd g c).1) e.d
  split_ifs with hc
  swap
  · exact ⟨hd, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨-, hgm⟩, hdg⟩, hcg⟩ := hc
  have hdd := eq_mul_divByMonic hgm hdg
  have hg0 : g ≠ 0 := fun h0 => hd (by rw [hdd, h0, zero_mul])
  have hd' : e.d.divByMonic g ≠ 0 := fun h0 => hd (by rw [hdd, h0, mul_zero])
  refine ⟨hd', ?_⟩
  have hvg : (R.toGE hS).vx g ≠ 0 := GReal.vx_ne _ hg0
  rw [GReal.eVal, GReal.eVal]
  conv_rhs => rw [hdd]
  rw [GReal.vx_mul, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hck : lget e.c k = g * lget (e.c.map (·.divByMonic g)) k := by
    by_cases hk : k < e.c.length
    · rw [lget, lget, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk),
        List.getElem_map]
      exact eq_mul_divByMonic hgm (hcg _ (List.getElem_mem _))
    · rw [lget, lget, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hk),
        mul_zero]
  rw [hck, GReal.vx_mul]
  field_simp

/-- **`bReduce` keeps the denominator nonzero and the value.** -/
theorem eVal_bReduce (hS : superM1 J.C = true) (R : AlgReal J Ck L) (e : BElt) (hd : e.d ≠ 0) :
    (bReduce e).d ≠ 0 ∧ (R.toG hS).eVal (powB J.C.n) (bReduce e) = (R.toG hS).eVal (powB J.C.n) e :=
  eVal_bReduce_E (checkEis_eisOf _ hS) R e hd

/-- The reduced remainder as an input has the same integrand (from the Eisenstein check alone). -/
theorem gVal_remIn_bReduce_E (hS : checkEis J.C (eisOf J.C) = true) (R : AlgReal J Ck L) (e : BElt)
    (hd : e.d ≠ 0) : (R.toRem (bReduce e)).gVal = (R.toRem e).gVal := by
  rw [gVal_remIn_E hS R, gVal_remIn_E hS R, (eVal_bReduce_E hS R e hd).2]

/-- The reduced remainder as an input has the same integrand. -/
theorem gVal_remIn_bReduce (hS : superM1 J.C = true) (R : AlgReal J Ck L) (e : BElt) (hd : e.d ≠ 0) :
    (R.toRem (bReduce e)).gVal = (R.toRem e).gVal :=
  gVal_remIn_bReduce_E (checkEis_eisOf _ hS) R e hd

end Risch.AlgC.M2
