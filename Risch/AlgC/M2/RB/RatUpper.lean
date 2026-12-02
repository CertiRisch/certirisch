import Risch.AlgC.M2.RB.RatS1
import Risch.AlgC.M2.RB.RedRed
import Risch.AlgC.M2.RB.ResRoot
import Risch.AlgC.M1.RunNE
import Risch.AlgC.M2.RB.TorsionK

/-!
# ADR 0058 part B, B5 (for M2-S1): the rational-residue path through `upper J`

Where `ratCert` does not answer (`g₀`'s residues irrational, e.g. `iB`), `J = red inp` is not in `S1`,
but its upper part `upper J` is when the upper residue factors are linear: its residues are `e·z` with
`z = 0` or a root of `resPoly (upper J)` (M2-S21′ `res_root`), all rational. M1's and part A's residue
lemmas then apply at `upper J`, which reduces to itself and has `J`'s residue divisor.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial

set_option linter.unusedSectionVars false

lemma upper_upper (J : AlgInput) : upper (upper J) = upper J := by
  simp [upper]

lemma red_upper_red (inp : AlgInput) (hS : superM1 inp.C = true) :
    red (upper (red inp)) = upper (red inp) := by
  unfold red
  congr 1
  refine yreduce_of_length _ _ _ ?_
  have hl : (red inp).num.length = inp.C.n := by simp [red, yreduce]
  simp only [upper, List.length_cons, List.length_drop]
  show (red inp).num.length - 1 + 1 = inp.C.n
  obtain ⟨T, -, hn2, -⟩ := infData_facts hS
  omega

lemma gOf_upper (J : AlgInput) : gOf (upper J) = gOf J := by
  simp only [gOf, upper_upper]
  rfl

lemma resDivOf_upper (F : FactorDeliverable) (J : AlgInput) : resDivOf F (upper J) = resDivOf F J := by
  simp only [resDivOf, gOf_upper]
  rfl

/-- **`S1 (upper J)`** when the upper residue factors are linear. -/
theorem S1_upper (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hU : (factorQ (resPoly (upper (red inp)))).all (fun fe => fe.1.natDegree == 1) = true) :
    S1 (upper (red inp)) := by
  refine ⟨hS, hd, fun Ck L _ _ _ _ _ _ _ R p => ?_⟩
  let RJ : AlgReal (red inp) Ck L := ⟨R.x, R.y, R.x_deriv, R.curve, R.const, R.constants, R.gen⟩
  have e1 : R.gVal = RJ.toUpper.gVal := rfl
  have hS' : superM1 (red inp).C = true := hS
  rw [e1, gVal_toUpper hS' RJ]
  obtain ⟨e, z, -, hez, hz⟩ := res_root (inp := red inp) ⟨hS', hd⟩ (length_red inp) RJ p
  rw [hez]
  rw [red_red] at hz
  obtain ⟨T, hT, -⟩ := infData_facts hS'
  have hP0 := resPoly_upper_ne_zero (Ck := Ck) hS' hd hT
  have hzQ : z ∈ Set.range (algebraMap ℚ Ck) := by
    rcases hz with rfl | hz
    · exact ⟨0, map_zero _⟩
    · refine (factorQ_linear_iff (Ck := Ck) _ hP0).1 hU z ?_
      have htp : CPolynomial.toPoly (resPoly (upper (red inp))) ≠ 0 := fun h =>
        hP0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero htp), Polynomial.IsRoot, Polynomial.eval_map]
      exact hz
  obtain ⟨q, rfl⟩ := hzQ
  exact ⟨(e : ℚ) * q, by simp⟩

end Risch.AlgC.M2
