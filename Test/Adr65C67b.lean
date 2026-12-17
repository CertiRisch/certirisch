import Risch.GC.C6.C5b.OfQ
import Risch.NumField.ServiceNF
import Risch.GC.R2Decide
import Risch.AlgC.M2.RB.Avg

/-!
# ADR 0065 C6-7b: probes over `ℚ(√2)` (§23.8), against the library's `K`-definitions

The draft's probes (`~/scratch/adr65/c67b/draft-v1-frozen/Probes.lean`, sha256 `674af974…`), now reading
`Risch.GC.C5b.OverK`'s definitions: the certificates over `ℚ(√2)` check; good reduction at some of the service's
degree-one primes; the junk prime is rejected (standing probe: trivial witness); the point `(0, √2)`, not rational,
passes `checkPtAK`, a perturbed point and an empty `a` do not (degenerate size); the zero tube fails `checkTubeK`
(trivial witness).
-/

open CompPoly Polynomial Risch.GC Risch.GC.K Risch.GC.C5b.OverK

namespace Adr65C67b

section Probes

open Risch.NumField Risch.GC.R2

/-- `ℚ(√2) = ℚ[z]/(z² − 2)` (ADR 0058 B3's `P₂`). -/
def P₂ : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[-2, 0], 0⟩

lemma poly_P₂ : P₂.poly = X ^ 2 - Polynomial.C 2 := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, P₂]
  erw [Fin.sum_univ_two]
  simp
  ring

instance factP₂ : Fact (Irreducible P₂.poly) :=
  ⟨by rw [poly_P₂]; exact X_pow_sub_C_irreducible_of_prime Nat.prime_two Risch.AlgC.M2.rat_sq_ne_two⟩

abbrev K₂ := NF P₂

/-- `y² = x² + 2` over `ℚ(√2)`, whose point `(0, √2)` is not rational. -/
def Cc : Curve K₂ := ⟨2, [CPolynomial.C (-2) - CPolynomial.X ^ 2, 0]⟩
/-- `Ce1` (`y³ + xy − x⁷ − 1`) over `ℚ(√2)`. -/
def Ce : Curve K₂ := ⟨3, [CPolynomial.C (-1) - CPolynomial.X ^ 7, CPolynomial.X, 0]⟩

def Rb (b : ℕ) : DegOnePrime K₂ := (degOnePrimeNF P₂).find b 1
instance (b : ℕ) : Fact (Rb b).p.Prime := ⟨(degOnePrimeNF P₂).prime b 1⟩

def goodAt₂ (C : Curve K₂) (b : ℕ) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => Risch.GC.C6.goodRedCK (Rb b) C B mc Bi mci δ
  | _ => false

def junk₂ : DegOnePrime K₂ := ⟨5, fun _ => true, fun _ => 1⟩
instance : Fact (junk₂.p).Prime := ⟨by decide⟩

def junkGood₂ (C : Curve K₂) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => Risch.GC.C6.goodRedCK junk₂ C B mc Bi mci δ
  | _ => true

/-- `checkPtAK` at `x_A = 0` with `a = [1, y_A]`, on `Cc`'s certificate. -/
def ptCc (yA : K₂) : Bool := match absIrrDecide Cc with
  | .accept _ mc _ _ _ => checkPtAK Cc.n mc 0 [1, yA]
  | _ => false

def tubeZero (C : Curve K₂) (b : ℕ) : Bool := match absIrrDecide C with
  | .accept _ mc _ _ _ => checkTubeK (Rb b) C.n mc 0 [1, NF.gen] (List.replicate C.n 0)
  | _ => true

def accepted (C : Curve K₂) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => Risch.GC.AC.checkAccept C B mc Bi mci δ
  | _ => false

-- the certificates over `ℚ(√2)` exist and check
#guard accepted Cc && accepted Ce
-- good reduction at some of the service's degree-one primes of `ℚ(√2)`
#guard goodAt₂ Ce 10 || goodAt₂ Ce 20 || goodAt₂ Ce 30
#guard goodAt₂ Cc 10 || goodAt₂ Cc 20 || goodAt₂ Cc 30
-- trivial witness: the junk prime
#guard !junkGood₂ Ce && !junkGood₂ Cc
-- a point over `ℚ(√2)` that is not rational passes `checkPtAK`; perturbed coordinates and an empty `a` do not
#guard ptCc NF.gen
#guard !ptCc (NF.gen + 1)
#guard match absIrrDecide Cc with
  | .accept _ mc _ _ _ => !checkPtAK Cc.n mc 0 []
  | _ => false
-- degenerate witness: the zero tube fails `checkTubeK`
#guard !tubeZero Cc 10

end Probes

end Adr65C67b
