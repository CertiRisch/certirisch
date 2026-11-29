import Risch.G5.BasePt
import Risch.G5.K.PsiReg
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4, part 3 (step 2): `ψ = (x − x_A)^{Nd}·φ` lies in `R`

If `div φ = N·(E − d·A)` with `E ≥ 0`, then `ψ = (x − x_A)^{Nd}·φ` has no pole at any finite place:
at `A`, `ord ψ = Nd + N(E_A − d) = N·E_A ≥ 0`; elsewhere `ord ψ ≥ N·E ≥ 0` (`psi_regular` (deleted in debt 21 S7)). By P3a,
`ψ ∈ R = ℚ[x, y]/(yⁿ − f)` (`psi_inR` (deleted in debt 21 S7)).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- The Bézout identity of an eligible prime, as an equation. -/
lemma bezout_of_goodRed5 {p n : ℕ} {f : PQ} {gw : GoodW} (hp : goodRed5 p n f gw = true) :
    gw.s * f + gw.t * CPolynomial.derivative f = 1 := by
  have hp' := hp
  simp only [goodRed5, Bool.and_eq_true, decide_eq_true_eq] at hp'
  have : Fact p.Prime := ⟨hp'.1.1.1.1.1.1.1⟩
  exact Risch.G5.K.bezout_of_goodRed5K (gw := ⟨gw.s, gw.t⟩)
    ((Risch.K0.G5C.goodRed5K_eq (p := p) n f gw).trans hp)

end Risch.G5
