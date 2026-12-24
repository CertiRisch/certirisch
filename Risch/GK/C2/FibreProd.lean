import Risch.GC.C2.FibreProd
import Risch.Algebraic.Generic.GC.C2.Bound

/-!
# ADR 0065 GK group 2 (over a field `K`): the fibre producer's precision (`precK`)

Ported from `Risch/GC/C2/FibreProd.lean` (ADR 0065 §28.49, route R), with a constant field `K` for `ℚ`: `precK` (the
precision's `k`, ADR 0065 amendment F) and `vpi_le_precK_N`, same body and proof. The ℚ file is unchanged; the generic
lemmas it uses (`normFyE`, `vpi`, `vpi_le_natDegree`) are already over any field.

Not ported here: `emaxOf`, `fibreC2`, `fibreC2F` (with its `@[csimp]`), `checkFibre_fibreC2` and their helpers. Their
bodies call M4's fibre producer `fibreP` (`Risch/AlgC/M4/P6/SupportP.lean`: `factorQ` over `ℚ` and the number field
`NF (nfParams π)` for a nonlinear `π`), which has no generic twin yet and belongs to stage 1's group 4.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C2

open Risch.GC Risch.GC.K Risch.GC.C2 CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The precision's `k` (`NC = e_max·k + 3`; ADR 0065 amendment F): `v_π(N(F_y)) + v_π(D)`, except over `π = x`,
where it stays `deg N(F_y) + deg D` (decision (α′)). -/
def precK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (π : Poly K) : ℕ :=
  if π = CPolynomial.X then (normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree
  else vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n)

lemma vpi_le_precK_N (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (π : Poly K) :
    vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n) ≤ precK C B mc π := by
  unfold precK
  split_ifs with h
  · have hX : 0 < (tp π).natDegree := by rw [h, CPolynomial.X_toPoly, Polynomial.natDegree_X]; exact one_pos
    have h1 := vpi_le_natDegree (π := π) (P := normFyE C B mc) hX
    have h2 := vpi_le_natDegree (π := π) (P := denExcept B C.n C.n) hX
    simp only [CPolynomial.natDegree_toPoly] at h1 h2 ⊢
    omega
  · exact le_rfl

end Risch.GK.C2
