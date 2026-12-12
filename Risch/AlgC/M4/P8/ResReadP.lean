import Risch.AlgC.M4.P8.ResDivPK
import Risch.AlgC.M4.P7.ResDivFinThm
import Risch.AlgC.M4.P7.ResDivInfThm
import Risch.AlgC.M4.P4.S23

/-!
# ADR 0062 P8: reduction mod `μ` at a root

`eval_modByMonic_root`: reducing mod a monic `μ` keeps the value at a root of `μ`. (P8-S1 reads residues at the
`Kᵢ` level, `res_at_bc` and `res_resDivPK_inf`; the ℚ-level readings first drafted here were not needed.)
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {W : Type} [Inhabited W]
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- Reduction mod a monic `μ` keeps the value at a root of `μ`. -/
lemma eval_modByMonic_root (q μ : PQ) (hμ : (tp μ).Monic) (θ : Ck) (hθ : (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    (tp (q.modByMonic μ)).eval₂ (algebraMap ℚ Ck) θ = (tp q).eval₂ (algebraMap ℚ Ck) θ := by
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ ((CPolynomial.monic_toPoly_iff μ).2 hμ)]
  conv_rhs => rw [← Polynomial.modByMonic_add_div (tp q) (tp μ)]
  rw [eval₂_add, eval₂_mul, hθ, zero_mul, add_zero]

end Risch.AlgC.M4.P8
