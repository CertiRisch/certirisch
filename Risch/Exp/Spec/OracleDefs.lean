import Risch.Exp.Driver
import Risch.Run.ToRatSpec
import Risch.Monomial.ResidueCriterion
import Risch.Rde.NormalDenom
import Risch.Rde.NoCancel
import Risch.Run.SplitWitSpec
import Risch.Tower.Regular
import Risch.Exp.Spec.SpecialDenomSpec
import Risch.Monomial.Constants
import Risch.Run.NdWitSpec
import Risch.Rational.RationalRoots
import Risch.Run.SqfreeSpec
import Risch.Run.SideSpec
import Risch.Rational.FastRoots
import Risch.Run.ResultantSide
import Risch.Rational.LogResultant
import Risch.Monomial.HermiteReduce
import Risch.Rational.FastDiv

/-!
# P11a item (3): the oracles' "no" answers — shared definitions (ADR 0005 "P11a status 4")

The oracles' generic core (`stripG`, `candG`, `intOfG`; `Risch/Exp/OracleCore.lean`) is proved
correct at one monomial level `K(t)`, `Dt = tp`:
* `OracleAB.lean`: the rational reader (`lvlToRat_lawful`, `intOfG_sound`, `intOfG_int`) and the
  polynomial parts of logarithmic derivatives (`polyLogDeriv_prim`, `polyLogDeriv_exp`,
  `polyPart_add`, `polyPart_intMul`, `polyPart_logDeriv_natDegree`);
* `OracleC.lean`: `stripG_not`, `stripG_some`, `stripG_add_C`;
* `OracleD.lean`: `candG_correct` (Lemma 7.3.1, p.251);
* `OracleNo.lean`: the assembly by induction on the tower: `logDerivX_correct`,
  `expLogDerivX_correct`, `expLogDerivX_zero`.
-/

open Risch Risch.Exp Risch.Run Polynomial
open scoped Differential

namespace Risch.Exp.OracleSpec

/-- The rational reader is sound and complete on rationals. -/
def ToRatLawful (K : Type) [Field K] [CharZero K] [ToRat K] : Prop :=
  (∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K)) ∧
    ∀ q : ℚ, ToRat.toRat? (q : K) = some q

section Generic

variable {K : Type} [Field K] [DecidableEq K] [Differential K]

/-- `α` is a logarithmic derivative in `K(t)`, `Dt = tp`. -/
def IsLogDerivF (tp : Poly K) (α : Frac K) : Prop :=
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  ∃ z : Frac K, z ≠ 0 ∧ α = z′ / z

/-- The polynomial part `num div den`. -/
def polyPart (f : Frac K) : Poly K := CompPoly.CPolynomial.divR f.1.num f.1.den

end Generic

end Risch.Exp.OracleSpec
