import Risch.Rational.NoInternalError

/-!
# Tests for task 4b (`integrateRational` never returns `internalError`)

The theorem is about the producer, so the negative controls are about the
check it relies on: `certify` does return `internalError` on a wrong
certificate (the theorem is not vacuous), and the rational-residue certificate
built from an incomplete root list is rejected.
-/

namespace Risch.NoInternalErrorTest

open CompPoly CPolynomial Risch

def isInternalError : RationalIntegral → Bool
  | .internalError => true
  | _ => false

/-- `1/(x² − 1)`: residues `±1/2`. -/
def f : RatFn ℚ := ⟨1, X ^ 2 - 1, by decide +kernel⟩

-- the theorem, instantiated
example : integrateRational f ≠ .internalError := integrateRational_ne_internalError f

-- positive control: the producer's answer
#guard !isInternalError (integrateRational f)

-- negative controls: `certify` rejects a wrong certificate, so `internalError`
-- is reachable through `certify`; and the Rothstein–Trager certificate built
-- from an incomplete root list (`[1/2]` instead of `[1/2, -1/2]`) fails
#guard isInternalError (certify f ⟨RatFn.ofPoly X, []⟩)
#guard isInternalError (certify f (rationalCert f [1 / 2]))
#guard !isInternalError (certify f (rationalCert f [1 / 2, -1 / 2]))

end Risch.NoInternalErrorTest
