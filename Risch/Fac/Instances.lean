import Risch.Fac.FactorQ

/-!
# ADR 0052 F-D8, B-S1, B-S2: F1 as the first instances of the service interfaces

Verbatim from ADR 0052 Appendix A (draft v3; signed off 2026-11-21). Decision 5 (the interface
principle): code depending on irreducibility or factorization over ℚ takes these through
`IrrCertSystem ℚ ZCert` and `FactorSystem ℚ`.
-/

namespace Risch.AlgC

open CompPoly Risch.GC Risch.NumField

/-! ### F1 as the first instances of B's interfaces (the interface principle, decision 5) -/

/-- **F-D8. ℚ's irreducibility certificate system** (the first `IrrCertSystem` instance):
`checkIrrZ` (ADR 0033), sound by `irreducible_of_checkIrrZ`, with the producer `zcertOf`, complete
by F-S4 (review M-4). Code depending on irreducibility over ℚ takes it through this interface. -/
def irrCertSystemQ : IrrCertSystem ℚ ZCert where
  check := checkIrrZ
  produce := zcertOf
  sound := irreducible_of_checkIrrZ
  complete := zcertOf_complete

/-- **F-D8. ℚ's factorization system** (the first `FactorSystem` instance): `factorQ`, by F-S5
(`expandF c l` is `C c * Π qᵉ` by definition). -/
def factorSystemQ : FactorSystem ℚ where
  factor := factorQ
  spec := factorQ_spec

/-- **B-S1. ℚ's certificate system** is `checkIrrZ` with the producer `zcertOf`. -/
theorem irrCertSystem_rat :
    ∃ S : IrrCertSystem ℚ ZCert, S.check = checkIrrZ ∧ S.produce = zcertOf :=
  ⟨irrCertSystemQ, rfl, rfl⟩

/-- **B-S2. ℚ's factorization system** is `factorQ`. -/
theorem factorSystem_rat : ∃ F : FactorSystem ℚ, F.factor = factorQ := ⟨factorSystemQ, rfl⟩

end Risch.AlgC
