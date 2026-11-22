import Risch.AlgC.F2.Factor

/-!
# ADR 0056 stage F2e: F2's deliverable (F2-D7, F2-S5, F2-D8)

`factorSystemNF : FactorDeliverable` (ADR 0052 B-D3) is `factorNF` with its specification F2-S4, a
computable family over every number field `NF P` it is handed; `irrCertNF` its irreducibility half
by B-S3. Verbatim from ADR 0056 Appendix A.
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

/-- **F2-D7. F2's deliverable** (ADR 0052 B-D3): a factorization system over every number field
it is handed, computable. -/
def factorSystemNF : FactorDeliverable := fun _ _ => ⟨factorNF, factorNF_spec⟩

/-- **F2-S5 (the deliverable is `factorNF`).** -/
theorem factorSystemNF_factor (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] :
    (factorSystemNF P).factor = factorNF := rfl

/-- **F2-D8. The irreducibility half** (ADR 0052 B-S3: `FactorSystem.toIrrCert`). -/
def irrCertNF : IrrCertDeliverable (fun _ => Unit) := fun P _ => (factorSystemNF P).toIrrCert

end Risch.AlgC.F2
