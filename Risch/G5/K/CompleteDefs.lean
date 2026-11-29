import Risch.G5.K.Defs
import Risch.G5.K.RedDefs

/-!
# ADR 0058 part A S2: amendment F's definitions over `K`

* **F-D2 `degWK`**: ADR 0057 Appendix D's signed-off text (section "Completeness"), verbatim, in the
  namespace the appendix names.
* `ptBarσ`: `main`'s F-D3 `ptBar` (`Ā`, the reduction of the point `(x_A, y_A)`) read through
  `σ₀ : K →+* ℚ_[p]`. **An untrusted helper**: no signed statement uses it (the signed texts K0-H9′,
  K0-H15 write the reading out); it serves route (a)'s `K`-side closure (ADR 0058 §4, D6).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.K

open Risch.AlgC (IrrCertSystem)

section Completeness

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **F-D2 (generic).** -/
def degWK (s : WSuppK K W) (Dm : Mults) : ℤ :=
  degEK s Dm + ((s.inf.places.zip Dm.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

end Completeness

end Risch.GC.K

namespace Risch.G5.K

open Valued

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `main`'s `ptBar` through `σ₀`: `Ā`, the reduction of `(σ₀ x_A, σ₀ y_A)`. -/
noncomputable def ptBarσ (σ₀ : K →+* ℚ_[p]) (xA yA : K) : PtK 𝓀[𝕂] :=
  some (Risch.JacK.rd (algebraMap ℚ_[p] 𝕂 (σ₀ xA)), Risch.JacK.rd (algebraMap ℚ_[p] 𝕂 (σ₀ yA)))

end Risch.G5.K
