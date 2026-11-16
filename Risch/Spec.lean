import Risch.Spec.Prog
import Risch.Spec.Oracle
import Risch.Spec.Compose
import Risch.Spec.Answer
import Risch.Spec.Complete
import Risch.Spec.Leaf

/-!
# The integrator's specification layer (ADR 0034, S0)

Decision trees over question classes with checked answers, their composition with pass-through
citation, reports and their meaning, completeness and the `unknown`-iff. Moved into the library
at ADR 0036's M0.
-/
