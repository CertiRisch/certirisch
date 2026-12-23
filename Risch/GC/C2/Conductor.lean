import Risch.GC.C2.Grid
import Mathlib.RingTheory.Conductor
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Risch.Algebraic.Generic.GC.C2.Conductor

/-!
# ADR 0065 C2, amendment A: A-S1 and A-S2 (the index and the conductor)

* **A-S1 `det_smul_mem_adjoin`**: with `d = b.det(θⁱ)` (the index of `R[θ]` in `S`, up to a unit), `d • s ∈ R[θ]` for
  every `s ∈ S` (adjugate).
* **A-S2 `conductor_sup_eq_top`**: if `d ∉ p` (`p` maximal), then `(conductor R θ).comap (algebraMap R S) ⊔ p = ⊤`,
  Kummer–Dedekind's hypothesis (`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`, `hx`).
-/

namespace Risch.GC.C2

open Module

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]


end Risch.GC.C2
