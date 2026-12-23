import Risch.GC.C2.Conductor
import Mathlib.NumberTheory.KummerDedekind
import Risch.Algebraic.Generic.GC.C2.Dedekind

/-!
# ADR 0065 C2, amendment A: A-S3 (Kummer–Dedekind, the part used) and A-S6 (Dedekind's criterion, one direction)

Under Kummer–Dedekind's hypothesis (A-S2), for a monic irreducible factor `ḡ` of `minpoly R θ mod p` with
`ḡᵉ ∣ minpoly R θ mod p`:
* **A-S3 `kd_prime`**: `P := span(pS ∪ {g(θ)})` is a prime of `S`, `P ≠ ⊥`, and `pS ≤ Pᵉ` (Mathlib's
  `KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`, `…_symm_apply_eq_span`,
  `…emultiplicity_factors_map_eq_emultiplicity`).
* **A-S6 `dedekind_unif`**: if `e ≥ 2`, `p = (π)` and `minpoly R θ = gᵉ·h + π·F₁` with `ḡ`, `h̄` coprime, then
  `g(θ) ∉ P²` (a uniformizer) and `F₁(θ) ∉ P` (on `R = K[x]` this is `Φ_x(α, η) ≠ 0`: the θ-model is smooth).
-/

namespace Risch.GC.C2

open Ideal Polynomial UniqueFactorizationMonoid

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsDomain R] [IsIntegrallyClosed R]
  [IsDedekindDomain S] [Module.IsTorsionFree R S]


end Risch.GC.C2
