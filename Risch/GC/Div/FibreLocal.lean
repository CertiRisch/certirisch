import Risch.K0.DivToK
import Risch.GC.Div.Band
import Risch.GC.Div.Key
import Risch.GC.Div.G3a

/-!
# Divisors: the key lemma's hypotheses at a listed fibre (ADR 0029, stage G3b)

From `checkL`'s conjuncts at one fibre (K2: `memFin`; K5: `leftInv L Ψ_π`), the key lemma's
`LocalData` at the places over `π`, with S8's expansions (`localData_fin`).
-/

namespace Risch.GC

open Polynomial CompPoly

section Helpers

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- `aeval x` is the algebra map `ℚ[x] → FF C`. -/
lemma aeval_xF (q : ℚ[X]) : aeval (xF C) q = ιA q := by
  rw [← Risch.GC.K.aeval_xF (C := C) q, Polynomial.aeval_def]
  exact congrArg (fun f => eval₂ f (xF C) q) (RingHom.ext_rat _ _)

variable (B : OrderBasis)

/-- Coordinates multiplied by `xⁱ`. -/
lemma vecL_xpow (u : List PQ) (i : ℕ) :
    vecL B C (u.map (pX ^ i * ·)) = ιA (X ^ i) * vecL B C u := by
  k0wrap Risch.GC.K.vecL_xpow

end Helpers

section Bands

variable {C : Curve} (B : OrderBasis)

lemma length_resCoords (μ a : PQ) : (resCoords μ a).length = μ.natDegree := by
  k0wrap Risch.GC.K.length_resCoords

end Bands

section LocalFin

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

end LocalFin

end Risch.GC
