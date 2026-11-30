import Risch.GC.Defs

/-!
# General curves: `numPolyL` (moved, debt 21 S1)

Moved verbatim from `Risch/GC/Places/Elem.lean` (known debt 21, stage S1, 2026-11-26): the
field-generic numerator of an element's coordinates, used by the generic chain, so that it no longer
imports the ℚ place proofs. `Risch/GC/Places/Elem.lean` imports this file.
-/

namespace Risch.GC

open CompPoly Polynomial

/-- The numerator polynomial (in `y`, coefficients in `ℚ[x]`) of the element with coordinates `u`. -/
def numPolyL {K : Type} [Field K] [DecidableEq K] (B : OrderBasis K) (n : ℕ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).foldl (fun acc j => ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []

end Risch.GC
