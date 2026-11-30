import Risch.G5.DistCombine

/-!
# ADR 0038 P4, part 10: `ord_v ψ ≥ N·E(v)`

The sharpening of `psi_regular` (deleted in debt 21 S7) that sheet 0 needs: at every finite place,
`ord_v ψ ≥ N·E(v)` (`psi_val_le` (deleted in debt 21 S7)).
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

end Risch.G5
