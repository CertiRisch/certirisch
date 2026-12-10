import Risch.TB.Point
import Risch.FF.Canon

/-!
# ADR 0055 amendment S′: the point layer's stop condition, checked directly

`searchPt`'s second stage is `Nat.find` over `decEntry` (C-S9c). A mutated `decEntry` that never
decides a dependent entry makes that search diverge, and a file whose builder call diverges reports
nothing. So these guards sit in their own file, which imports only the point layer
(`Risch/TB/Point.lean`) and calls no builder (ADR 0051 v3.4, the library mutant M42L).
-/

namespace Risch.TB.PointTests

open Risch Risch.TB Risch.FF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

-- the second stage's stop condition is per entry: after the dependent prefix `[2, 4]`, `3` is
-- decided at `ptEnum 0` (outside the span), though the whole-list `indepAt` fails there
#guard FQOps.decEntry repT (FQOps.ptEnum 0) [(2 : FQ 0), 4] 3 &&
  !FQOps.indepAt repT (FQOps.ptEnum 0) [(2 : FQ 0), 4] 3
-- a dependent entry is never `outSpanAt` (`4` against `[2]`, 200 points); `relAt` decides it
#guard ((List.range 200).all fun n => !FQOps.outSpanAt repT (FQOps.ptEnum n) [(2 : FQ 0)] 4) &&
  FQOps.decEntry repT (FQOps.ptEnum 0) [(2 : FQ 0)] 4
-- `outSpanAt` holds for an independent entry (`3` against `[2]`, at the first point)
#guard FQOps.outSpanAt repT (FQOps.ptEnum 0) [(2 : FQ 0)] 3

end Risch.TB.PointTests
