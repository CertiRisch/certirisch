import Risch.TB.Interface
import Risch.FF.Canon

/-!
# ADR 0055 amendment S″: the nonzero-coordinate stage of the point search

Signed off by the lead, 2026-12-08: ADR 0051, known debt 27 step 0, option (b).
`ptEnum`'s iterated `Nat.unpair` reaches a point with six nonzero coordinates only past index
`Nat.pair 1 (Nat.pair 1 …) = 210,066,388,901`. So S′'s `Nat.find` stage does not finish in practice
on inputs whose values vanish when a parameter is `0`. `decPt` first tries `nzFuel` points with
every coordinate nonzero (`nzPt`).

**The guard input.** `κ = Π_{i ≤ 5} cᵢ·(cᵢ − (3 + 2i))·(cᵢ − (7 + 5i))` over `FQ 5`, with `bs = []`.
It vanishes:
- at both fixed points;
- at every point with a zero coordinate among `0..5`: every `ptEnum n` with `n < searchFuel`
  (checked below); `n6`, the index with all six coordinates `1`, is `2.1·10¹¹`;
- at `nzPt 5 0`, whose coordinate 4 is `11 = 3 + 2·4`.

`decPt` therefore takes `nzPt 5 1`, and `searchPt` returns it.
-/

namespace Risch.TB.TestNzPt

open Risch Risch.FF Risch.TB.FQOps

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

/-- `cᵢ` in `FQ 5`. -/
def c (i : Fin 6) : FQ 5 := FQ.fvar 5 i
/-- The guard input. -/
def κ : FQ 5 := ∏ i : Fin 6, c i * (c i - (3 + 2 * (i : ℕ) : ℕ)) * (c i - (7 + 5 * (i : ℕ) : ℕ))

/-! ## `nzPt`: every coordinate `0..k` nonzero, the rest `0` -/

#guard (List.range 16).all fun j => (List.range 6).all fun i => nzPt 5 j i ≠ 0
#guard (List.range 16).all fun j => nzPt 5 j 6 = 0
#guard (List.range 6).map (nzPt 5 0) = [2, 3, 5, 7, 11, 13]
#guard (List.range 6).map (nzPt 5 1) = [-17, -19, -23, -29, -31, -37]
-- `nzPrimes` gives the first primes, enough of them for every `j < nzFuel` at `k = 15`
#guard (nzPrimes (16 * 16)).length = 16 * 16 && (nzPrimes 10) = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

/-! ## The control: `ptEnum` needs index `> 2·10¹¹` for six nonzero coordinates -/

/-- The least index whose first six `ptComp` coordinates are all `1`. -/
def n6 : ℕ := Nat.pair 1 (Nat.pair 1 (Nat.pair 1 (Nat.pair 1 (Nat.pair 1 (Nat.pair 1 0)))))
#guard n6 = 210066388901
#guard (List.range 6).all fun i => ptComp n6 i = 1
-- the first `searchFuel` enumerated points all have a zero among coordinates `0..5`
#guard (List.range searchFuel).all fun n => (List.range 6).any fun i => ptEnum n i = 0

/-! ## The stage at work -/

-- `κ` vanishes at both fixed points and at `nzPt 5 0`; not at `nzPt 5 1`
#guard points.all fun pt => evalAt repT pt κ = some 0
#guard evalAt repT (nzPt 5 0) κ = some 0
#guard (evalAt repT (nzPt 5 1) κ).any (· ≠ 0)
-- so `decPt` (through `searchPt`) chooses `nzPt 5 1`
#guard ((searchPt repT ([] : List (FQ 5)) κ).map fun pt => (List.range 7).map pt) =
  some ((List.range 7).map (nzPt 5 1))
-- and the point decides the entry (`decPt_spec`'s condition, evaluated)
#guard decEntry repT (nzPt 5 1) [] κ
-- degenerate: a zero entry has no point (C-S9c's hypothesis fails)
#guard (searchPt repT ([] : List (FQ 5)) 0).isNone

end Risch.TB.TestNzPt
