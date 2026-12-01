
/-! Negative control (L-1; v3 extended): false guards for TestsC and TestsD must fail. -/
namespace Risch.S2b.TestsC
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF
#guard kd (rischK₀E PEm checkTowerS TX2 lg) == "unknown"
#guard kd (rischK₀E PEs checkTowerS TX2 lg) == "integral"
#guard same QX (1 / LvlK.t 1) && kq QX (1 / LvlK.t 1) == "integral"
end Risch.S2b.TestsC
namespace Risch.S2b.TestsD
#guard run eZ == "rel notElementary"
#guard run eS PSn == "rel integral"
#guard run (.log X) == "viaP notElementary"
#guard isPowQ 2 2 == true
-- v3: v2's answers on the re-review's inputs, and the forgeries accepted
#guard run eC PSn == "rel notElementary"
#guard run e6 PSn == "rel notElementary"
#guard runF forgeP4 e14 != "refused notFree"
#guard (RelCert.mk 1 2 [1, 0]).check repT (symVar 0 1) σ2 (LgAbs true) == true
#guard runZ zrForge ce2 != "refused notFree"
#guard bc.map runC == ["gen integral", "gen integral", "gen integral", "gen integral"]
-- v3.1: v3's false "not free", a forged free certificate, a bad point accepted
#guard runP (ptFuel 64) gA == "refused notFree"
#guard runP ptMany eD != "refused notFree"
open Risch.FF Risch.TB in
#guard FQOps.indepAt repT (ptC 3) [(2 : FQ 0)] (FQ.fvar 0 0 + 1)
#guard runP ptNone gD == "refused notFree"
#guard runP (ptAt [ptC 5]) gE == "refused notFree"
-- v3.3: v3.2's answers on R-1's inputs, v3.1's whole-prefix stop condition, M40's false answer
#guard runP ptNone f140 == "refused notFree"
#guard !freeE repT ptMany 0 2 lgF
open Risch.FF Risch.TB in
#guard !decEntry repT (ptEnum 0) [(2 : FQ 0), 4] 3
-- v3.4 (amendment S′): v3.3's refusals of gE and gF (V-2), S′ alone (V-1), V-3 answered by the builder
#guard runP ptNone gE == "refused notFree"
#guard ledLogsFree gF == some (3, false)
#guard runP ptMany gF == "refused notFree"
#guard runC v1a == "notFree"
#guard runP ptNone v3i == "gen notElementary"
end Risch.S2b.TestsD
