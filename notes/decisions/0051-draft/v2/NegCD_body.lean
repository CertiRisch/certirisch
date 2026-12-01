
/-! Negative control (L-1): false guards for TestsC and TestsD must fail. -/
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
end Risch.S2b.TestsD
