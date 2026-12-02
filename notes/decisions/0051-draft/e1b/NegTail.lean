-- Negative controls (review L-4): appended to All.lean by `assemble.sh neg`; each must fail
namespace Risch.S2b.E1b.T
open CompPoly Risch Risch.Exp Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.FF
#guard BF 1 (cF c0 / xF) == "yes 0"
#guard BQ 1 (1 / (2 * xQ)) == "yes 0"
#guard BQ 1 (1 / (xQ ^ 2 - 2)) == "no"
#guard BQe 1 (1 / xQ) == "yes 0"
end Risch.S2b.E1b.T
