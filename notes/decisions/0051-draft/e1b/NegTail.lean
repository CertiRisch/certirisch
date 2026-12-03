-- Negative controls (review L-4): appended to All.lean by `assemble.sh neg`; each must fail
namespace Risch.S2b.E1b.T
open CompPoly Risch Risch.Exp Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.FF
#guard BF 1 (cF c0 / xF) == "yes 0"
#guard BQ 1 (1 / (2 * xQ)) == "yes 0"
#guard BQ 1 (1 / (xQ ^ 2 - 2)) == "no"
#guard BQe 1 (1 / xQ) == "yes 0"
-- E1b-K rows: hF's control, a zero multiplier that does ask, `qOK` under the empty finder
#guard BQe 1 (1 / xQ + 2 / (xQ - 1)) == "yes 0"
#guard (rowQ rootFinderQ TE 0 (t1 / (t1 + x1) ^ 2)).1 == 0
#guard rowQ (RootFinder.empty ℚ) TE 0 (t1 / (t1 + x1) ^ 2) == (2, true)
-- E1b-T2 rows: an undecided oracle cites nothing; an incorrect oracle's drivers answer
#guard parS orcU TE (TE.D x1) (1 / (t1 - 2)) == "some qs=0"
#guard parS orcBad TE (TE.D x1) (1 / (t1 - 2)) == "some qs=0"
-- E2 rows: the run with the correct `undecided` oracle answers `no` on an integrable input
#guard runS rootFinderQ orcU TE t1 == "no"
end Risch.S2b.E1b.T
