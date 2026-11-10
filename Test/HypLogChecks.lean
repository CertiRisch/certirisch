import Risch

/-! # ADR 0013 (signed off 2026-11-10): Appendix B, verbatim below (`Test/HypLogChecks.lean`)

The tests of ADR 0013's Appendix B, unchanged: every exit of `rischHypB`, the forgeries, the
degenerate rows, the path tests and the reviews' probes. Producer tests (the prototype's
`--selftest`) run by hand before front-end merges (the lead, 2026-11-10). -/

/-! # ADR 0013 draft v2 tests (Appendix B): compiled appended to `Draft.lean`

Every exit of `rischHypB` with an honest input, the forgeries (rule 9b), the degenerate rows, and
the path tests (`∫ dx/(x√(x³+1))` with a residue at `x = 0`: stage 2a refuses, the log
certificate answers; v2: `∫ x dx/((2 − x)√(x³+1))`, the log part and stage 2a's
inconsistency vector on the remainder answer `notElementaryLog`). The review's 17 probes follow
(`ProbeB`, verbatim). Stage-2b certificates come from the producer prototype
(`notes/research/adr13-producer-proto.py`); stage-2a certificates are written by hand as in
ADR 0011's Appendix B. -/

namespace Risch.Hyp.TestsB

open Risch Risch.G0 Risch.Hyp

local notation "X" => Lvl.x 0

def kind {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def kindB {inp : HypInput} : HypBResult inp → String
  | .stage2a (.integral ..) => "integral"
  | .stage2a (.notElementary ..) => "notElementary"
  | .stage2a (.refused r) => s!"stage2a refused {repr r}"
  | .integralLog .. => "integralLog"
  | .notElementaryLog .. => "notElementaryLog"
  | .refused r rl => s!"refused {repr r}/{repr rl}"

def runB (inp : HypInput) (cA : Option HypCert) (cL : Option HypLogCert) : String :=
  kindB (rischHypB (fun _ => cA) (fun _ => cL) inp)

/-! ## Honest inputs: the log certificate answers (stage 2a refuses them) -/

-- ∫ 1/(x*sqrt(x**3+1)): honest (m=3)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ x/sqrt(x**4+1): honest (m=4)
#guard runB ⟨((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)), (.mul .x (.inv .y)), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/4 : ℚ), ((1 : Lvl 0) * X ^ 2), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ x*sqrt(x**4-2): honest (m=4)
#guard runB ⟨((1 : Lvl 0) * X ^ 4 + (-2 : Lvl 0)), (.mul .x .y), ((0 : Lvl 0)), ((1 : Lvl 0) * X ^ 1)⟩
    none (some ⟨(((-1 : Lvl 0)) / ((2 : Lvl 0))), (((1 : Lvl 0) * X ^ 1) / ((8 : Lvl 0))), (((1 : Lvl 0) * X ^ 2) / ((4 : Lvl 0))), [⟨(-1/4 : ℚ), ((1 : Lvl 0) * X ^ 2), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ 1/(x*sqrt(x**4+1)): honest (m=4)
#guard runB ⟨((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 5 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/4 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"
-- ∫ 1/(x*sqrt(x**6+1)): honest (m=6)
#guard runB ⟨((1 : Lvl 0) * X ^ 6 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((6 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/6 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"

/-! ## Forgeries (rule 9b) on `∫ dx/(x√(x³+1))` -/

-- wrong coefficient (1/2)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/2 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- the other branch (u = -1 - y)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((-1 : Lvl 0))⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- no log term
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), []⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- a wrong algebraic part (w = 1)
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((1 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
-- an extra zero term (a = b = 0): inert, still integral
#guard runB ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
    none (some ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((0 : Lvl 0)), ((0 : Lvl 0))⟩, ⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩) == "integralLog"

/-! ## Stage 2a unchanged (G4), and the other refusals -/

def P3 : Lvl 0 := X ^ 3 + 1
def bz3 : HypCert := ⟨1, -X / 3, 0, .sol 0⟩
-- 1/(x·y) on y² = x³ + 1: stored B = 1/(x·P)
def inpR : HypInput := ⟨P3, .inv (.mul .x .y), 0, 1 / (X * P3)⟩
def cR : HypLogCert := ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩]⟩
-- the path test: stage 2a refuses (a finite residue), the log certificate answers
#guard kind (rischHyp (fun _ => some bz3) inpR) == "refused Risch.Hyp.HypRefuse.hermiteRejected"
#guard runB inpR (some bz3) (some cR) == "integralLog"
-- stage 2a's answers are kept, whatever the log certificate (G4)
def inpE : HypInput := ⟨P3, .inv .y, 0, 1 / P3⟩
#guard runB inpE (some ⟨1, -X / 3, 0, .incons [1]⟩) (some cR) == "notElementary"
def inpI : HypInput := ⟨P3, .mul (.pow .x 2) (.inv .y), 0, X ^ 2 / P3⟩
#guard runB inpI (some ⟨1, -X / 3, 0, .sol (2/3)⟩) (some cR) == "integral"
-- KEEP (kills M9): a valid log certificate exists too (w = 2/3, no log terms); stage 2a's answer
-- comes first
#guard runB inpI (some ⟨1, -X / 3, 0, .sol (2/3)⟩) (some ⟨1, -X / 3, 2/3, []⟩) == "integral"
#guard runB inpI none (some ⟨1, -X / 3, 2/3, []⟩) == "integralLog"
-- no log certificate
#guard runB inpR (some bz3) none == "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.noCertificate"
-- a wrong Bézout pair in the log certificate: notCurve
#guard runB inpR none (some ⟨1, 0, 0, [⟨1/3, -1, 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.notCurve"
-- a non-polynomial P with a polynomial Bézout pair (ADR 0011 review probe p1): notCurve
def Pq : Lvl 0 := (X ^ 3 + 1) / X ^ 2
#guard runB ⟨Pq, .inv (.mul .x .y), 0, 1 / (X * Pq)⟩ none
  (some ⟨X ^ 2 / 3, -X ^ 3 / 3, 0, [⟨1/3, -1, 1⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.notCurve"
-- the stored integrand is not the source (2/(xy) stored for 1/(xy)): sourceMismatch
#guard runB ⟨P3, .inv (.mul .x .y), 0, 2 / (X * P3)⟩ none (some ⟨1, -X / 3, 0, [⟨2/3, -1, 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.sourceMismatch"
-- genus 0 (deg P = 2): notCurve (ADRs 0009/0010)
#guard runB ⟨X ^ 2 + 1, .inv (.mul .x .y), 0, 1 / (X * (X ^ 2 + 1))⟩ none
  (some ⟨1, -X / 2, 0, [⟨1, -1, 1⟩]⟩) == "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.notCurve"
-- an even part is allowed: x + 1/(xy) (A = x), the same log certificate (H4)
#guard runB ⟨P3, .add .x (.inv (.mul .x .y)), X, 1 / (X * P3)⟩ none (some cR) == "integralLog"
-- the zero integrand with an empty log certificate: stage 2a has no certificate, the log one answers
#guard runB ⟨P3, .rat 0, 0, 0⟩ none (some ⟨1, -X / 3, 0, []⟩) == "integralLog"

/-! ## `logOdd` directly -/

-- (log(y − 1) − log(−y − 1))′ = 3/(x·P)·y on y² = x³ + 1
#guard logOdd P3 ⟨1, -1, 1⟩ == 3 / (X * P3)
-- the Pell unit x² + y on y² = x⁴ + 1: 4x/P·y
#guard logOdd (X ^ 4 + 1) ⟨1, X ^ 2, 1⟩ == 4 * X / (X ^ 4 + 1)
-- a = b = 0: 0 (division by zero)
#guard logOdd P3 ⟨1, 0, 0⟩ == 0

/-! ## `notElementaryLog` (v2, review R1): the two Rubi-special rational-residue entries

Certificates from the producer prototype (`--all`): `u = (x³/6 + 2x² − x + 5/3) + (x + 1)·y`,
`c = 1/9`; the remainder is `−1/(3y)`, stage 2a's certificate `⟨1, −x/3, 0, incons [1]⟩`. -/

def aS : Lvl 0 := X ^ 3 / 6 + 2 * X ^ 2 - X + 5 / 3
def inpS : HypInput := ⟨P3, .mul .x (.inv (.mul (.add (.rat 2) (.neg .x)) .y)), 0, X / ((2 - X) * P3)⟩
def cS : HypLogCert := ⟨1, -X / 3, 0, [⟨1/9, aS, X + 1⟩]⟩
def remS : HypCert := ⟨1, -X / 3, 0, .incons [1]⟩
-- the source check passes; stage 2a refuses (a finite residue at x = 2)
#guard checkSrcH inpS
#guard kind (rischHyp (fun _ => some remS) inpS) == "refused Risch.Hyp.HypRefuse.hermiteRejected"
-- the norm (x − 2)⁶/36: div u = 6·(2, 3) − 6·∞ (a torsion divisor)
#guard aS ^ 2 - (X + 1) ^ 2 * P3 == (X - 2) ^ 6 / 36
-- the remainder computed by the run is −1/(3P)
#guard (remInput inpS cS).B == -1 / (3 * P3)
-- the path test: notElementaryLog
#guard runB inpS (some remS) (some cS) == "notElementaryLog"
-- the mirror entry x/((x + 2)√(1 − x³))
def Pt : Lvl 0 := 1 - X ^ 3
def inpT : HypInput := ⟨Pt, .mul .x (.inv (.mul .y (.add .x (.rat 2)))), 0, X / ((X + 2) * Pt)⟩
def cT : HypLogCert := ⟨1, -X / 3, 0, [⟨1/9, X ^ 3 / 6 - 2 * X ^ 2 - X - 5 / 3, X - 1⟩]⟩
#guard checkSrcH inpT
#guard (remInput inpT cT).B == 1 / (3 * Pt)
#guard runB inpT (some remS) (some cT) == "notElementaryLog"
-- forgeries: a solution witness for the remainder (2P·b′ + P′·b = 2c_r fails)
#guard runB inpS (some ⟨1, -X / 3, 0, .sol 0⟩) (some cS) ==
  "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.identityFails"
-- ... a wrong inconsistency vector (λ = [0])
#guard runB inpS (some ⟨1, -X / 3, 0, .incons [0]⟩) (some cS) ==
  "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.identityFails"
-- ... no log term (the remainder keeps the residue at x = 2: not a polynomial c_r)
#guard runB inpS (some remS) (some ⟨1, -X / 3, 0, []⟩) ==
  "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.identityFails"
-- ... the wrong coefficient (2/9: a residue is left): KEEP (the only guard killing N2, `isPoly` skipped)
#guard runB inpS (some remS) (some ⟨1, -X / 3, 0, [⟨2/9, aS, X + 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.identityFails"
-- ... the stored integrand not the source (2x/((2 − x)P) stored): sourceMismatch, before the remainder
#guard runB ⟨P3, inpS.src, 0, 2 * X / ((2 - X) * P3)⟩ (some remS) (some cS) ==
  "refused Risch.Hyp.HypRefuse.sourceMismatch/Risch.Hyp.HypLogRefuse.sourceMismatch"
-- ... an inconsistency vector forged for an elementary remainder (x²/P, whose integral is (2/3)·y):
--     stage 2a and the remainder check both reject it (G8's setting)
#guard runB inpI (some remS) (some ⟨1, -X / 3, 0, []⟩) ==
  "refused Risch.Hyp.HypRefuse.linRejected/Risch.Hyp.HypLogRefuse.identityFails"
#guard runB inpI (some ⟨1, -X / 3, 0, .incons [0, 0, 1]⟩) (some ⟨1, -X / 3, 0, []⟩) ==
  "refused Risch.Hyp.HypRefuse.linRejected/Risch.Hyp.HypLogRefuse.identityFails"
-- ... a forged inconsistency vector on a remainder with a residue at infinity: x/√(x⁴ + 1) is
--     elementary, and λ = [0, 1] passes `checkLin` (no columns: N < 0); `checkInf` rejects it
--     (KEEP: kills N3)
#guard runB ⟨X ^ 4 + 1, .mul .x (.inv .y), 0, X / (X ^ 4 + 1)⟩ (some ⟨1, -X / 4, 0, .incons [0, 1]⟩)
    (some ⟨1, -X / 4, 0, []⟩) ==
  "refused Risch.Hyp.HypRefuse.residueAtInfinity/Risch.Hyp.HypLogRefuse.identityFails"
-- ... an inconsistency vector on an elementary source's remainder that still has a finite residue
--     (1/(x√(x³+1)), no log terms, λ = [1]): KEEP (re-review V2: N2, `isPoly` skipped, answers a
--     false notElementaryLog here)
#guard runB inpR (some ⟨1, -X / 3, 0, .incons [1]⟩) (some ⟨1, -X / 3, 0, []⟩) ==
  "refused Risch.Hyp.HypRefuse.hermiteRejected/Risch.Hyp.HypLogRefuse.identityFails"
-- a producer that answers only the remainder (not the source): KEEP (re-review V3: kills K3, the
--     run asking the producer about the source instead of the remainder)
#guard kindB (rischHypB (fun i => if i.B = -1 / (3 * P3) then some remS else none) (fun _ => some cS) inpS)
  == "notElementaryLog"
-- a checked identity comes first: integralLog, whatever stage 2a's producer says on the remainder
#guard runB inpR (some remS) (some cR) == "integralLog"
-- a zero log term next to the honest one: inert, still notElementaryLog
#guard runB inpS (some remS) (some ⟨1, -X / 3, 0, [⟨5, 0, 0⟩, ⟨1/9, aS, X + 1⟩]⟩) == "notElementaryLog"
-- a non-zero algebraic part w moves into the remainder: stage 2a's Hermite part h = w absorbs it
#guard runB inpS (some ⟨1, -X / 3, -1, .incons [1]⟩) (some ⟨1, -X / 3, 1, [⟨1/9, aS, X + 1⟩]⟩) ==
  "notElementaryLog"
-- ... and with a pole (w = 1/(x − 2), h = −w): KEEP (kills N5, the remainder without w's part)
#guard runB inpS (some ⟨1, -X / 3, -1 / (X - 2), .incons [1]⟩)
    (some ⟨1, -X / 3, 1 / (X - 2), [⟨1/9, aS, X + 1⟩]⟩) == "notElementaryLog"

end Risch.Hyp.TestsB

/-! ## The review's probes (ADR 0013 review R3, `~/scratch/review-adr13/Probe.lean`, verbatim) -/
namespace Risch.Hyp.ProbeB
open Risch Risch.G0 Risch.Hyp Risch.Hyp.TestsB
local notation "X" => Lvl.x 0

def P4 : Lvl 0 := X ^ 4 + 1
def bz4 : Lvl 0 × Lvl 0 := (1, -X / 4)

-- (q1) a non-constant b: u = 1 + x·y on y² = x³ + 1 (not a unit: N = 1 − x² − x⁵).
--      logOdd = (5x³ + 2)/(P·(1 − x² − x⁵)); the integrand B·y with that B is integralLog.
def N1 : Lvl 0 := 1 - X ^ 2 - X ^ 5
#guard logOdd P3 ⟨1, 1, X⟩ == (5 * X ^ 3 + 2) / (P3 * N1)
def src1 : XYExpr := .mul (.add (.mul (.rat 5) (.pow .x 3)) (.rat 2))
  (.mul .y (.inv (.mul (.add (.pow .x 3) (.rat 1))
    (.add (.add (.rat 1) (.neg (.pow .x 2))) (.neg (.pow .x 5))))))
def inp1 : HypInput := ⟨P3, src1, 0, (5 * X ^ 3 + 2) / (P3 * N1)⟩
#guard checkSrcH inp1
#guard runB inp1 none (some ⟨1, -X / 3, 0, [⟨1, 1, X⟩]⟩) == "integralLog"
-- ... and with the wrong coefficient it is refused
#guard runB inp1 none (some ⟨1, -X / 3, 0, [⟨2, 1, X⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"

-- (q2) b = −1 (the same log written from the other side): ⟨−1/4, x², −1⟩ for x/√(x⁴+1)
def inpX : HypInput := ⟨P4, .mul .x (.inv .y), 0, X / P4⟩
#guard runB inpX none (some ⟨1, -X / 4, 0, [⟨-1/4, X ^ 2, -1⟩]⟩) == "integralLog"

-- (q3) two non-trivial log terms: (x² + 1)/(x·√(x⁴+1)), the finite and the Pell unit together
def inp3 : HypInput := ⟨P4, .add (.mul .x (.inv .y)) (.inv (.mul .x .y)), 0, (X ^ 2 + 1) / (X * P4)⟩
#guard checkSrcH inp3
#guard runB inp3 none (some ⟨1, -X / 4, 0, [⟨1/4, X ^ 2, 1⟩, ⟨1/4, -1, 1⟩]⟩) == "integralLog"
#guard runB inp3 none (some ⟨1, -X / 4, 0, [⟨1/4, -1, 1⟩, ⟨1/4, X ^ 2, 1⟩]⟩) == "integralLog"
-- one of the two missing: refused
#guard runB inp3 none (some ⟨1, -X / 4, 0, [⟨1/4, X ^ 2, 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"

-- (q4) terms that cancel: ⟨5, x, 1⟩ and ⟨5, x, −1⟩ (log(x+y) − log(x−y) and its negative)
#guard runB inpR none (some ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩, ⟨5, X, 1⟩, ⟨5, X, -1⟩]⟩) == "integralLog"
-- ... but ⟨5, x, 1⟩ and ⟨5, −x, −1⟩ do not cancel (u ↦ −u leaves logOdd unchanged)
#guard runB inpR none (some ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩, ⟨5, X, 1⟩, ⟨5, -X, -1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"
#guard logOdd P3 ⟨1, -X, -1⟩ == logOdd P3 ⟨1, X, 1⟩
#guard logOdd P3 ⟨1, X, -1⟩ == -logOdd P3 ⟨1, X, 1⟩

-- (q5) the Pell forgery: the wrong sign of c on x·√(x⁴ − 2)
#guard runB ⟨X ^ 4 - 2, .mul .x .y, 0, X⟩ none
    (some ⟨-1/2, X / 8, X ^ 2 / 4, [⟨1/4, X ^ 2, 1⟩]⟩) ==
  "refused Risch.Hyp.HypRefuse.noCertificate/Risch.Hyp.HypLogRefuse.identityFails"

-- (q6) a multi-step Pell unit (not in the corpus): u = 2x³ + 1 + 2x·y on y² = x⁴ + x, N(u) = 1;
--      ∫ 2y/(x³ + 1) dx = (1/3)·log(u/σu)
def P6 : Lvl 0 := X ^ 4 + X
#guard (2 * X ^ 3 + 1) ^ 2 - (2 * X) ^ 2 * P6 == 1
def inp6 : HypInput := ⟨P6, .mul (.rat 2) (.mul .y (.inv (.add (.pow .x 3) (.rat 1)))), 0, 2 / (X ^ 3 + 1)⟩
#guard checkSrcH inp6
#guard runB inp6 none (some ⟨-16 * X ^ 2 / 3, 4 * X ^ 3 / 3 + 1, 0, [⟨1/3, 2 * X ^ 3 + 1, 2 * X⟩]⟩) == "integralLog"

end Risch.Hyp.ProbeB
