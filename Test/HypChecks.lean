import Risch

/-! # ADR 0011 S1: Appendix B (signed off 2026-11-09), verbatim

Every exit of `rischHyp` with an honest input, the forgeries (rule 9b), the degenerate rows
(checklist item 2), and the path test (`∫ dx/√(x³+1)`, every check). Certificates are written by
hand here (stand-ins, checklist item 6); S3's producer computes them. -/

namespace Risch.Hyp.Tests

open Risch Risch.G0 Risch.Hyp

local notation "X" => Lvl.x 0

def kind {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def run (inp : HypInput) (c : HypCert) : String := kind (rischHyp (fun _ => some c) inp)

-- curves and Bézout pairs: s·P + t·P′ = 1
def P3 : Lvl 0 := X ^ 3 + 1          -- genus 1, deg odd
def P4 : Lvl 0 := X ^ 4 + 1          -- genus 1, deg even
def bz3 : Lvl 0 × Lvl 0 := (1, -X / 3)
def bz4 : Lvl 0 × Lvl 0 := (1, -X / 4)

def cert (bz : Lvl 0 × Lvl 0) (h : Lvl 0) (l : LinWit) : HypCert := ⟨bz.1, bz.2, h, l⟩

-- sources
def sInvY : XYExpr := .inv .y                                           -- 1/y
def sX2InvY : XYExpr := .mul (.pow .x 2) (.inv .y)                      -- x²/y
def sXInvY : XYExpr := .mul .x (.inv .y)                                -- x/y
def sInvX2Y : XYExpr := .inv (.mul (.pow .x 2) .y)                      -- 1/(x²y)
def sDyx : XYExpr := .add (.mul (.rat (3/2)) (.mul .x (.inv .y)))       -- (y/x)′
                          (.neg (.mul .y (.inv (.pow .x 2))))

def inp (P : Lvl 0) (s : XYExpr) (A B : Lvl 0) : HypInput := ⟨P, s, A, B⟩

def R (r : HypRefuse) : String := s!"refused {repr r}"

/-! ## Honest inputs: every answer -/

-- the path test: ∫ dx/√(x³+1), not elementary (every check runs; incons with degBound < 0)
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.incons [1])) == "notElementary"
-- ∫ x²/√(x³+1) = (2/3)√(x³+1): integral, b = 2/3
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.sol (2/3))) == "integral"
-- ∫ x²/√(x⁴+1): residue-free at infinity (deg even), no b: not elementary
#guard run (inp P4 sX2InvY 0 (X ^ 2 / P4)) (cert bz4 0 (.incons [0, 0, 1])) == "notElementary"
-- ∫ 1/(x²√(x³+1)): Hermite part h = −1/x, remainder x/(2y): not elementary
#guard run (inp P3 sInvX2Y 0 (1 / (X ^ 2 * P3))) (cert bz3 (-1 / X) (.incons [0, 1])) ==
  "notElementary"
-- ∫ (y/x)′ = y/x: Hermite part h = 1/x, remainder 0, b = 0: integral
#guard run (inp P3 sDyx 0 (3 / 2 * X / P3 - 1 / X ^ 2)) (cert bz3 (1 / X) (.sol 0)) == "integral"
-- the zero integrand: integral (b = 0)
#guard run (inp P3 (.rat 0) 0 0) (cert bz3 0 (.sol 0)) == "integral"
-- an even part is allowed: x + 1/y (A = x)
#guard run (inp P3 (.add .x sInvY) X (1 / P3)) (cert bz3 0 (.incons [1])) == "notElementary"

/-! ## Honest refusals -/

-- ∫ x/√(x⁴+1) = asinh(x²)/2: a nonzero residue at infinity (2b): refused, not answered
#guard run (inp P4 sXInvY 0 (X / P4)) (cert bz4 0 (.incons [1])) == R .residueAtInfinity
-- ∫ 1/(x²√(x³+1)) without its Hermite part: refused (the producer's job), not answered
#guard run (inp P3 sInvX2Y 0 (1 / (X ^ 2 * P3))) (cert bz3 0 (.incons [1])) == R .hermiteRejected
-- no certificate
#guard kind (rischHyp (fun _ => none) (inp P3 sInvY 0 (1 / P3))) == R .noCertificate

/-! ## Forgeries (rule 9b): each must be rejected -/

-- a wrong Bézout pair
#guard run (inp P3 sInvY 0 (1 / P3)) (cert (1, 0) 0 (.incons [1])) == R .notCurve
-- a square factor: P = x²(x+1); no Bézout pair exists, a forged one fails
#guard run (inp (X ^ 2 * (X + 1)) sInvY 0 (1 / (X ^ 2 * (X + 1)))) (cert (1, -X / 3) 0 (.incons [1]))
  == R .notCurve
-- a non-polynomial P (with a Bézout pair over ℚ(x))
#guard run (inp (1 / X ^ 3) sInvY 0 (X ^ 3)) (cert (X ^ 3, 0) 0 (.incons [1])) == R .notCurve
-- the stored integrand is not the source (2/y stored for 1/y)
#guard run (inp P3 sInvY 0 (2 / P3)) (cert bz3 0 (.incons [1])) == R .sourceMismatch
-- a source with a generator (not a curve integrand)
#guard run (inp P3 (.gen 0) 0 0) (cert bz3 0 (.sol 0)) == R .sourceMismatch
-- `sol` with a wrong b
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.sol 1)) == R .linRejected
-- `sol` with b = 0 when c_r ≠ 0
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.sol 0)) == R .linRejected
-- `incons` claimed for an integrable input: λ fails on a column
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.incons [0, 0, 1])) == R .linRejected
-- `incons` with λ annihilating the right side
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.incons [0])) == R .linRejected
-- `sol` with a non-polynomial b
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.sol (1 / X))) == R .linRejected
-- a Hermite part chosen to move the residue at infinity (H11): still refused
#guard run (inp P4 sXInvY 0 (X / P4)) (cert bz4 X (.incons [1])) == R .residueAtInfinity
-- another Hermite part for ∫ dx/√(x³+1) (h = 1): the same answer (H12)
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 1 (.incons [1])) == "notElementary"

/-! ## Degenerate settings (checklist item 2) -/

-- P = 0, P constant, deg P = 1, 2 (genus 0: ADRs 0009/0010): refused
#guard run (inp 0 sInvY 0 0) (cert (0, 0) 0 (.sol 0)) == R .notCurve
#guard run (inp 2 sInvY 0 (1 / 2)) (cert (1 / 2, 0) 0 (.sol 0)) == R .notCurve
#guard run (inp X sInvY 0 (1 / X)) (cert (0, 1) 0 (.sol 0)) == R .notCurve
#guard run (inp (X ^ 2 + 1) sInvY 0 (1 / (X ^ 2 + 1))) (cert (1, -X / 2) 0 (.sol 0)) == R .notCurve
-- an inverse of an element of norm 0 in the source (1/(y − y)): sourceMismatch
#guard run (inp P3 (.inv (.add .y (.neg .y))) 0 0) (cert bz3 0 (.sol 0)) == R .sourceMismatch
-- an empty λ (a degenerate witness)
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.incons [])) == R .linRejected
-- genus 2 (deg 5) and 3 (deg 8): the same checks
#guard run (inp (X ^ 5 + 1) sInvY 0 (1 / (X ^ 5 + 1))) (cert (1, -X / 5) 0 (.incons [1])) ==
  "notElementary"
#guard run (inp (X ^ 8 + 1) sInvY 0 (1 / (X ^ 8 + 1))) (cert (1, -X / 8) 0 (.incons [1])) ==
  "notElementary"

/-! ## The residue at infinity, directly -/

#guard resInfQ P4 X == 1          -- x dx/y on y² = x⁴+1: residue ±1
#guard resInfQ P4 (X ^ 2) == 0    -- x² dx/y: none
#guard resInfQ P4 (X ^ 3) == 0    -- x³ dx/y: τ₂ = 0 for (1 + u⁴)^{−1/2}
#guard resInfQ (X ^ 4 + X ^ 2 + 1) (X ^ 3) == -1/2  -- τ₂ = −1/2 for (1 + u² + u⁴)^{−1/2}

/-! ## Review probes (ADR 0011 review R2, `Probe.lean`; rule 9b: permanent)

Each kills a checker mutant that Appendix B v1 missed (Q1–Q5, mutation table). Every v1 curve
was palindromic with `lc = P(0)`; (p3), (p4), (p6) are not. -/

-- (p1) P = (x³+1)/x² is not a polynomial, but has a polynomial Bézout pair (x²/3, −x³/3).
--      x/y here is x²/√(x³+1), elementary. Must be refused (notCurve), never notElementary. [Q1]
def Pq : Lvl 0 := (X ^ 3 + 1) / X ^ 2
#guard decide ((X ^ 2 / 3) * Pq + (-X ^ 3 / 3) * D0 Pq = 1)
#guard run (inp Pq sXInvY 0 (X / Pq)) ⟨X ^ 2 / 3, -X ^ 3 / 3, 0, .incons [0, 1]⟩ == R .notCurve

-- (p2) P = x³ + x² = x²(x+1) with the non-polynomial pair s = 1/P, t = 0.
--      1/y = 1/(x√(x+1)), elementary. Must be refused. [Q2]
def Psq : Lvl 0 := X ^ 3 + X ^ 2
#guard run (inp Psq sInvY 0 (1 / Psq)) ⟨1 / Psq, 0, 0, .incons [1]⟩ == R .notCurve

-- (p3) P = (x²+x)² + 1 (not palindromic), c = Q′ + (4/11)·Lop(x)/2:
--      ∫ c/y = asinh(x² + x) + (4/11)·x·y, elementary with a residue at ∞ (resInfQ = 2). [Q3]
def Pa : Lvl 0 := X ^ 4 + 2 * X ^ 3 + X ^ 2 + 1
def ca : Lvl 0 := 12/11 * X ^ 4 + 20/11 * X ^ 3 + 8/11 * X ^ 2 + 2 * X + 15/11
def sca : XYExpr := .mul (.add (.add (.add (.add (.mul (.rat (12/11)) (.pow .x 4))
  (.mul (.rat (20/11)) (.pow .x 3))) (.mul (.rat (8/11)) (.pow .x 2))) (.mul (.rat 2) .x))
  (.rat (15/11))) (.inv .y)
def bza : HypCert := ⟨4/17 * X ^ 2 + 4/17 * X + 1, -X ^ 3 / 17 - 3/34 * X ^ 2 - 9/34 * X - 2/17, 0,
  .incons [-2, -3, 1]⟩
#guard checkCurve (inp Pa sca 0 (ca / Pa)) bza
#guard resInfQ Pa ca == 2
#guard run (inp Pa sca 0 (ca / Pa)) bza == R .residueAtInfinity

-- (p4) lc ≠ constant term: (1 + u²/2 + u⁴/2)^{−1/2} has u²-coefficient −1/4 [Q4]
#guard resInfQ (2 * X ^ 4 + X ^ 2 + 1) (X ^ 3) == -1/4

-- (p5) y·y in the source is P: stored A = P, B = 0 [Q5]
#guard run (inp P3 (.mul .y .y) P3 0) (cert bz3 0 (.sol 0)) == "integral"

-- (p6) H11 on a non-palindromic curve: another Hermite witness, same verdict at ∞
#guard run (inp Pa sca 0 (ca / Pa)) { bza with h := X ^ 2 - 1 } == R .residueAtInfinity

/-! ## H7 without `checkCurve` is false (review R1, `H7cex.lean`; checklist item 2's negative
control for the "outside the call-site shape" row)

`P = (x³+1)/(x+2)` is not a polynomial (`num P = x³+1`); `B` is chosen so that `c_r = 3x²/2`
(`h = 0`). `λ = [0, 0, 1, −3]` passes `checkLin`, yet `b = 1` solves the equation on `num P`. So
H7 needs `checkCurve` (v2), which refuses this input. -/

def Pn : Lvl 0 := (X ^ 3 + 1) / (X + 2)
def Bn : Lvl 0 := (3 / 2 * X ^ 2) / Pn
def inpn : HypInput := ⟨Pn, .rat 0, 0, Bn⟩
def cn : HypCert := ⟨0, 0, 0, .incons [0, 0, 1, -3]⟩
-- v1's H7 hypotheses hold: c.lin = incons λ, checkLin = true, degBound = 0
#guard checkLin inpn cn
#guard degBound inpn cn == 0
#guard crOf inpn cn == 3 / 2 * X ^ 2
-- b = 1 solves 2·(x³+1)·b′ + 3x²·b = 2·num(c_r): v1's H7 conclusion fails
#guard decide (D0 (X ^ 3 + 1) * 1 = 2 * crOf inpn cn)
-- v2's added hypothesis fails here, and the run never reaches checkLin
#guard !checkCurve inpn cn

end Risch.Hyp.Tests
