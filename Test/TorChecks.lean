import Risch

/-! # ADR 0020 Appendix B, against the library (signed off 2026-11-11; verbatim from
`~/scratch/adr20/Tests.lean`, which was compiled appended to the draft). -/

/-! # ADR 0020 draft v2 tests (Appendix B): compiled appended to `Draft.lean`

The 8 cubic entries' certificates (the producer's, untrusted; Lean decides), the run, forgeries
(rule 9b), degenerate witnesses (checklist item 2), and the torsion control. -/

namespace Risch.Tor.Tests

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor

local notation "X" => Lvl.x 0

/-- The input with the stored integrand computed by `toH` (an honest front end). -/
def inp (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

-- 1/((x + 3)*sqrt(x**3 + 1))  (y² = x**3 + 1, Q(√-26))
def c0 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/26⟩, ⟨5, 2, 3⟩⟩
def i0 : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i0 c0
-- 1/(sqrt(1 - x**3)*(x + 3))  (y² = 1 - x**3, Q(√28))
def c1 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, 28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 1/28⟩, ⟨19, 3, 3⟩⟩
def i1 : HypInput := inp (1 - X ^ 3) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i1 c1
-- 1/((x + 3)*sqrt(x**3 - 1))  (y² = x**3 - 1, Q(√-28))
def c2 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, -28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/28⟩, ⟨11, 4, 6⟩⟩
def i2 : HypInput := inp (X ^ 3 - 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i2 c2
-- 1/((x + 3)*sqrt(-x**3 - 1))  (y² = -x**3 - 1, Q(√26))
def c3 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, 26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 1/26⟩, ⟨5, 1, 3⟩⟩
def i3 : HypInput := inp (-X ^ 3 - 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i3 c3
-- x/((x + 3)*sqrt(x**3 + 1))  (y² = x**3 + 1, Q(√-26))
def c4 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 3/26⟩, ⟨5, 2, 3⟩⟩
def i4 : HypInput := inp (X ^ 3 + 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i4 c4
-- x/(sqrt(1 - x**3)*(x + 3))  (y² = 1 - x**3, Q(√28))
def c5 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, 28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -3/28⟩, ⟨19, 3, 3⟩⟩
def i5 : HypInput := inp (1 - X ^ 3) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i5 c5
-- x/((x + 3)*sqrt(x**3 - 1))  (y² = x**3 - 1, Q(√-28))
def c6 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, -28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 3/28⟩, ⟨11, 4, 6⟩⟩
def i6 : HypInput := inp (X ^ 3 - 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i6 c6
-- x/((x + 3)*sqrt(-x**3 - 1))  (y² = -x**3 - 1, Q(√26))
def c7 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, 26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -3/26⟩, ⟨5, 1, 3⟩⟩
def i7 : HypInput := inp (-X ^ 3 - 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i7 c7

/-! ## The run: `rischTor` with no stage-2a, log or `K` certificate reaches `notElementaryTor` -/

def kindT {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    TorResult K i → String
  | .base _ => "base"
  | .notElementaryTor .. => "notElementaryTor"
  | .refused _ _ _ w => s!"refused {repr w}"

instance : Fact (¬ IsSquare (-26 : ℚ)) := QF.fact_not_isSquare (by decide)

def runT (i : HypInput) (c : Option TorCert) : String :=
  kindT (rischTor (K := QF (-26)) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => c) i)

#guard runT i0 (some c0) == "notElementaryTor"
#guard runT i0 none == "refused Risch.Tor.TorRefuse.noCertificate"

/-! ## Forgeries and degenerate witnesses (each must fail) -/

-- the residue unit scaled (the residue equation fails)
#guard !checkTor i0 { c0 with e := ⟨0, -1/13⟩ }
-- `e = 0`
#guard !checkTor i0 { c0 with e := 0 }
-- the coefficient doubled (`n = 2`: the residue equation fails)
#guard !checkTor i0 { c0 with places := [⟨⟨-3, 0⟩, ⟨0, 1⟩, 2⟩] }
-- no places (the pole at `x = −3` unlisted)
#guard !checkTor i0 { c0 with places := [] }
-- `β = 0` (not a place of the curve's `y ≠ 0` part)
#guard !checkTor i0 { c0 with places := [⟨⟨-3, 0⟩, 0, 1⟩] }
-- `β` not a square root of `P(α)` (`β = 2√d`)
#guard !checkTor i0 { c0 with places := [⟨⟨-3, 0⟩, ⟨0, 2⟩, 1⟩], e := ⟨0, -1/52⟩ }
-- `α` not a pole (`α = −2`)
#guard !checkTor i0 { c0 with places := [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩] }
-- the second prime of draft v1 alone also certifies (one prime suffices: AEC VII.3.4)
#guard checkTor i0 { c0 with pr := ⟨17, 5, 9⟩ }
-- a prime whose `m` is not the reduced order (`m·S ∉ E₁`)
#guard !checkTor i0 { c0 with pr := ⟨5, 2, 2⟩ }
-- `s` not a square root of `d` mod `p`
#guard !checkTor i0 { c0 with pr := ⟨5, 1, 3⟩ }
-- `p = 2`, `p` not prime, `m = 0`
#guard !checkTor i0 { c0 with pr := ⟨2, 0, 3⟩ }
#guard !checkTor i0 { c0 with pr := ⟨15, 2, 3⟩ }
#guard !checkTor i0 { c0 with pr := ⟨5, 2, 0⟩ }
-- `d` wrong (the field changes: `β² ≠ P(α)`)
#guard !checkTor i0 { c0 with d := -27, places := [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], e := ⟨0, -1/27⟩ }
-- `Dn`'s Bézout pair wrong
#guard !checkTor i0 { c0 with tD := 2 }
-- the curve: degree 4 is refused (milestone 2)
#guard !checkTor (inp (X ^ 4 + 1) (.inv (.mul (.add .x (.rat 3)) .y))) c0

/-! ## KEEP forgeries for mutants M1, M4, M13 (see the ADR's mutation table) -/

-- M1: a wrong `m` whose multiple has `1/x` `p`-integral but not `0` mod `𝔭` (not in `E₁`)
#guard (List.range 9).all fun m => m % 3 == 0 || !checkPrime i0 c0 ⟨5, 2, m⟩
#guard (List.range 9).all fun m => m % 9 == 0 || !checkPrime i0 c0 ⟨17, 5, m⟩
-- M4: two poles (`x = −3`, `x = 2`), only one listed: the count check rejects
def iTwo : HypInput := inp (X ^ 3 + 1)
  (.inv (.mul (.mul (.add .x (.rat 3)) (.add .x (.rat (-2)))) .y))
-- (`Dn = x² + x − 6`: Bézout `sD = −4/25`, `tD = (2x + 1)/25`; the residue at `(−3, √−26)` is
-- `√−26/130`; the place over `x = 2` (`β = 3`, residue `1/15`) is omitted)
#guard !checkDivisor iTwo { c0 with sD := -4/25, tD := (2 * X + 1) / 25, e := ⟨0, 1/130⟩ }
-- M13: `α = −2` is not a pole, but `β² = P(−2) = −7` and `G(α) = n·e·Dn′(α)·β` hold over `ℚ(√−7)`
#guard !checkDivisor i0 ⟨c0.base, 0, 1, -7, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/7⟩, c0.pr⟩

/-! ## The torsion control: `Q = (2, 3)` on `y² = x³ + 1` (order 6; `2Q` has order 3) -/

-- `1/((x − 2)·y)`: residue `±1/3` at `(2, ±3)`; `e = 1/3`, `n = 1`; any `d` (here −26: `β = 3`)
def ct (pr : TorPrime) : TorCert :=
  ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨2, 0⟩, ⟨3, 0⟩, 1⟩], ⟨1/3, 0⟩, pr⟩
def it : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat (-2))) .y))
-- the divisor checks (honest), but no prime certifies: `3·S = O` is not in `E₁`, and `m·S` for
-- `3 ∤ m` reduces to a point of order 3, not to `O`
#guard checkDivisor it (ct ⟨5, 2, 3⟩)
#guard (List.range 13).all fun m => !checkTor it (ct ⟨5, 2, m⟩)
#guard (List.range 13).all fun m => !checkTor it (ct ⟨7, 3, m⟩)

/-! ## The review's KEEP guards (draft v2; `~/scratch/review-adr20/Tests-keep.lean`, review
2026-11-11, adapted to the single prime: each certificate keeps the reviewer's first prime, which
passed `checkPrime` under its mutant). H-1, M-2 (N9), M-3 (N3), L-1 (N2, N6), and N5, N8. -/

/-! ## H-1 (d a square): the elementary `w′/w` on `y² = x³ + 17`, `d = 1` -/

def srcW : XYExpr :=
  .mul (.add (.add (.pow .x 3) (.mul (.rat 15) (.pow .x 2))) (.rat (-34)))
    (.inv (.mul (.add (.add (.add (.pow .x 3) (.mul (.rat (-1)) (.pow .x 2)))
      (.mul (.rat (-10)) .x)) (.rat (-8))) .y))
def iW : HypInput := inp (X ^ 3 + 17) srcW
def mx (a b : ℚ) : QF 1 := ⟨(a + b) / 2, (a - b) / 2⟩
def bW : HypCert := ⟨1 / 17, -X / 51, 0, .sol 0⟩
def sDW : Lvl 0 := 37 / 90 - 31 * X / 150
def tDW : Lvl 0 := 31 * X ^ 2 / 450 - 4 * X / 25 - 193 / 450
def cW : TorCert :=
  ⟨bW, sDW, tDW, 1,
    [⟨mx (-2) 4, mx 3 9, 1⟩, ⟨mx (-2) (-1), mx 3 4, 1⟩, ⟨mx (-1) 4, mx 4 9, 1⟩], 1,
    ⟨3, 1, 1⟩⟩
-- KEEP (H-1): `checkTor` passed on draft v1; draft v2 checks `d` non-square
#guard !checkTor iW cW

/-! ## N9 (no `Nodup`): the same elementary integrand, `d = −26`, `(−2, 3)` listed twice -/
def cN9 : TorCert :=
  ⟨bW, sDW, tDW, -26, [⟨⟨-2, 0⟩, ⟨3, 0⟩, 1⟩, ⟨⟨-2, 0⟩, ⟨3, 0⟩, 1⟩, ⟨⟨-1, 0⟩, ⟨4, 0⟩, 1⟩], 1,
    ⟨3, 1, 3⟩⟩
#guard !checkTor iW cN9

/-! ## N3 (no model `p`-integrality): `Z/7` torsion, `y² = x³ − 43x + 166` scaled by 15 -/
def iN3 : HypInput := inp (X ^ 3 - 43 / 50625 * X + 166 / 11390625) (.inv (.mul (.add .x (.rat (-1/75))) .y))
def cN3 : TorCert :=
  ⟨⟨991838671875 * X / 212992 + 25526390625 / 212992,
     -330612890625 * X ^ 2 / 212992 - 8508796875 * X / 212992 + 93605625 / 106496, 0, .sol 0⟩,
   0, 1, -26, [⟨⟨1/75, 0⟩, ⟨8/3375, 0⟩, 1⟩], ⟨3375/8, 0⟩, ⟨3, 1, 1⟩⟩
#guard checkDivisor iN3 cN3
#guard nsmulPt (model iN3.P) (pointS iN3 cN3) 7 = none   -- S has order 7
#guard !checkTor iN3 cN3

/-! ## N5 (no `p`-integrality of `z = 1/x` in `inE1`): `Z/7` torsion, integral model -/
def iN5 : HypInput := inp (X ^ 3 - 43 * X + 166) (.inv (.mul (.add .x (.rat (-3))) .y))
def cN5 : TorCert :=
  ⟨⟨387 * X / 212992 + 2241 / 212992, -129 * X ^ 2 / 212992 - 747 * X / 212992 + 1849 / 106496, 0,
    .sol 0⟩, 0, 1, -26, [⟨⟨3, 0⟩, ⟨8, 0⟩, 1⟩], ⟨1/8, 0⟩, ⟨3, 1, 3⟩⟩
#guard checkDivisor iN5 cN5
#guard nsmulPt (model iN5.P) (pointS iN5 cN5) 7 = none   -- S has order 7
#guard !checkTor iN5 cN5

/-! ## N8 (no `checkSrcH`): the stored integrand of entry 44 under the source `0` -/
#guard !checkTor ⟨i0.P, .rat 0, i0.A, i0.B⟩ c0

/-! ## N6 (no `p ≠ 2` alone): `y² = x³ − 2`, `(3, 5)`, `d = −3`; everything else passes at `p = 2` -/
def iN6 : HypInput := inp (X ^ 3 - 2) (.inv (.mul (.add .x (.rat (-3))) .y))
def cN6 : TorCert := ⟨⟨-1/2, X / 6, 0, .sol 0⟩, 0, 1, -3, [⟨⟨3, 0⟩, ⟨5, 0⟩, 1⟩], ⟨1/5, 0⟩,
  ⟨2, 1, 1⟩⟩
#guard checkDivisor iN6 cN6
#guard !checkPrime iN6 cN6 ⟨2, 1, 1⟩

/-! ## N2 (no `p ∤ d`): entry 44's certificate at the ramified prime 13 (`s = 0`) -/
#guard !checkPrime i0 c0 ⟨13, 0, 1⟩

end Risch.Tor.Tests

/-! # The re-review's KEEP guards for M9 and N12 (`~/scratch/review-adr20v2/Keep2.lean`, re-review
2026-11-11, verbatim below this line).
Each passes on draft v2; under its mutant the certificate passes `checkTor` on an elementary
integrand (a false `notElementaryTor`). -/

namespace Risch.Tor.Keep2

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Tor.Tests

local notation "X" => Lvl.x 0

/-! ## M9 (no `deg P = 3`): the quartic `y² = x⁴ + 4x³ + x² − 18x − 15 = q² + 2(x+2)(x+1)(x−4)`,
`q = x² + x + 1`; the source is `w′/w`, `w = (y − q)/(y + q)` (elementary) -/
def srcM9 : XYExpr :=
  .mul (.add (.add (.add (.add (.mul (.rat (-1)) (.pow .x 4)) (.mul (.rat 3) (.pow .x 3)))
      (.mul (.rat 33) (.pow .x 2))) (.mul (.rat 40) .x)) (.rat 6))
    (.inv (.mul (.add (.add (.add (.pow .x 3) (.mul (.rat (-1)) (.pow .x 2)))
      (.mul (.rat (-10)) .x)) (.rat (-8))) .y))
def iM9 : HypInput := inp (X ^ 4 + 4 * X ^ 3 + X ^ 2 - 18 * X - 15) srcM9
def cM9 : TorCert :=
  ⟨⟨-362 * X ^ 2 / 12177 - 872 * X / 12177 + 29 / 451,
     181 * X ^ 3 / 24354 + 617 * X ^ 2 / 24354 - 68 * X / 4059 - 443 / 4059, 0, .sol 0⟩,
   sDW, tDW, -26, [⟨⟨4, 0⟩, ⟨21, 0⟩, 1⟩, ⟨⟨-1, 0⟩, ⟨1, 0⟩, 1⟩, ⟨⟨-2, 0⟩, ⟨3, 0⟩, 1⟩], 1, ⟨3, 1, 3⟩⟩
#guard checkCurve iM9 cM9.base && checkSrcH iM9 && checkDivisor iM9 cM9
#guard !checkTor iM9 cM9

/-! ## N12 (no `checkCurve`, degree kept): the singular cubic `y² = x²(x + 1)` (genus 0); the
source `1/((x − 3)·y)` is elementary (`u = y/x`: `(1/6) log((u−2)/(u+2)) − (1/3) log((u−1)/(u+1))`) -/
def iN12 : HypInput := inp (X ^ 3 + X ^ 2) (.inv (.mul (.add .x (.rat (-3))) .y))
def cN12 : TorCert := ⟨⟨0, 0, 0, .sol 0⟩, 0, 1, -26, [⟨⟨3, 0⟩, ⟨6, 0⟩, 1⟩], ⟨1/6, 0⟩, ⟨5, 2, 2⟩⟩
#guard checkSrcH iN12 && checkDivisor iN12 cN12
#guard !checkTor iN12 cN12

end Risch.Tor.Keep2
