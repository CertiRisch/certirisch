import Risch

/-!
# ADR 0015's Appendix B: the checker and run tests over `K = ℚ(√d)`

Verbatim from the signed-off ADR's Appendix B (draft v2; only the namespace `Risch.Draft15`
changed to `Risch.HypK`). The path certificates (E0–E5) are the producer prototype's; S3 re-runs
them with `scripts/hyp_k_producer.py`'s output.
-/
namespace Risch.HypK.Tests
open Risch Risch.G0 Risch.G0K Risch.Hyp Risch.HypK CompPoly

local notation "X" => Lvl.x 0
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (2 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare (5 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

def kkind {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → String
  | .base (.stage2a (.integral ..)) => "stage2a integral"
  | .base (.stage2a (.notElementary ..)) => "stage2a notElementary"
  | .base (.stage2a (.refused _)) => "stage2a refused"
  | .base (.integralLog ..) => "integralLog"
  | .base (.notElementaryLog ..) => "notElementaryLog"
  | .base (.refused ..) => "base refused"
  | .integralLogK .. => "integralLogK"
  | .refused _ _ .noCertificate => "refused noCertificate"
  | .refused _ _ .notCurve => "refused notCurve"
  | .refused _ _ .sourceMismatch => "refused sourceMismatch"
  | .refused _ _ .identityFails => "refused identityFails"

/-- The run with no stage-2a or ADR 0013 certificate and the given certificate over `K`. -/
def runK {K : Type} [Field K] [DecidableEq K] [CharZero K] (inp : HypInput)
    (c : Option (HypLogCertK K)) : String :=
  kkind (rischHypK (fun _ => none) (fun _ => none) (fun _ => c) inp)


/-! ### Path tests (the prototype's certificates: stand-ins for S3's producer)

`ℚ(i)`: `∫ dx/(x√(x³ − 1))` and `∫ dx/(x⁴√(x³ − 1))`; `ℚ(√2)` on a genus-2 curve; a two-component
log part over `ℚ(i)` (one rational coefficient with `u` over `K`, one `i`-coefficient); `ℚ(√5)` with
an algebraic part; a residue at infinity only over `ℚ(i)` (E5). Each entry is a stage-2a and
ADR 0013 refusal today (`log producer: irrational residue`). -/

-- 1/(x*sqrt(x**3-1)): K = Q(sqrt(-1)); w = 0; logs = [(I/3, 1, -I)]
def inpE0 : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (-1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0) * X ^ 1))⟩
def cE0 : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (1/3 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩

-- 1/(x**4*sqrt(x**3-1)): K = Q(sqrt(-1)); w = 1/(3*x**3); logs = [(I/6, 1, -I)]
def inpE1 : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (-1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow .x 4) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7 + (-1 : Lvl 0) * X ^ 4))⟩
def cE1 : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((cc (⟨(1/3 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 3)),
   [⟨(⟨(0 : ℚ), (1/6 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩

-- 1/(x*sqrt(x**6+2)): K = Q(sqrt(2)); w = 0; logs = [(sqrt(2)/12, 1, -sqrt(2)/2)]
def inpE2 : HypInput := ⟨((1 : Lvl 0) * X ^ 6 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7 + (2 : Lvl 0) * X ^ 1))⟩
def cE2 : HypLogCertK (QF (2)) :=
  ⟨(((1 : Lvl 0)) / ((2 : Lvl 0))), (((-1 : Lvl 0) * X ^ 1) / ((12 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (2))),
   [⟨(⟨(0 : ℚ), (1/12 : ℚ)⟩ : QF (2)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (2))), (cc (⟨(0 : ℚ), (-1/2 : ℚ)⟩ : QF (2)))⟩]⟩

-- x**2/(sqrt(x**4-1)*(x**4+1)): K = Q(sqrt(-1)); w = 0; logs = [(1/16, x**4 + 2*x**2 - 1, 2*x), (I/16, x**4 - 2*x**2 - 1, 2*I*x)]
def inpE3 : HypInput := ⟨((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0)), (.mul (.pow .x 2) (.inv (.mul .y (.add (.pow .x 4) (.rat (1 : ℚ)))))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 2) / ((1 : Lvl 0) * X ^ 8 + (-1 : Lvl 0)))⟩
def cE3 : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(1/16 : ℚ), (0 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)⟩, ⟨(⟨(0 : ℚ), (1/16 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(-2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (2 : ℚ)⟩ : QF (-1)) * tt)⟩]⟩

-- (3*x**2+2)*sqrt(x**4+5)/x**7: K = Q(sqrt(5)); w = (-4*x**4 - 45*x**2 - 20)/(60*x**6); logs = [(sqrt(5)/40, x**4 + 20/3, -sqrt(5)*x**4/15 - 4*sqrt(5)/3)]
def inpE4 : HypInput := ⟨((1 : Lvl 0) * X ^ 4 + (5 : Lvl 0)), (.mul (.mul (.add (.mul (.rat (3 : ℚ)) (.pow .x 2)) (.rat (2 : ℚ))) .y) (.inv (.pow .x 7))), ((0 : Lvl 0)), (((3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((1 : Lvl 0) * X ^ 7))⟩
def cE4 : HypLogCertK (QF (5)) :=
  ⟨(((1 : Lvl 0)) / ((5 : Lvl 0))), (((-1 : Lvl 0) * X ^ 1) / ((20 : Lvl 0))), ((cc (⟨(-1/15 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 4 + cc (⟨(-3/4 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 2 + cc (⟨(-1/3 : ℚ), (0 : ℚ)⟩ : QF (5))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 6)),
   [⟨(⟨(0 : ℚ), (1/40 : ℚ)⟩ : QF (5)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (5)) * tt ^ 4 + cc (⟨(20/3 : ℚ), (0 : ℚ)⟩ : QF (5))), (cc (⟨(0 : ℚ), (-1/15 : ℚ)⟩ : QF (5)) * tt ^ 4 + cc (⟨(0 : ℚ), (-4/3 : ℚ)⟩ : QF (5)))⟩]⟩


-- x/sqrt(1-x**4): K = Q(sqrt(-1)); w = 0; logs = [(-I/4, x**2, -I)] (residue at infinity only:
-- `u = x² − i·y` has norm `−1`, a unit, as ADR 0013's Pell cases but over `ℚ(i)`)
def inpE5 : HypInput := ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0)), (.mul .x (.inv .y)), ((0 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0)))⟩
def cE5 : HypLogCertK (QF (-1)) :=
  ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (-1/4 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩

#guard runK inpE0 (some cE0) == "integralLogK"
#guard runK inpE1 (some cE1) == "integralLogK"
#guard runK inpE2 (some cE2) == "integralLogK"
#guard runK inpE3 (some cE3) == "integralLogK"
#guard runK inpE4 (some cE4) == "integralLogK"
#guard runK inpE5 (some cE5) == "integralLogK"
-- E5 with the coefficient doubled (the residue at infinity counted at both places): rejected
#guard runK inpE5 (some { cE5 with logs := [⟨⟨0, -1/2⟩, cc ⟨1, 0⟩ * tt ^ 2, cc ⟨0, -1⟩⟩] }) ==
  "refused identityFails"
#guard checkLogK inpE0 cE0 && checkLogK inpE3 cE3 && checkLogK inpE4 cE4

/-! ### Every refusal, with its honest control (the path tests above) -/

#guard runK inpE0 (none : Option (HypLogCertK (QF (-1)))) == "refused noCertificate"
#guard runK inpE0 (some { cE0 with s := 0 }) == "refused notCurve"
#guard runK { inpE0 with src := .y } (some cE0) == "refused sourceMismatch"
-- a source naming a generator (read as `0` by `srcVal`; review M-1): refused by `toH`
#guard runK { inpE0 with src := .gen 0 } (some cE0) == "refused sourceMismatch"
#guard runK ⟨(1 : Lvl 0) * X ^ 3 + 1, .gen 0, 0, 0⟩
  (some (⟨1, -X / 3, 0, []⟩ : HypLogCertK (QF (-1)))) == "refused sourceMismatch"
#guard runK inpE0 (some { cE0 with logs := [] }) == "refused identityFails"

/-! ### Forgeries (rule 9b) -/

-- the conjugate coefficient alone: rejected …
#guard runK inpE0 (some { cE0 with logs := [⟨⟨0, -1/3⟩, cc ⟨1, 0⟩, cc ⟨0, -1⟩⟩] }) ==
  "refused identityFails"
-- … the conjugate `u` alone: rejected …
#guard runK inpE0 (some { cE0 with logs := [⟨⟨0, 1/3⟩, cc ⟨1, 0⟩, cc ⟨0, 1⟩⟩] }) ==
  "refused identityFails"
-- … the Galois conjugate of the whole certificate (both): accepted (honest: the other embedding)
#guard runK inpE0 (some { cE0 with logs := [⟨⟨0, -1/3⟩, cc ⟨1, 0⟩, cc ⟨0, 1⟩⟩] }) == "integralLogK"
-- one of the two components of E3 alone: rejected (each is needed)
#guard runK inpE3 (some { cE3 with logs := cE3.logs.take 1 }) == "refused identityFails"
#guard runK inpE3 (some { cE3 with logs := cE3.logs.drop 1 }) == "refused identityFails"
-- the algebraic part dropped: rejected
#guard runK inpE1 (some { cE1 with w := 0 }) == "refused identityFails"
#guard runK inpE4 (some { cE4 with w := 0 }) == "refused identityFails"
-- `√2` read as `−√2` in the coefficient only: rejected
#guard runK inpE2 (some { cE2 with logs := [⟨⟨0, -1/12⟩, cc ⟨1, 0⟩, cc ⟨0, -1/2⟩⟩] }) ==
  "refused identityFails"
-- a certificate of another integrand (E1's for E0's problem): rejected
#guard runK inpE0 (some cE1) == "refused identityFails"

/-! ### Degenerate settings (checklist item 2) -/

-- a zero log term (`a = b = 0`) is inert (ADR 0013's decision 3, over `K`)
#guard runK inpE0 (some { cE0 with logs := cE0.logs ++ [⟨⟨5, 7⟩, 0, 0⟩] }) == "integralLogK"
-- a zero coefficient is inert
#guard runK inpE0 (some { cE0 with logs := cE0.logs ++ [⟨0, cc ⟨1, 0⟩, cc ⟨0, 1⟩⟩] }) ==
  "integralLogK"
#guard logOddK (ofQ inpE0.P) (⟨⟨5, 7⟩, 0, 0⟩ : LogTermK (QF (-1))) == 0
-- `K = ℚ`: ADR 0013's certificate of `∫ dx/(x√(x³ + 1))`, read over `ℚ`, passes
def inpQ : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul .x .y))),
  ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
def cQ : HypLogCertK ℚ := ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩]⟩
#guard runK inpQ (some cQ) == "integralLogK"
-- the zero integrand with the empty certificate (`w = 0`, no log terms) over `ℚ(i)`
#guard runK ⟨(1 : Lvl 0) * X ^ 3 + 1, .rat 0, 0, 0⟩
  (some (⟨1, -X / 3, 0, []⟩ : HypLogCertK (QF (-1)))) == "integralLogK"
-- the empty certificate on an input with residues: rejected (E0 above, `logs := []`)
-- `d = 4` is a square: no `Field (QF 4)` instance can be built (its `Fact` is false)
example : IsSquare (4 : ℚ) := ⟨2, by norm_num⟩

/-! ### ADR 0013's answers are unchanged (M5): `rischHypB` answers first -/

def cQB : HypLogCert := ⟨1, -X / 3, 0, [⟨1/3, -1, 1⟩]⟩
#guard kkind (rischHypK (fun _ => none) (fun _ => some cQB) (fun _ => some cE0) inpQ) ==
  "integralLog"
-- stage 2a's answers pass through, `integral` and `notElementary`, whatever the `K` producer offers
def inpI2 : HypInput := ⟨(1 : Lvl 0) * X ^ 3 + 1, .mul (.pow .x 2) (.inv .y), 0, X ^ 2 / ((1 : Lvl 0) * X ^ 3 + 1)⟩
def inpN2 : HypInput := ⟨(1 : Lvl 0) * X ^ 3 + 1, .inv .y, 0, 1 / ((1 : Lvl 0) * X ^ 3 + 1)⟩
#guard kkind (rischHypK (fun _ => some ⟨1, -X / 3, 0, .sol (2/3)⟩) (fun _ => none)
  (fun _ => some (⟨1, -X / 3, cc ⟨2/3, 0⟩, []⟩ : HypLogCertK (QF (-1)))) inpI2) == "stage2a integral"
#guard runK inpI2 (some (⟨1, -X / 3, cc ⟨2/3, 0⟩, []⟩ : HypLogCertK (QF (-1)))) == "integralLogK"
#guard kkind (rischHypK (fun _ => some ⟨1, -X / 3, 0, .incons [1]⟩) (fun _ => none)
  (fun _ => some cE0) inpN2) == "stage2a notElementary"
-- a stage-2a refusal and an ADR 0013 refusal reach the `K` check
#guard kkind (rischHypK (fun _ => none) (fun _ => some cQB) (fun _ => some cE0) inpE0) ==
  "integralLogK"

/-! ### A proxy for the `agree` control (review L-1). No guard can see a realization field; the
statement-level witnesses are E1 and E3 (the checklist). This guard is only the `K(x)` side: the
certificate of `B` does not certify `B(−x)`. (On E0 itself, whose right-hand side does not depend
on `evK(x)`, M1 would still hold without `agree`.) -/
#guard !checkLogK { inpE0 with B := ((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1) } cE0

end Risch.HypK.Tests
