import Risch

/-! # ADR 0013 Amendment F5-gen: the statement-level control (permanent; signed off 2026-11-10)

The mutant: `toH` reads a generator `.gen _` as `0` (`some ⟨0, 0⟩`) instead of refusing it
(`none`), recursively (`toHg`), so the mutated source check `checkSrcHg` accepts sources with
generators. `srcVal` reads generators as `0` too, so F5's clauses without the conjunct cannot see
the mutant: on the mutated run's answers they **hold** in every realization (`old_integralLog_holds`
here; the `notElementaryLog` case, from `checkRem_sound` with its checks by `decide +kernel`, was run
once for ADR 0013's Amendment F5-gen and is kept out of this file: 5.5 GB peak). The amended
clauses (`inp.src.hasGen = false ∧ …`) are **false** in every realization (`new_*_false`).
Two `Iff.rfl` examples check that the amended clauses are literally F5's: removing the conjunct
from `HypBResult.Holds` breaks this file.

ADR 0011 amendment A (signed off 2026-11-20) replaced F5's `integralLog` body: the even part is
integrated (`certVal C R.ev (baseInt inp.A)` in place of `R.ev inp.A`). The `integralLog` example
and the two `integralLog` lemmas state the amended clause (they cannot cite `Holds` itself: the
mutated input `Ig` has no proof of the real check, which `.integralLog` needs); their roles are
unchanged. The `notElementaryLog` example and lemma are unchanged (amendment A's decision 4). -/

namespace Risch.Hyp.F5Gen

open Risch Risch.G0 Risch.Hyp
open scoped Differential

local notation "X" => Lvl.x 0

/-! The curve and ADR 0013's `notElementaryLog` example (`Test/HypLogChecks.lean`, copied). -/
def P3 : Lvl 0 := X ^ 3 + 1
def aS : Lvl 0 := X ^ 3 / 6 + 2 * X ^ 2 - X + 5 / 3
def inpS : HypInput := ⟨P3, .mul .x (.inv (.mul (.add (.rat 2) (.neg .x)) .y)), 0, X / ((2 - X) * P3)⟩
def cS : HypLogCert := ⟨1, -X / 3, 0, [⟨1/9, aS, X + 1⟩]⟩
def remS : HypCert := ⟨1, -X / 3, 0, .incons [1]⟩

def kind {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def kindB {inp : HypInput} : HypBResult inp → String
  | .stage2a r => kind r
  | .integralLog .. => "integralLog"
  | .notElementaryLog .. => "notElementaryLog"
  | .refused r rl => s!"refused {repr r}/{repr rl}"

-- the honest example still answers `notElementaryLog`
#guard kindB (rischHypB (fun _ => some remS) (fun _ => some cS) inpS) == "notElementaryLog"

/-- The mutant `toH`: a generator reads as `0`. -/
def toHg (P : Lvl 0) : XYExpr → Option HElt
  | .x => some ⟨Lvl.x 0, 0⟩
  | .y => some ⟨0, 1⟩
  | .gen _ => some ⟨0, 0⟩
  | .rat q => some ⟨(q : Lvl 0), 0⟩
  | .add a b => do pure (HElt.add (← toHg P a) (← toHg P b))
  | .neg a => do pure (HElt.neg (← toHg P a))
  | .mul a b => do pure (HElt.mul P (← toHg P a) (← toHg P b))
  | .inv a => do HElt.inv? P (← toHg P a)
  | .pow a k => do pure (HElt.pow P (← toHg P a) k)

def checkSrcHg (inp : HypInput) : Bool :=
  match toHg inp.P inp.src with
  | some u => decide (u.a = inp.A ∧ u.b = inp.B)
  | none => false

/-! ## `integralLog`: the source `.gen 0` on `y² = x³ + 1`, `A = B = 0`, `w = 0`, no logs -/

def Ig : HypInput := ⟨P3, .gen 0, 0, 0⟩
def cg : HypLogCert := ⟨1, -X / 3, 0, []⟩

-- the real run refuses the source; the mutated one accepts it, and every other check of the
-- `integralLog` branch passes (stage 2a has no certificate, so it refuses first)
#guard !checkSrcH Ig
#guard checkSrcHg Ig && checkCurve Ig cg.toCert && checkLog Ig cg
#guard kind (rischHyp (fun _ => none) Ig) == "refused Risch.Hyp.HypRefuse.noCertificate"

/-! ## `notElementaryLog`: `inpS`'s source plus `.gen 0` (`x/((2 − x)√(x³ + 1)) + g`) -/

def Ig2 : HypInput := ⟨P3, .add inpS.src (.gen 0), 0, inpS.B⟩

#guard !checkSrcH Ig2
#guard checkSrcHg Ig2 && checkCurve Ig2 cS.toCert && !checkLog Ig2 cS && checkRem Ig2 cS remS
#guard kind (rischHyp (fun _ => some remS) Ig2) == "refused Risch.Hyp.HypRefuse.sourceMismatch"

set_option linter.unusedSectionVars false

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The amended clauses are F5's (`integralLog` as amended by ADR 0011 amendment A). -/
example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (h) :
    HypBResult.Holds R (.integralLog c h) ↔
      (inp.src.hasGen = false ∧
        R.srcVal = certVal C R.ev (EvenPart.baseInt inp.A) + (R.ev c.w * R.y)′ + c.logVal R) :=
  Iff.rfl

example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (c₂ : HypCert) (h hl) :
    HypBResult.Holds R (.notElementaryLog c c₂ h hl) ↔
      (inp.src.hasGen = false ∧
        (R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
        R.ev (remInput inp c).B * R.y =
          (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
        ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
        ¬ HasElementaryIntegralAnyConstants L R.srcVal)) := Iff.rfl

/-- F5's `integralLog` clause (as amended by ADR 0011 amendment A) without its no-generator
conjunct holds for the mutated run's answer, in every realization. -/
theorem old_integralLog_holds (R : HypRealization Ig C L) :
    R.srcVal = EvenPart.HypBFull.val R ⟨EvenPart.baseInt Ig.A, cg.w, cg.logs⟩ := by
  simp only [EvenPart.HypBFull.val]
  rw [EvenPart.certVal_baseInt (C := C) R.ev R.x_deriv R.const Ig.A]
  change (0 : L) = R.ev 0 + (R.ev 0 * R.y)′ + ([] : List L).sum
  simp

/-- The amended clause is false, in every realization. -/
theorem new_integralLog_false (R : HypRealization Ig C L) :
    ¬ (Ig.src.hasGen = false ∧
      R.srcVal = EvenPart.HypBFull.val R ⟨EvenPart.baseInt Ig.A, cg.w, cg.logs⟩) :=
  fun h => absurd h.1 (by decide)

/-- The amended clause is false, in every realization. -/
theorem new_notElementaryLog_false (R : HypRealization Ig2 C L) :
    ¬ (Ig2.src.hasGen = false ∧
      (R.srcVal = R.ev Ig2.A + R.ev (remInput Ig2 cS).B * R.y + (R.ev cS.w * R.y)′ + cS.logVal R ∧
      R.ev (remInput Ig2 cS).B * R.y =
        (R.ev remS.h * R.y)′ + R.ev (crOf (remInput Ig2 cS) remS) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput Ig2 cS) remS) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal)) :=
  fun h => absurd h.1 (by decide)

end Risch.Hyp.F5Gen

#print axioms Risch.Hyp.F5Gen.old_integralLog_holds
#print axioms Risch.Hyp.F5Gen.new_integralLog_false
#print axioms Risch.Hyp.F5Gen.new_notElementaryLog_false
