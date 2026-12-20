import Risch.Lint.DroppedHyp
import Mathlib.Tactic.Lemma

/-!
# `Risch.Lint.DroppedHyp`: flagged and not-flagged cases

Each flagged case must fail with the linter's error (`#guard_msgs` on the error text); each not-flagged
case must give no message (`#guard_msgs` with no expected messages).
-/

set_option linter.unusedSectionVars false

namespace Risch.Lint.Test

section Flagged
variable (n : Nat) (h : 0 < n)

-- the probe's case: `h` mentions `n`, which the statement uses

/-- error: section hypothesis(es) dropped from theorem `Risch.Lint.Test.dropped`: h. Each one's type mentions a variable the theorem includes (directly or through other dropped variables), but the statement does not mention it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option risch.linter.droppedHyp false to disable). -/
#guard_msgs in
theorem dropped : n + 0 = n := rfl

-- `lemma` (Mathlib's syntax) is checked the same way

/-- error: section hypothesis(es) dropped from theorem `Risch.Lint.Test.droppedLemma`: h. Each one's type mentions a variable the theorem includes (directly or through other dropped variables), but the statement does not mention it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option risch.linter.droppedHyp false to disable). -/
#guard_msgs in
lemma droppedLemma : n + 0 = n := rfl

end Flagged

section CheckPlaceShape
-- the shape of ADR 0065's `checkPlaceK_red`: `hR` mentions `σ`, dropped too, whose type mentions `R`
variable (R : Nat) (σ : Fin R → Nat) (hR : ∀ i, σ i < R)


/-- error: section hypothesis(es) dropped from theorem `Risch.Lint.Test.shape`: hR (with σ, also dropped). Each one's type mentions a variable the theorem includes (directly or through other dropped variables), but the statement does not mention it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option risch.linter.droppedHyp false to disable). -/
#guard_msgs in
theorem shape : R + 0 = R := rfl

-- the fix: `include hR in`
#guard_msgs in
include hR in
theorem shapeFixed : R + 0 = R := rfl

end CheckPlaceShape

section Implicit
variable (n : Nat) {hi : 0 < n}


/-- error: section hypothesis(es) dropped from theorem `Risch.Lint.Test.implicitDropped`: hi. Each one's type mentions a variable the theorem includes (directly or through other dropped variables), but the statement does not mention it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option risch.linter.droppedHyp false to disable). -/
#guard_msgs in
theorem implicitDropped : n + 0 = n := rfl

end Implicit

section Universe
-- `Type*`-style universe variables: matched up to universe names
universe u
variable {α : Sort u} (a : α) (ha : a = a)


/-- error: section hypothesis(es) dropped from theorem `Risch.Lint.Test.univDropped`: ha. Each one's type mentions a variable the theorem includes (directly or through other dropped variables), but the statement does not mention it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option risch.linter.droppedHyp false to disable). -/
#guard_msgs in
theorem univDropped : a = a := rfl

#guard_msgs in
include ha in
theorem univIncluded : a = a := rfl

end Universe

section NotFlagged
variable (n : Nat) (h : 0 < n) (m : Nat) (hm : 0 < m)

-- `include h in`; `hm` is about `m`, which this theorem does not use: not flagged either
#guard_msgs in
include h in
theorem withInclude : n + 0 = n := rfl

-- `omit h in`: a deliberate generalization
#guard_msgs in
omit h in
theorem withOmit : n + 0 = n := rfl

-- the theorem mentions `h`
#guard_msgs in
theorem mentions : h = h := rfl

-- the option off
#guard_msgs in
set_option risch.linter.droppedHyp false in
theorem optionOff : n + 0 = n := rfl

-- `omit` nested inside `open … in`
#guard_msgs in
open Nat in
omit h in
theorem nestedOmit : n + 0 = n := rfl

end NotFlagged

section SectionInclude
variable (n : Nat) (h : 0 < n)
include h

#guard_msgs in
theorem sectionInclude : n + 0 = n := rfl

end SectionInclude

section Instance
variable (n : Nat) [NeZero n]

-- an instance binder is not a hypothesis the text should mention
#guard_msgs in
theorem instDropped : n + 0 = n := rfl

end Instance

section AnonInstance
-- an anonymous instance binder before the hypotheses: its hygienic name differs between elaborations,
-- so it is matched by kind and type (census false positives before this case existed)
variable (n : Nat) [NeZero n] (h : 0 < n)

#guard_msgs in
theorem anonMentions : h = h := rfl

#guard_msgs in
include h in
theorem anonInclude : n + 0 = n := rfl

/-- error: section hypothesis(es) dropped from theorem `Risch.Lint.Test.anonDropped`: h. Each one's type mentions a variable the theorem includes (directly or through other dropped variables), but the statement does not mention it, so Lean leaves it out and the theorem claims more than its text. Keep it with `include … in`, or drop it on purpose with `omit … in` (Risch.Lint.DroppedHyp; set_option risch.linter.droppedHyp false to disable). -/
#guard_msgs in
theorem anonDropped : n + 0 = n := rfl

end AnonInstance

section AnonSectionInclude
variable (n : Nat) [NeZero n] (h : 0 < n)
include h

#guard_msgs in
theorem anonSectionInclude : n + 0 = n := rfl

end AnonSectionInclude

end Risch.Lint.Test
