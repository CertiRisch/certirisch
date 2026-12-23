import Risch.C7a.Run

/-!
# ADR 0065 §29.15: C7a's switch from `integrateMC0` to `integrateMCc` (checklist item 11)

Since the switch, `runC7a`'s last step is class C's run (`integrateMCc`; since route R's switch, ADR 0065 §28.48 step 3,
the field-generic `integrateMCcQ`), so `runC7a` is C6c-7's `integrateMC` (`runC7a_eq_integrateMC`), and C6c-7's S6 is
proved by unfolding. This file keeps the §29.15 switch's proof: `runC7aOld` is a verbatim copy of C7a-D3's body as
signed at §29.7 (v2.1, last step `integrateMC0`), `runC7aMid` one of the body as signed at §29.15 (last step
`integrateMCc`), and `mid_eq_old` is S6's original proof between them: wherever the old run answered, the §29.15 run
gives the same answer. (Until route R's switch this was `new_eq_old`, with `runC7a` for `runC7aMid`.) The guards show
the switch is not vacuous: on genus-1 inputs outside milestones 3 and 4 the old run refused (`outOfScope`) and today's
run answers; where milestone 3 or 4 answers, both give the same answer (rule 9; item 11: the existing route answers
through a producer).
-/

set_option autoImplicit false

namespace Risch.C7a.SwitchTest

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.GC.C6c

/-- C7a-D3 as signed at §29.7 (v2.1), verbatim: the last step is the genus-0 run. -/
def runC7aOld (inp : AlgInput) : AlgResult2 inp :=
  match Risch.AlgC.M3.integrateM3 inp with
  | .refused _ =>
    match Risch.AlgC.M4.P8.integrateM4 inp with
    | .refused _ => Risch.GC.C6c.integrateMC0 inp
    | r => r
  | r => r

/-- C7a-D3 as signed at §29.15, verbatim: the last step is `integrateMCc` (until route R's switch, ADR 0065 §28.48
step 3). -/
def runC7aMid (inp : AlgInput) : AlgResult2 inp :=
  match Risch.AlgC.M3.integrateM3 inp with
  | .refused _ =>
    match Risch.AlgC.M4.P8.integrateM4 inp with
    | .refused _ => Risch.GC.C6c7.integrateMCc inp
    | r => r
  | r => r

/-- The §29.15 switch changes no answer the old run gave (C6c-7's S6, original proof, between the two bodies). -/
theorem mid_eq_old (inp : AlgInput) (h : ∀ why, runC7aOld inp ≠ .refused why) : runC7aMid inp = runC7aOld inp := by
  unfold runC7aMid
  unfold runC7aOld at h ⊢
  rcases e3 : Risch.AlgC.M3.integrateM3 inp with a | _ | w <;> simp only [e3] at h ⊢
  rcases e4 : Risch.AlgC.M4.P8.integrateM4 inp with a | _ | w' <;> simp only [e4] at h ⊢
  unfold Risch.GC.C6c7.integrateMCc
  have hg : genusMC inp = 0 := by
    by_contra hg
    have hv : ¬ inp.C.Valid = false := fun hv => h .invalidCurve (by unfold integrateMC0; rw [if_pos hv])
    have hd : ¬ inp.den = 0 := fun hd => h .zeroDenominator (by unfold integrateMC0; rw [if_neg hv, if_pos hd])
    apply h .outOfScope
    unfold integrateMC0
    rw [if_neg hv, if_neg hd]
    unfold genusMC at hg
    split
    · rename_i B mc Bi mci δ hacc
      simp only [hacc] at hg
      rw [if_neg]
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      exact fun _ => hg
    · rfl
  rw [if_pos hg]

/-! ## Probes (the inputs of `Test/Adr65C6c7.lean`) -/

local notation "X" => Risch.GC.pX

def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral _ => "integral"
  | .notElementary => "notElementary"
  | .refused w => s!"refused {repr w}"

/-- `y³ − y − x² = 0`: genus 1, outside milestone 2's class, K1 and class P. -/
def Cb : Curve := ⟨3, [-(X ^ 2), -1, 0]⟩
/-- `y² = x³ + 1` (K1, genus 1). -/
def Ce : Curve := ⟨2, [-(X ^ 3) - 1, 0]⟩
/-- `y³ + x·y + x³ + 1 = 0` (class P, not K1, genus 1). -/
def Cp : Curve := ⟨3, [X ^ 3 + 1, X, 0]⟩
/-- `y² = x² + 1` (genus 0). -/
def Cy : Curve := ⟨2, [-(X ^ 2) - 1, 0]⟩

def Ib1 : AlgInput := ⟨Cb, [8 * X, 18 * X ^ 3, -12 * X], 27 * X ^ 4 - 4⟩   -- y′ (integral)
def Ib2 : AlgInput := ⟨Cb, [4, 9 * X ^ 2, -6], 27 * X ^ 4 - 4⟩              -- dx/(3y² − 1), first kind
def Ie : AlgInput := ⟨Ce, [0, 1], X⟩                                        -- milestone 3
def Ip1 : AlgInput := ⟨Cp, [1, 0, 0], X⟩                                    -- milestone 4
def Iy : AlgInput := ⟨Cy, [1], 1⟩                                           -- genus 0, `dx/y`

-- the gain: the old run refused these (genus 1, outside the milestones), the new one decides them
#guard tag (runC7aOld Ib1) == "refused Risch.AlgC.AlgRefuse.outOfScope"
#guard tag (runC7aOld Ib2) == "refused Risch.AlgC.AlgRefuse.outOfScope"
#guard tag (runC7a Ib1) == "integral"
#guard tag (runC7a Ib2) == "notElementary"
-- conservativity: milestone 3, milestone 4, and genus 0 answer as before
#guard tag (runC7a Ie) == tag (runC7aOld Ie) && tag (runC7a Ie) != "refused Risch.AlgC.AlgRefuse.outOfScope"
#guard tag (runC7a Ip1) == tag (runC7aOld Ip1) && tag (runC7a Ip1) != "refused Risch.AlgC.AlgRefuse.outOfScope"
#guard tag (runC7a Iy) == tag (runC7aOld Iy) && tag (runC7a Iy) == "integral"
-- refusals off class C are kept: `y² + x²` is `Valid` but not absolutely irreducible
#guard tag (runC7a ⟨⟨2, [X ^ 2, 0]⟩, [1], X⟩) == "refused Risch.AlgC.AlgRefuse.outOfScope"

end Risch.C7a.SwitchTest
