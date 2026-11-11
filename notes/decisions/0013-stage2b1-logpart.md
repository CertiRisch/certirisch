# ADR 0013: stage 2b-1, log-part certificates over `ℚ` on `y² = P`

Status: **Signed off (lead, 2026-11-10) as draft v2 at `c2bbf73`, with the targeted
re-review's V1, V2, V3 and V5** (`notes/reviews/2026-11-10-adr13v2.md`): the statement-level
controls reworded, two guards added (Appendix B), and ADR 0010's F3 cited. No definition or
statement changed after `c2bbf73` (Appendix A identical). **Built: S1–S3 done, G1–G10 proved**
(build log below); the producer's tests run by hand before front-end merges.
**Amendment F5-gen (signed off by the lead and built, 2026-11-10):** F5's `integralLog` and
`notElementaryLog` clauses begin with `inp.src.hasGen = false ∧`, as E7's; G3's statement unchanged
(section "Amendment F5-gen" below).
(Draft v2 followed the independent review, `notes/reviews/2026-11-10-adr13.md`, and the lead's
answer to question 4; v1 was `a0d012f`.)
Follows `notes/research/v2-stage2b-scope.md` (cited **2b-note**) and the lead's decisions on it
(2026-11-10):
1. 2b-1 first, the Pell cases included if they fit;
2. number-field constants through ADR 0012's parametric tower (`LvlK K`), not a separate design:
   this stage's curve code takes `ℚ` as ADR 0011 does, and moves to `LvlK K` with that refactor;
3. 2b-3 (torsion by reduction) after 2b-2;
4. Nagell–Lutz not pursued.

**v2 changes** (the lead's resolutions of the review, 2026-11-10):
- **R1:** a second answer, `notElementaryLog` (F3–F6, G7, G8): a log certificate plus a stage-2a
  inconsistency vector on the remainder proves the source not elementary. Its meaning reads both
  certificates through the realization. The torsion theorem (2b-3) is needed only for residue
  divisors of **infinite order**: Summary, Context, Scope, corpus section and the 2b-note fixed.
- **R2:** the reach is 74 `integral` answers (147 with stage 2a's 73), plus 2 `notElementaryLog`.
  The producer was run on all 202 stage-2a refusals; S3's runner does the same; new stop trigger T6.
- **R3:** the review's 17 probes in Appendix B (and S1's tests); the review's mutants R1, R2, R4
  and R8 in the mutation table; 7 mutants of the new code (N1–N7).
- **R4:** decision 6 reworded; T4 lists its checks.
- **Question 4 (lead, after v2):** `integralLog`'s meaning is now G1's identity on the source,
  the certificate's antiderivative read through the realization (F5, **G9**), with
  `HasElementaryIntegral` as the corollary (G2, **G10**), as ADR 0012's E9. A follow-up records
  the same change for ADR 0011's `integral` ("Follow-ups").
- **R5, R6:** the Pell wording (one step is a property of these entries); the failure-site row
  "a refusal reported for the wrong reason"; the Summary says which refusals the log certificate is
  tried on. The multi-step Pell probe (q6) is kept, and the prototype's self-test has it too.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

- **What it adds.** Answers for integrands `A + B·y` on `y² = P` (ADR 0011's class: `P ∈ ℚ[x]`
  squarefree, `deg ≥ 3`) whose odd part has residues, when the log part has coefficients in `ℚ`:
  - `integralLog`, from a Liouville form of the odd part;
  - `notElementaryLog` (v2), from a log part whose remainder is residue-free and refuted by stage
    2a's inconsistency vector (the residue divisor is torsion, but the remainder is not elementary).

  Stage 2a refuses these today, at a finite place or at infinity. The log certificate is tried on
  **every** stage-2a refusal (`noCertificate`, `linRejected` and the others too: sound, since the
  checks are the same). Stage 2a's answers are unchanged (G4).
- **The certificate:** a Liouville form of the odd part over `ℚ`,
  `B·y = (w·y)′ + Σⱼ cⱼ·((log uⱼ)′ − (log σuⱼ)′)`, with `uⱼ = aⱼ + bⱼ·y`, `σ : y ↦ −y` and
  `cⱼ ∈ ℚ`. The run checks it as one identity in `ℚ(x)` (`checkLog`):
  `B = w′ + w·P′/(2P) + Σⱼ cⱼ·2·(aⱼ(bⱼ′ + bⱼP′/(2P)) − aⱼ′bⱼ)/(aⱼ² − bⱼ²P)`.
- **The second answer.** When the identity fails, the run computes the remainder
  `B − w′ − w·P′/(2P) − Σ c·logOdd` (`remInput`, F6) and asks stage 2a's producer for a certificate
  on it. A fully checked inconsistency vector (H8's checks, `checkRem`) gives `notElementaryLog`.
- **No new theorem.** Soundness of `integralLog` (G2) is H3's derivation, Liouville's converse
  (`hasElementaryIntegral_of_liouville`, constants `cⱼ ∈ ℚ`) and H4. Soundness of
  `notElementaryLog` (G7) is H4, `liouville_anyConstants` (adding the log terms to a Liouville
  form of the source gives one of the remainder) and H8's argument on the remainder.
- **The producer** (untrusted Python, `notes/research/adr13-producer-proto.py`) finds `uⱼ` by
  linear algebra. Write `div(u) = m·E` with `E` the effective divisor of the residues on one
  branch. The conditions are `a + b·v ≡ 0 mod Dᵐ` at the finite poles (`v` the branch of `y`
  there, a polynomial over `ℚ` when the residues are rational) and `a − b·√P` small at one place
  over `∞` (the Pell cases). Then `c = 1/(m·M)`, and stage 2a's producer finds `w` (or the
  inconsistency vector for the remainder).
- **Corpus impact:** 74 of stage 2a's refusals become `integral` (28 with residues at finite
  places, 46 Pell cases), and 2 become `notElementaryLog`, all agreeing with Rubi. With stage
  2a's 73 that is **147 `integral` answers** on `y² = P`, and 412 `notElementary`.
- **Plan.** S1–S3, 900–2,400 Lean lines, timebox caps summing to 8 working days; stop triggers T0–T6.

## Amendment F5-gen (signed off 2026-11-10; built)

**The gap** (found by the ADR 0015 review, `notes/reviews/2026-11-10-adr15.md`, finding M-1's
"A related pre-existing gap"; relayed by the lead, 2026-11-10). F5 as built
(`Risch/Hyp/LogCert.lean:145–158`) reads the source through `srcVal`, which evaluates generators
as `0` (`inp.src.eval … (fun _ => 0)`). Its `integralLog` and `notElementaryLog` clauses have no
"no generator" conjunct. ADR 0012's E9 has one (its review H-1), and F3's L-3 added one to E7
(stage 2a's `integral` and `notElementary`, `Risch/Hyp/Defs.lean:247–249`). Without it, a run that
accepted a source with generators would still satisfy G3 in every realization: the conjuncts
about `srcVal` cannot see a generator read as `0`. The run itself is fine: `checkSrcH` refuses
any source with a generator (`toH` maps `.gen _` to `none`), so the conjunct is always provable
(`checkSrcH_hasGen`, `Risch/Hyp/Sound.lean:132`). The gap is in the statement, which is weaker
than the run.

**The change (definition F5 only).** Both clauses gain `inp.src.hasGen = false ∧`, exactly as
E7's:

```lean
def HypBResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.Holds R
  | .integralLog c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R
  | .notElementaryLog c c₂ .. =>
      inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True
```

- **No statement text changes.** G3 (`rischHypB_sound`) keeps its statement; its meaning gets
  stronger through F5. Its proof gains `checkSrcH_hasGen` in the two branches (3 lines). G1, G2,
  G7–G10 do not mention `HypBResult.Holds` and are untouched. The docstring of F5 says the
  conjunct is there, citing E7 and E9.
- **No new inputs or witnesses** (rule 9c table unchanged); no new definitions; the conjunct is a
  property of the problem data `src`, decided by the run's own check.
- **Trial** (`~/scratch/f5gen/trial.patch`, 2 files, +6/−3, applies cleanly to `d12d294`):
  `lake build Risch` passed; `Test/HypSignedOff.lean`, `Test/HypLogChecks.lean`,
  `Test/HypPath.lean`, `Test/HypChecks.lean`, `Test/HypCorpusLog1.lean` all pass unchanged.

**Statement-level control** (`~/scratch/f5gen/Control.lean`, below; proposed as the permanent test
`Test/HypLogGenControl.lean`). The mutant is `toH` reading `.gen _` as `some ⟨0, 0⟩` instead of
`none`, recursively (`toHg`), so the mutated `checkSrcH` accepts sources with generators:
- `integralLog`: the source `.gen 0` on `y² = x³ + 1` (`A = B = 0`, `w = 0`, no logs). The real
  check refuses it; the mutated one accepts it, and every other check of the branch passes (guards).
- `notElementaryLog`: ADR 0013's example `x/((2 − x)√(x³ + 1))` plus `.gen 0`. The real check
  refuses; the mutated one accepts, and `checkCurve`, `checkRem` pass, `checkLog` fails (guards).
- **Current F5:** both clauses **hold** in every realization for the mutated answers
  (`old_integralLog_holds`; `old_notElementaryLog_holds` from `checkRem_sound` on the honest input,
  its checks by `decide +kernel`). The mutant survives G3.
- **Amended F5:** both clauses are **false** in every realization (`new_*_false`; the conjunct
  fails). Two `Iff.rfl` examples check that these are literally the amended `HypBResult.Holds`.
- **Runs.** On the trial library: compiles; the four theorems depend on `propext`,
  `Classical.choice`, `Quot.sound` only (`Control-trial.log`). On the current library
  (`a30e4c0`, unamended): exactly the two `Iff.rfl` examples fail (`Type mismatch`, lines 85 and 94;
  `Control-main.log`), so the control distinguishes the two definitions.

**Checklist items affected.** 1 (rule 9c): unchanged. 2 (degenerate settings): the control is the
degenerate row "a source that is only a generator" (`.gen 0`, both answers). 7 (failure sites): a
new row, "a source with generators accepted (generators read as `0`)", excluded by
`checkSrcH_hasGen` and F5's conjunct (G3). Rule 14: no answer changes (the run is unchanged).

**Sign-off and build (lead, 2026-11-10).** Signed off: the amended F5, G3's statement unchanged;
yes to the control as a permanent test. Built as one commit: `trial.patch` (F5, G3's proof),
F5's docstring, `Test/HypLogGenControl.lean` (the control below, header reworded, **without**
`old_notElementaryLog_holds`: its `decide +kernel` peaked at 5.5 GB, over the ~5 GB line for the
parallel test phase; it stays in the recorded run `~/scratch/f5gen/Control-trial.log`; moving it to
`Test/Kernel/` would need a `run_tests.py` entry, a trust-base change; the permanent file: 2.06 s,
3.47 GB, and on the unamended library its two `Iff.rfl` examples fail), the
failure-site row (item 7), and lemma-map row RISCH-130 (ADR 0013 had no lemma-map row; this one
names G3 and records the amendment). The ADR 0015 review is `notes/reviews/2026-11-10-adr15.md`.
The lead's decisions (2026-11-10): the trimmed control stays as the permanent file (no
`Test/Kernel/` move); ADR 0013's other lemma-map rows (G1, G2, G4–G10) belong to ADR 0012's
recorded F2 sweep, not to this amendment.

<details><summary>The control (`~/scratch/f5gen/Control.lean`, verbatim)</summary>

```lean
import Risch

/-! # ADR 0013 amendment F5-gen: statement-level control (run on the trial library)

The mutant: `toH` reads a generator `.gen _` as `0` (`some ⟨0, 0⟩`) instead of refusing it
(`none`), recursively (`toHg`), so the mutated source check `checkSrcHg` accepts sources with
generators. `srcVal` reads generators as `0` too, so F5's current clauses cannot see the mutant:
on the mutated run's answers they **hold** in every realization (`old_*_holds`). The amended
clauses (`inp.src.hasGen = false ∧ …`) are **false** in every realization (`new_*_false`).
`clause_*` check that the amended clauses are literally F5's (`Iff.rfl` against the trial's
`HypBResult.Holds`). -/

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

/-- The amended clauses are F5's (the trial library). -/
example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (h) :
    HypBResult.Holds R (.integralLog c h) ↔
      (inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R) := Iff.rfl

example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (c₂ : HypCert) (h hl) :
    HypBResult.Holds R (.notElementaryLog c c₂ h hl) ↔
      (inp.src.hasGen = false ∧
        (R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
        R.ev (remInput inp c).B * R.y =
          (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
        ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
        ¬ HasElementaryIntegralAnyConstants L R.srcVal)) := Iff.rfl

/-- F5's current `integralLog` clause holds for the mutated run's answer, in every realization. -/
theorem old_integralLog_holds (R : HypRealization Ig C L) :
    R.srcVal = R.ev Ig.A + (R.ev cg.w * R.y)′ + cg.logVal R := by
  change (0 : L) = R.ev 0 + (R.ev 0 * R.y)′ + ([] : List L).sum
  simp

/-- The amended clause is false, in every realization. -/
theorem new_integralLog_false (R : HypRealization Ig C L) :
    ¬ (Ig.src.hasGen = false ∧ R.srcVal = R.ev Ig.A + (R.ev cg.w * R.y)′ + cg.logVal R) :=
  fun h => absurd h.1 (by decide)

/-- `inpS`'s realization from one of `Ig2` (the same curve). -/
def toS (R : HypRealization Ig2 C L) : HypRealization inpS C L :=
  ⟨R.ev, R.y, R.x_deriv, (R.rad : R.y ^ 2 = R.ev P3), R.const, R.constants, R.gen⟩

lemma srcVal_Ig2 (R : HypRealization Ig2 C L) : R.srcVal = (toS R).srcVal := by
  change _ + 0 = _; rw [add_zero]; rfl

/-- F5's current `notElementaryLog` clause holds for the mutated run's answer, in every
realization: it is `checkRem_sound` on the honest `inpS` (the checks by `decide +kernel`), since
the generator reads as `0`. -/
theorem old_notElementaryLog_holds (R : HypRealization Ig2 C L) :
    R.srcVal = R.ev Ig2.A + R.ev (remInput Ig2 cS).B * R.y + (R.ev cS.w * R.y)′ + cS.logVal R ∧
      R.ev (remInput Ig2 cS).B * R.y =
        (R.ev remS.h * R.y)′ + R.ev (crOf (remInput Ig2 cS) remS) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput Ig2 cS) remS) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  have h : (checkCurve inpS cS.toCert && checkSrcH inpS && checkRem inpS cS remS) = true := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := checkRem_sound h (lam := [1]) rfl (toS R)
  rw [srcVal_Ig2]
  exact ⟨h1, h2, h3, h4⟩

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
#print axioms Risch.Hyp.F5Gen.old_notElementaryLog_holds
#print axioms Risch.Hyp.F5Gen.new_notElementaryLog_false
```

</details>

<details><summary>The trial patch (`~/scratch/f5gen/trial.patch`, verbatim)</summary>

```diff
diff --git a/Risch/Hyp/LogCert.lean b/Risch/Hyp/LogCert.lean
index 90d6162..bca0e32 100644
--- a/Risch/Hyp/LogCert.lean
+++ b/Risch/Hyp/LogCert.lean
@@ -144,8 +144,10 @@ its E9):
 Refusals claim nothing. -/
 def HypBResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
   | .stage2a r => r.Holds R
-  | .integralLog c .. => R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R
+  | .integralLog c .. =>
+      inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R
   | .notElementaryLog c c₂ .. =>
+      inp.src.hasGen = false ∧
       R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
       R.ev (remInput inp c).B * R.y =
         (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
diff --git a/Risch/Hyp/LogSound.lean b/Risch/Hyp/LogSound.lean
index 741aab3..5efc67b 100644
--- a/Risch/Hyp/LogSound.lean
+++ b/Risch/Hyp/LogSound.lean
@@ -121,12 +121,13 @@ theorem rischHypB_sound (prodA : HypInput → Option HypCert)
       split
       · split
         · split
-          · exact checkLog_srcVal (by simp_all) R
+          · exact ⟨checkSrcH_hasGen (by simp_all), checkLog_srcVal (by simp_all) R⟩
           · split
             · next c₂ _ =>
               split
               · split
-                · next lam hc' => exact checkRem_sound (by simp_all) hc' R
+                · next lam hc' =>
+                  exact ⟨checkSrcH_hasGen (by simp_all), checkRem_sound (by simp_all) hc' R⟩
                 · trivial
               · trivial
             · trivial
```

</details>

## Build log (S1–S3, 2026-11-10)

- **S1** (`986fdfd`): F1–F6 verbatim in `Risch/Hyp/LogCert.lean`; G1, G2, G9 proved (with the
  per-term identity `HypRealization.logDeriv_pair` and the norm lemma `norm_ev_ne_zero`).
  Appendix B as `Test/HypLogChecks.lean` (65 guards; 3.16 s, 3.37 GB); G1–G10 restated verbatim
  in `Test/HypSignedOff.lean` (2.05 s, 3.37 GB). About 280 lines.
- **S2** (`e242550`): G3–G8, G10 in `Risch/Hyp/LogSound.lean`; G7 by H8's chain on the remainder
  (`not_anyConstants_cr`; a realization of the input is one of the remainder, `toRem`). About
  230 lines. No statement changed; T2 did not fire.
- **S3**: `scripts/hyp_log_producer.py` (the prototype; `--selftest`: 8 honest cases with two
  forgeries each rejected, both special entries `notElementary`, 2 negative controls; run by hand
  before front-end merges). `scripts/run_hypcorpus.py` tries it on **every** stage-2a refusal
  (202): **74 `integralLog`, 2 `notElementaryLog`, 0 differences from Rubi**; T6 met. The 126
  others are refused for irrational residues (60 Rubi elementary, 66 special). Stage 2a's
  generated tests are byte-identical. `Test/HypCorpusLog1.lean`: 76 guards, 8.76 s, 3.40 GB.
  README section added. Runner: 326 s.
- **Total:** about 510 Lean lines (estimate 900–2,400), about one day (cap 8). ADR 0012's S1
  (`LvlK`) merged during S3; the rebase needed no change (T4: R1 holds, the test files are
  within the caps, no signed-off statement text in `Test/HypSignedOff.lean` changed).
- Axiom audit: passed; import and lemma-map checks passed.

## Context

- **Stage 2a** (ADR 0011, built) answers `integral` or `notElementary` when the odd part `B·y` has
  no residues. It refuses the rest with `hermiteRejected` (a finite residue) or
  `residueAtInfinity`. On Rubi's algebraic files those refusals are 202 entries; Rubi integrates
  134 of them elementarily (2b-note §1).
- **The residue triage** (untrusted). The 2b-note's labels by residue field, corrected by the
  review (R2: two entries with poles over `x² + 2` have residues `±1`) and by the producer's run on
  all 202:

  | residues | Rubi elementary | Rubi special |
  |---|---|---|
  | ℚ | **74** | **2** |
  | irrational (quadratic, larger, unclassified; the producer's classification) | 60 | 66 |

  This stage targets the first row. The irrational row waits for ADR 0012's constants
  (`LvlK K`). The 2 special entries with rational residues have a **torsion** residue divisor
  (a `u` with norm `(x − 2)⁶/36`; the producer reports `m = 3` and the review `m = 6`, counting
  the divisor differently, and the two `u` differ by `σ` and a sign), and the remainder is `∓(1/3)·dx/y`, which stage 2a refutes: they are `notElementaryLog`
  here. **The torsion theorem (2b-3) is needed only for residue divisors of infinite order**; how
  many of the 66 irrational special entries have one is not known yet (it needs 2b-2's constants
  to test).
- **Why there is no theorem.** An elementary integral given as a Liouville form is its own proof:
  `hasElementaryIntegral_of_liouville` (`Risch/Monomial/Converse.lean`) turns a Liouville form in
  `L` with constant coefficients into `HasElementaryIntegral L`. The certificate is that form for
  the odd part, and ADR 0011's H4 adds the even part. For `notElementaryLog`, a Liouville form of
  the source minus the certified log terms is one of the remainder, which H8 excludes. The divisor
  theory of Trager Ch. 5–6 (which `uⱼ`, and why they exist) is only in the producer.
- **Reuse:**
  - ADR 0011: `HypInput`, `checkCurve`, `checkSrcH`, `crOf`, `checkInf`, `checkLin`, `toH`,
    realizations, H3 (the derivation, `y′ = (P′/(2P))·y`), H4 (`hasElementaryIntegral_odd_iff`),
    H8 (`rischHyp_sound` and its lemmas `sub_deriv_eq_cr`, `residueFree_algebraic`,
    `antideriv_poly_bound`, `checkLin_incons_sound`), H10 (`exists_hypRealization`), the producer
    and front end (`scripts/hyp_frontend.py`).
  - v1: `hasElementaryIntegral_of_liouville`, `liouville_anyConstants`, `Differential.logDeriv`.

## Scope

- **In:** ADR 0011's class (`y² = P`, `P ∈ ℚ[x]` squarefree, `deg P ≥ 3`, the source in `x`,
  `y`), stage 2a's refusals, and odd parts with a log part with coefficients in `ℚ` and arguments
  in `ℚ(x)(y)`: `integral` when the log part is the whole odd part up to a derivative,
  `notElementary` when the rest is residue-free and not elementary.
- **Out:**
  - irrational residues (ADR 0012's constants first, decision 2);
  - `notElementary` when a residue divisor has infinite order (2b-3's torsion theorem);
  - genus 0 (ADRs 0009/0010).
- **Out (not attempted):** a Lean-executable producer, as in ADR 0011.

## Decisions proposed

1. **Keep stage 2a; add a second run around it** (`rischHypB`, F4). Stage 2a runs first, and its
   answers are returned unchanged (G4). The log certificate is tried on all its refusals, whatever
   the reason (R6): on a refusal for `noCertificate`, `linRejected` or `notCurve` it is still sound,
   since every check it needs is its own. Signed-off definitions (E1–E7) are not touched.
2. **Certify the odd part only, with paired logs.** Each log term is `c·(log u − log σu)`: its
   even part cancels, so the odd part's identity is the whole check (in `ℚ(x)`, one `decide`).
   The even part comes from H4. Writing `log(u/σu)` as two logs keeps `u` in `ℚ(x)(y)` without an
   inverse.
3. **No norm check.** If `a² − b²P = 0` then `a = b = 0` (`P` is not a square, H1). Then
   `logOdd = 0` (division by zero in a field) and `log 0 − log 0 = 0` in `L` (`logDeriv 0 = 0`).
   The term is inert on both sides (in the remainder too); tests keep this.
4. **Witnesses only (rule 9c).** The certificate is `s, t, w` and the log terms; the identity and
   the remainder are computed by the run from the stored `B` and `P`. The remainder's certificate
   `c₂` is a witness for a sub-problem the run computed (`remInput inp c`), asked of stage 2a's
   producer, never supplied with its problem.
5. **Refusals claim nothing** (as ADR 0011's): `refused why whyLog` carries stage 2a's reason and
   the log check's (`noCertificate`, `notCurve`, `sourceMismatch`, `identityFails`).
   `identityFails` now means: the identity fails and no checked inconsistency vector for the
   remainder was produced.
6. **Moving to `LvlK K`** (R4). The definitions use `Lvl 0` exactly as ADR 0011's. With ADR 0012's
   refactor F1–F6 are unchanged (`Lvl 0 = LvlK ℚ 0` by `rfl`, its R1), and this ADR rebases onto
   it (T4). `c : K` (log coefficients in a number field) is a later ADR's definition change, with
   its own sign-off: it needs `HypInput` over `LvlK K 0`, realizations with an embedding of `K`,
   and a lemma that `c ∈ K` is a constant in `L` (`derivation_ratCast` no longer suffices).
7. **Meanings read the certificates** (v2: R1 and question 4; ADR 0012 review H-1 and its E9).
   - `integralLog c`: the source is `ev A + (ev w·y)′ + logVal`, the certificate's antiderivative
     of the odd part differentiated in the realization (G9). `HasElementaryIntegral L srcVal` is a
     corollary (G2; G10 for the run), through H4 for the even part.
   - `notElementaryLog c c₂` carries both certificates, `c` (the log part) and `c₂` (stage 2a's,
     on the remainder): the decomposition of the source, the remainder's Hermite split, the
     remainder's non-elementarity, and the source's (G7).

   Each conjunct is tied to stored data, so a run that skips a check makes the statement false,
   not only a guard. `integralLog` is tried first; by G8 the two never both pass.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| F1 | `LogTerm`, `HypLogCert`, `HypLogCert.toCert` | a log term `c·(log u − log σu)`; the certificate `s, t, w, logs`; its curve part as a stage-2a certificate | the certificate language (rule 9c) |
| F2 | `logOdd`, `checkLog` | the odd part of a paired log, divided by `y`; the identity `B = w′ + w·P′/(2P) + Σ c·logOdd` | the checker |
| F3 | `HypLogRefuse`, `HypBResult` | the answer: stage 2a's, `integralLog`, `notElementaryLog` (v2), or `refused` with both reasons | the answer type of a headline |
| F4 | `rischHypB` | stage 2a, then the log certificate on its refusals: the identity, else stage 2a's producer on the remainder | the headlines are about it |
| F5 | `HypLogCert.logVal`, `HypBResult.Holds` | the log part's value in a realization; stage 2a's meaning; `integralLog` ⇒ `srcVal = ev A + (ev w·y)′ + logVal` (question 4); `notElementaryLog` ⇒ the four conjuncts (decision 7); refusals claim nothing | the meaning of answers |
| F6 | `remInput`, `checkRem` (v2) | the remainder as a stage-2a problem (same `P`, `src`, `A`; `B` minus the certified parts); stage 2a's checks on it, without the source check | the checker; a computed sub-problem (rule 9c) |

**Sanity tests** (Appendix B, 65 `#guard`s, all pass):
- `logOdd` on `(log(y − 1) − log(−y − 1))` over `y² = x³ + 1` is `3/(xP)`.
- On the Pell unit `x² + y` over `y² = x⁴ + 1` it is `4x/P`.
- On `a = b = 0` it is `0`.
- The remainder of `x/((2 − x)√(x³+1))` after the producer's log term is `−1/(3P)`; for the mirror
  entry `1/(3P)`.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| G1 | `checkLog_liouville` | with a checked curve and identity, in every realization `B·y = (w·y)′ + logVal` |
| G2 | `checkLog_sound` | a checked curve, source and identity give `HasElementaryIntegral L srcVal` |
| G3 | `rischHypB_sound` | every answer of `rischHypB` holds in every realization, for every pair of producers |
| G4 | `rischHypB_stage2a` | when stage 2a answers, `rischHypB` returns that answer |
| G5 | `rischHypB_refused_iff` | each refusal reason occurs exactly when the checks fail in order (`identityFails`: also no checked remainder refutation) |
| G6 | `checkLog_consistent` | a checked log certificate and a fully checked stage-2a inconsistency vector never coexist |
| G7 | `checkRem_sound` (v2) | a checked curve, source and remainder refutation give `notElementaryLog`'s four conjuncts |
| G8 | `checkRem_consistent` (v2) | a checked `notElementaryLog` pair never coexists with a checked log certificate or a fully checked stage-2a solution |
| G9 | `checkLog_srcVal` (v2, question 4) | a checked curve, source and identity give `srcVal = ev A + (ev w·y)′ + logVal` in every realization: `integralLog`'s meaning |
| G10 | `rischHypB_integralLog_elementary` (v2, question 4) | an `integralLog` answer gives `HasElementaryIntegral L srcVal` (the corollary, for the run) |

Non-vacuity is ADR 0011's H10 (the same realizations).

**Proof sketches** (*our reading*):
- **G1** (S1). H3 gives `(ev g)′ = ev(g′)` and `y′ = ev(P′/(2P))·y`. For `u = ev a + ev b·y`:
  - if `u ≠ 0`, then `σu = ev a − ev b·y ≠ 0` (H1: `N(u) ≠ 0`), and
    `(log u)′ − (log σu)′ = (u′σu − σu′u)/(uσu)`. Its numerator is `2·(a(b′ + bP′/(2P)) − a′b)·y` and its denominator is
    `ev(a² − b²P)`, so the difference is `ev(logOdd)·y`;
  - if `u = 0`, both sides are 0.

  Sum, and use `checkLog`'s identity, mapped by `ev`, times `y`.
- **G2** (S1). G1 is a Liouville form in `L`: constants `(c : L)` (rational, so `′ = 0`;
  `derivation_ratCast`), logs `u` and `σu` (coefficients `c` and `−c`), and `v = ev w·y`.
  `hasElementaryIntegral_of_liouville` gives `HasElementaryIntegral L (ev B·y)`. H4 (with the
  curve check) adds `ev A`, and `srcVal_eq` (ADR 0011 S4, from `checkSrcH`) rewrites the source.
- **G3** (S2). Cases on the answer: `stage2a r` is H8; `integralLog` is G9; `notElementaryLog` is
  G7; refusals are `True`.
- **G9** (S1). `srcVal_eq` (`checkCurve`, `checkSrcH`) gives `srcVal = ev A + ev B·y`; G1 rewrites
  `ev B·y`.
- **G10** (S2). The answer's proof field `h`, then G2.
- **G4, G5** (S2): by the definition.
- **G6** (S2). Take a realization over `AlgebraicClosure ℚ` (H10, with `checkCurve` from either
  certificate: `checkCurve` reads only `P`, `s`, `t`). G2 gives `HasElementaryIntegral` of the
  source, hence the any-constants version. H8 on the incons certificate gives its negation, a
  contradiction. (ADR 0011's `checkLin_consistent` pattern.)
- **G7** (S2; 150–400 lines). Conjunct 1: `srcVal_eq`, `remInput`'s definition, G1's per-term
  identity (`logOdd` ↦ the log difference) and `deriv_mul_y`, for any log certificate.
  Conjunct 2: `sub_deriv_eq_cr` for the remainder (its curve check is `checkRem`'s; `P` is the
  same, so `R` serves as is). Conjunct 3: H8's notElementary branch on `crOf (remInput inp c) c₂`
  (`residueFree_algebraic`, `antideriv_poly_bound`, `checkLin_incons_sound`), with
  `hasElementaryIntegralAnyConstants_sub_deriv` for `c₂.h`. Conjunct 4: if the source had an
  elementary integral (any constants), H4 gives one of `B·y`; `liouville_anyConstants` gives a
  Liouville form; subtracting `(w·y)′` and the log terms (`HasLF.add`, `HasLF.const_mul` with
  `c′ = 0`) gives one of the remainder; then conjunct 2 and `sub_deriv` give one of `c_r/y`,
  contradicting conjunct 3.
- **G8** (S2). A realization over `AlgebraicClosure ℚ` (H10); G7's conjunct 4 against G2 (for a
  log certificate) or H8′ `rischHyp_hasElementaryIntegral`, or (as built) `stage2a_integral_sound` (for a stage-2a solution; after F3, H8 states the identity, F3 review N-1).

## Corpus impact

Source: Rubi's 40 algebraic files (`sources/rubi-algebraic/`). The producer is the prototype
`notes/research/adr13-producer-proto.py`, run with `--all` on **every** stage-2a refusal in
`corpus/hyp_results.json` (202 entries; 8 workers, 240 s per entry; R2), with no triage selection.
Untrusted; self-test: 7 honest cases (one a multi-step Pell unit), the 2 special entries as
`notElementary`, and 1 negative control (irrational residues), 0 failures.

| class (stage 2a's 202 refusals) | entries | prototype answers |
|---|---|---|
| rational residues at finite places, Rubi elementary | 28 | **28 `integral`** (the general path: Hermite, then `a + b·v ≡ 0 mod Dᵐ`; includes 1.3.2 lines 424–425, missed by v1's selection) |
| rational residues at infinity only (Pell), Rubi elementary | 46 | **46 `integral`** (the Pell path: the unit from the continued fraction of `√P`) |
| rational residues at finite places, Rubi special (`x/((2 − x)√(x³ + 1))`, `x/((x + 2)√(1 − x³))`) | 2 | **2 `notElementary`**: `u` exists (`m = 3`; `div u` torsion); the remainder is `∓(1/3)·dx/y`, which stage 2a refutes (`incons [1]`) |
| irrational residues, Rubi elementary (52 finite, 8 Pell with non-square `lc`) | 60 | 0 (refused: irrational residue) |
| irrational residues, Rubi special | 66 | 0 (refused: irrational residue) |

- **74 new `integral` answers and 2 new `notElementary` answers**, every one agreeing with Rubi
  (rule 14: 0 differences; T3). No Rubi-special entry gets `integral`, and no Rubi-elementary entry
  gets `notElementary`. The 76 are refusals in `corpus/HYP_RESULTS.md` today (148 at finite places
  and 54 at infinity). With stage 2a's answers that makes **147 `integral`** and **412
  `notElementary`** answers on `y² = P`. Flips: refusal → answer only; no `integral` ↔
  `notElementary` flip.
- **Not reached:** the 60 Rubi-elementary and 66 special entries with irrational residues (ADR
  0012's constants; then, for the special ones whose residue divisor has infinite order, 2b-3's
  torsion theorem).
- **The 54 Pell cases** (the lead's decision 1) are the 46 rational ones here plus 8 with a
  non-square leading coefficient. Those 8 have residue `±resInfQ/√lc`, which is irrational, so no
  ℚ-certificate exists (residues of a ℚ-certificate are `Σ c·ord`, rational); they need `ℚ(√lc)`.
- **Pell units** (R5). All 46 corpus units come from one continued-fraction step (`P = Q² + k`,
  `u = Q + y`, `b = 1`): a property of these entries, not of the method. The producer's `pell()`
  runs up to 300 steps; the review found 19 multi-step units among small quartics (e.g.
  `y² = x⁴ + x`, `u = 2x³ + 1 + 2x·y`), and `checkLog` is one identity for any `u`. Probe (q6) and
  the self-test keep a multi-step case.

## What changes for users

- A new entry point, `rischHypB`, wraps `rischHyp`: same answers where stage 2a answers,
  `integralLog` on 74 more Rubi entries and `notElementaryLog` on 2. The antiderivative is
  `w·y + Σ c·log(u/σu)` for the odd part. A `notElementaryLog` answer shows the decomposition:
  the source is an elementary part plus a remainder `c_r/y` (up to a derivative) that has no
  elementary integral.
- `rischHyp` and its signed-off statements are unchanged.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | uncertainty |
|---|---|---|---|---|
| **S0** | this draft; checklist; review; targeted re-review of `notElementaryLog`; **sign-off** | ~450 (draft + tests, done) | — | low |
| **S1** | F1–F6 verbatim in `Risch/Hyp/LogCert.lean`; G1, G2; Appendix B (with the review's probes) as `Test/HypLogChecks.lean`; the statements in `Test/HypSignedOff.lean` | 400–1,000 | **3 days** | low |
| **S2** | G3–G8 (G7: H8's argument on the remainder, 150–400 lines) | 300–800 | **2 days** | low |
| **S3** | the producer (`scripts/hyp_log_producer.py`, from the prototype); the corpus runner (`run_hypcorpus.py` extended: stage 2a, then the log certificate **on every stage-2a refusal**); `Test/HypCorpusLog*.lean` (76 guards; time and peak memory measured); README; build log | 200–600 (+ Python 400–800) | **3 days** | low–medium |

- **Total Lean: 900–2,400 lines; caps sum to 8 working days.** On the calibration of ADRs 0009–0011,
  reuse-heavy work with no new theorem comes in under its estimate.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (sign-off areas).** Anything under `Risch/DifferentialAlgebra/`, a `Differential`
    instance, or a change to ADR 0011's E1–E7 or H1–H12: stop and report.
  - **T2 (a false statement).** If any of G1–G10 turns out false as stated, stop and report the
    counterexample before changing it.
  - **T3 (rule 14).** Stop on any `integralLog` for an entry whose Rubi answer is a special
    function, any `notElementaryLog` for a Rubi-elementary entry, or any other difference from
    Rubi.
  - **T4 (scope; ADR 0012).** Irrational residues, number-field constants, `notElementary` from
    a divisor of infinite order: refuse, never extend this ADR. If ADR 0012's `LvlK K` lands
    during S1–S3, rebase onto it and check (R4):
    - ADR 0012's R1 (`LvlK ℚ 0 = Lvl 0` by `rfl`) still holds;
    - this ADR's test files stay within ADR 0012's +25% time gate and the 6,144 MB cap;
    - no signed-off statement text in `Test/HypSignedOff.lean` changes (both ADRs touch it);
      stop if one does, or if the refactor changes `Lvl 0`'s meaning under this code.
  - **T5 (memory, time).** Each new test file's time and peak memory before gating, against the
    6,144 MB per-job cap; anything under the gate lock gets `timeout 900`.
  - **T6 (reach; R2).** Stop and report if S3's producer, on all stage-2a refusals, gives fewer
    than the prototype's 74 `integral` and 2 `notElementaryLog` answers.

## Questions for the lead

1. **The entry point.** A separate `rischHypB` wrapping `rischHyp` (proposed: no signed-off
   definition changes), or extend `HypResult` with an `integralLog` constructor (one entry point,
   but a change to signed-off E4/E5 and H8/H9)?
2. **The Pell path in Lean.** Its certificate is the same as the general path's (one log term).
   Should `checkLog` stay one identity (proposed), or get a separate, cheaper Pell check
   (`a² − b²P` constant)? The identity already covers it.
3. **Producer tests.** The producer joins `scripts/`. Its tests run by hand before front-end merges,
   as ADR 0011's (your rule of 2026-11-10)?

**The lead's answers (2026-11-10):**
1. A separate `rischHypB`, as proposed: no signed-off definition changes.
2. One identity check (`checkLog`) for every certificate, Pell units included: a cheaper second
   check would only add code to trust.
3. Yes: the producer's tests run by hand before front-end merges, as for ADR 0011.

**New in v2:**

4. **`integralLog`'s meaning.** It is `HasElementaryIntegral L srcVal`, as v1. It is not vacuous
   here (stage 2a and `notElementaryLog` give non-elementary integrands on the same curves), but it
   does not read the certificate, while `notElementaryLog`'s does (decision 7). Should it also state
   G1's identity, `srcVal = ev A + (w·y)′ + logVal` (proposed: no, G1 and G2 already state it; the
   change is one conjunct if you want the two answers alike)?

**The lead's answer to question 4 (2026-11-10):** yes. `integralLog`'s meaning states G1's identity
(the certificate's antiderivative read through the realization), with `HasElementaryIntegral` as a
corollary, symmetric with `notElementaryLog` and consistent with ADR 0012's E9 and ADR 0010's follow-up F3 (`8fa8e7e`, on `main` since `88eb056`). Done in v2
(F5, G9, G10, decision 7), before the targeted re-review.

## Follow-ups

- ~~**Cite the ADR 0015 review**~~ (Amendment F5-gen's source). Done: `notes/reviews/2026-11-10-adr15.md`
  (lead, 2026-11-10).

- **F1 (ADR 0011; recorded 2026-11-10, lead).** Stage 2a's `integral` should state its
  antiderivative too: E7's `Holds (.integral c ..)` is `HasElementaryIntegral L srcVal`; the
  certificate gives the odd part's antiderivative `(h + b)·y` (H8's proof: `ev B·y = ((ev h +
  ev b)·y)′`), so the meaning would be `srcVal = ev A + ((ev c.h + ev b)·y)′`, with
  `HasElementaryIntegral` as a corollary. To be done alongside ADR 0010's follow-up F3 (covering ADR
  0009: strengthening G0/G0.Sub's `integral` to the certificate's identity; recorded at `8fa8e7e`, on `main`
  since `88eb056`), as its own change to a signed-off definition (E7) and statement (H8), with the lead's sign-off; not
  changed here. Recorded in ADR 0011's "Follow-ups" too.

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `P`, `src`, `A`, `B` | `HypInput` | problem data (ADR 0011's; the front end's) | `P′`, `P′/(2P)`; `toH P src` compared with `(A, B)` |
| `s`, `t` | `HypLogCert` (as `toCert`) | witness (Bézout) | checked: `s·P + t·P′ = 1`, both polynomials (`checkCurve`) |
| `w` | `HypLogCert` | witness (the algebraic part `w·y`) | `w′ + w·P′/(2P)`; subtracted in the remainder |
| `logs` (`c`, `a`, `b`) | `HypLogCert` | witness (the log part) | `logOdd P l` for each, the sum, the identity with the stored `B`, and the remainder |
| the remainder `remInput inp c` | the run | **a sub-problem computed by the run** from `inp` and `c` (F6), never supplied | passed to stage 2a's producer |
| `c₂` (`s`, `t`, `h`, `lin`) | `prodA (remInput inp c)` | witness for the computed remainder | stage 2a's checks on it (`checkRem`): curve, `isPoly (crOf …)`, `checkInf`, `checkLin` |
| stage 2a's certificate | `prodA inp` | ADR 0011's | stage 2a's run, unchanged |

No problem data is supplied by a witness. `notElementaryLog` cites the remainder, and its
statement (G7, F5) fixes where it comes from: `remInput inp c`, the stored `B` minus the
certificate's parts. A producer cannot choose another sub-problem: `c₂` is checked against that one
only.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| no log term (`logs = []`) on an input with residues | `identityFails` (the remainder keeps the residue) | two guards (v1; v2's remainder) |
| a zero log term (`a = b = 0`) next to an honest one | still `integralLog`, and still `notElementaryLog` (inert, decision 3) | two guards; probe q4 |
| the zero integrand, `logs = []`, `w = 0` | `integralLog` | guard |
| no log certificate | `refused (stage 2a's reason) noCertificate` | guard |
| a wrong Bézout pair; a non-polynomial `P` with a polynomial Bézout pair (ADR 0011's probe p1); `deg P = 2` | `notCurve` | three guards |
| a stored integrand that is not the source | `sourceMismatch`, before the remainder is computed | two guards |
| an even part (`A = x`) | handled by H4: `integralLog` | guard |
| a valid log certificate where stage 2a answers | stage 2a's answer (G4) | two guards (`integral`, `notElementary`); **KEEP** the `integral` one (kills M9) |
| the remainder's witness a solution `sol 0` for a non-elementary remainder | `identityFails` (`checkLin` rejects) | guard |
| a zero inconsistency vector (`λ = [0]`) | `identityFails` | guard |
| a forged `incons` for an **elementary** remainder (`x²/P`; and `x/√(x⁴+1)`, where `checkLin` has no columns and `λ = [0, 1]` passes it) | `identityFails` (`checkLin`, resp. `checkInf`) | three guards; **KEEP** the `x/√(x⁴+1)` one (kills N3) |
| a forged `incons` on the remainder of an **elementary** source that still has a finite residue (`1/(x√(x³+1))`, no log terms, `λ = [1]`) | `identityFails` (`isPoly`) | guard; **KEEP** (re-review V2: N2 answers a false `notElementaryLog` here) |
| a non-zero `w` (constant; with a pole) moved into the remainder and absorbed by `c₂.h = −w` | `notElementaryLog` | two guards; **KEEP** the pole one (kills N5) |
| an honest identity and a remainder refutation offered together | `integralLog` first; G8 says both cannot pass | guard |
| characteristic `p`; the zero derivation | out, as ADR 0011 (`CharZero C`; `x′ = 1`) | — |
| **outside the call-site shape** (G1, G2, G7 for any `w`, any `logs`, any `c₂`, not only the producer's) | the generality holds (*our reading*): G1 is an identity for any `a, b`; G7's conjunct 1 holds for any `c` by `remInput`'s definition, and conjuncts 2–4 need only `checkRem` | the forgeries above; probes q1–q5 |

### 3. Honest-input controls (every reject exit)

| exit | honest input that is not rejected |
|---|---|
| `notCurve` | `x³+1`, `x⁴+1`, `x⁴−2`, `x⁶+1`, `1 − x³`, `x⁴ + x` with their Bézout pairs pass |
| `sourceMismatch` | every honest source passes `checkSrcH` (including the two special entries) |
| `identityFails` (identity) | five producer certificates and probes q1–q3, q6 pass |
| `identityFails` (remainder) | the two special entries' remainders pass `checkRem` with `incons [1]` (`notElementaryLog`) |
| `noCertificate` | every test with a producer passes it |

### 4. No unstated signatures

Every function has a statement: `logOdd`/`checkLog` (G1, G2), `remInput`/`checkRem` (G7),
`rischHypB` (G3–G5, G10), `HypBResult.Holds` and `logVal` (G3, G1, G7, G9), and the pairings with stage 2a
(G6, G8). `toCert` is used only through `checkCurve` (G2, G6, G7).

### 5. Path coverage

`rischHypB` on its target class (stage 2a's refusals with a rational log part) has the exits
`stage2a _`, `integralLog`, `notElementaryLog`, and `refused _ {noCertificate, notCurve,
sourceMismatch, identityFails}`. Each is reached by a test (Appendix B).

**End-to-end path tests:**
- `∫ dx/(x√(x³+1))`. Stage 2a refuses it (`hermiteRejected`, a residue at `x = 0`; a guard checks
  this). The log certificate `w = 0`, `logs = [⟨1/3, −1, 1⟩]` passes `checkCurve`, `checkSrcH` and
  `checkLog`; the answer is `integralLog`, with the antiderivative `(1/3)·log((y − 1)/(−y − 1))`.
- `∫ x dx/((2 − x)√(x³+1))` (v2). Stage 2a refuses it (`hermiteRejected`, a residue at `x = 2`;
  guard). The log certificate `logs = [⟨1/9, x³/6 + 2x² − x + 5/3, x + 1⟩]` fails `checkLog`; the
  run computes the remainder `−1/(3P)` (guard); stage 2a's certificate `⟨1, −x/3, 0, incons [1]⟩`
  passes `checkRem`; the answer is `notElementaryLog`. The mirror entry is a second guard.

A third guard runs the `notElementaryLog` path with a producer that answers only the remainder
(re-review V3), so the run is shown to ask about the computed remainder, not the source.

The README has no claim about either yet (S3 writes them).

### 6. Stand-ins

The honest log certificates in Appendix B and both special entries' certificates (log part and
remainder) come from the producer prototype (`notes/research/adr13-producer-proto.py`, `--all`),
not by hand. The stage-2a certificates in the pass-through tests and the forgeries are hand-written,
as in ADR 0011's Appendix B; the review's probes are its own. S3 re-runs both path tests with
`scripts/hyp_log_producer.py`'s output before signing off completeness.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the paired log's odd part computed wrongly (`logOdd`: the factor 2, `P′/(2P)`, the sign of `a′b`, the norm, `b′`) | an `integral` whose identity is not a Liouville form of `B·y` | `checkLog_liouville`, `checkLog_sound` |
| the algebraic part's derivative wrong (`w′ + w·P′/(2P)`) | the same | `checkLog_liouville` |
| `y′` wrong in a realization | the identity checks another derivation | `HypRealization.deriv`, `checkLog_liouville` |
| a log term with `u = 0` or `σu = 0` | a division by zero hiding a non-identity | `checkLog_liouville` (both sides are `0` when `a = b = 0`; `N(u) ≠ 0` otherwise, H1) |
| the even part ignored | `integral` for `A + B·y` when only `B·y` was certified | `checkLog_sound` (through `hasElementaryIntegral_odd_iff`) |
| the stored `B` is not the source | an answer about another integrand | `checkLog_srcVal`, `checkLog_sound` (through `toH_sound`), `checkRem_sound` (conjunct 1), `rischHypB_refused_iff` |
| `integralLog`'s meaning not tied to its certificate (a run that skips a check still satisfies the soundness statement) | a vacuous `integral` claim (ADR 0012 review H-1) | `checkLog_srcVal`, `rischHypB_sound` |
| a non-polynomial or square `P` | `σ` or H4 not available | `checkLog_sound` (its curve hypothesis; `checkCurve_irreducible`) |
| stage 2a's answers changed | a regression | `rischHypB_stage2a`, `rischHypB_sound` |
| `integralLog` next to a stage-2a `notElementary` for one input | two answers | `checkLog_consistent` |
| the remainder computed wrongly (without the log terms, without `w`'s part, a sign) | `notElementary` about another integrand | `checkRem_sound` (conjunct 1 reads `remInput` against the source) |
| the remainder's stage-2a checks skipped or weakened (`isPoly`, `checkInf`, `checkLin`) | `notElementary` for an elementary source | `checkRem_sound` (conjuncts 3, 4; through `checkLin_incons_sound`) |
| the remainder's refutation not transferred to the source (the log terms not a Liouville form) | `notElementary` from a non-elementary remainder of an elementary source | `checkRem_sound` (conjunct 4; through `liouville_anyConstants`) |
| `notElementaryLog` next to `integralLog` or a stage-2a `integral` for one input | two answers | `checkRem_consistent` |
| a refusal reported for the wrong reason (R6) | a misleading reason | `rischHypB_refused_iff` |
| a source with generators accepted (generators read as `0` by `srcVal`; Amendment F5-gen) | an answer whose meaning cannot see part of the source (G3 holding vacuously; the `toH` gen mutant) | `checkSrcH_hasGen`, `rischHypB_sound` (F5's conjunct) |

Non-vacuity is not a failure site of this draft. The realizations are ADR 0011's, unchanged,
and their existence is its H10 (`exists_hypRealization`), signed off and proved. Silent loss (a
refusal where an answer exists) is not excluded by any statement: it is producer incompleteness,
measured by S3's run on all stage-2a refusals (R2, T6).

`check_failure_sites.py` output: see below.

```
ok   row the paired log's odd part computed wrongly (`logOdd`: the factor 2, `P′/(2P)`, the sign of `a′b`, the norm, `b′`): checkLog_liouville, checkLog_sound
ok   row the algebraic part's derivative wrong (`w′ + w·P′/(2P)`): checkLog_liouville
ok   row `y′` wrong in a realization: HypRealization.deriv, checkLog_liouville
ok   row a log term with `u = 0` or `σu = 0`: checkLog_liouville
ok   row the even part ignored: checkLog_sound, hasElementaryIntegral_odd_iff
ok   row the stored `B` is not the source: checkLog_srcVal, checkLog_sound, toH_sound, checkRem_sound, rischHypB_refused_iff
ok   row `integralLog`'s meaning not tied to its certificate (a run that skips a check still satisfies the soundness statement): checkLog_srcVal, rischHypB_sound
ok   row a non-polynomial or square `P`: checkLog_sound, checkCurve_irreducible
ok   row stage 2a's answers changed: rischHypB_stage2a, rischHypB_sound
ok   row `integralLog` next to a stage-2a `notElementary` for one input: checkLog_consistent
ok   row the remainder computed wrongly (without the log terms, without `w`'s part, a sign): checkRem_sound, remInput
ok   row the remainder's stage-2a checks skipped or weakened (`isPoly`, `checkInf`, `checkLin`): checkRem_sound, checkLin_incons_sound
ok   row the remainder's refutation not transferred to the source (the log terms not a Liouville form): checkRem_sound, liouville_anyConstants
ok   row `notElementaryLog` next to `integralLog` or a stage-2a `integral` for one input: checkRem_consistent
ok   row a refusal reported for the wrong reason (R6): rischHypB_refused_iff
failure-site check passed (15 rows, draft /home/claude/scratch/adr13/v2/Draft.lean)
exit=0
```

Negative control (`checkRem_consistent` replaced by `checkRem_bogus` in the ADR copy
`~/scratch/adr13/v2/AdrMut.md`):

```
FAIL row `notElementaryLog` next to `integralLog` or a stage-2a `integral` for one input: names no theorem/lemma of the draft; undeclared: checkRem_bogus
exit=1
```

### Mutation controls (Appendix B's guards against checker mutants)

`python3 ~/scratch/adr13/v2/mutate.py` (under `flock ~/scratch/ci-local/lock timeout 900`): each
mutant of `Draft.lean`, compiled with Appendix B, must make at least one guard fail. M1–M9 are v1's
(re-run on v2), R1, R2, R4 and R8 the review's four survivors of v1's Appendix B (R3), N1–N7
mutate v2's new code, and K3 is the re-review's (V3).

| mutant | what | from | guards failing |
|---|---|---|---|
| M1 | checkLog without the log terms | v1 | 15 |
| M2 | logOdd without the factor 2 | v1 | 28 |
| M3 | logOdd with P'/P for P'/(2P) | v1 | 26 |
| M4 | checkLog without w·P'/(2P) | v1 | 3 |
| M5 | logOdd with the sign of a'·b flipped | v1 | 15 |
| M6 | logOdd without the norm | v1 | 25 |
| M7 | the run skips checkSrcH | v1 | 2 (**KEEP**: the `sourceMismatch` guards) |
| M8 | the run skips checkCurve | v1 | 3 |
| M9 | the log certificate before stage 2a | v1 | 1 (**KEEP**: v1's guard for it) |
| R1 | logOdd without D0 b | review | 11 |
| R2 | logOdd norm with b for b^2 | review | 15 |
| R4 | checkLog sums only the last term | review | 3 |
| R8 | logOdd with b' times b | review | 11 |
| N1 | checkRem without checkLin | v2 | 3 |
| N2 | checkRem without isPoly | v2 | 2 (**KEEP**: the `2/9` coefficient forgery, and the re-review's V2 guard, where N2 answers a false `notElementaryLog`) |
| N3 | checkRem without checkInf | v2 | 1 (**KEEP**: the `x/√(x⁴+1)` forgery, added for it) |
| N4 | remInput without the log terms | v2 | 8 |
| N5 | remInput without the algebraic part | v2 | 1 (**KEEP**: the `w = 1/(x − 2)` guard, added for it) |
| N6 | the run skips checkRem | v2 | 7 |
| N7 | remInput adds the log terms | v2 | 8 |
| K3 | the producer asked about the source, not the remainder | re-review | 1 (**KEEP**: the re-review's V3 guard, a producer that answers only the remainder) |

All 21 caught. Two survived the first v2 test set, and a guard was added for each (rule 9b):
- **N3** (`checkRem` without `checkInf`): every remainder test was on odd-degree `P`, where
  `checkInf` is always true. The forgery on `x/√(x⁴+1)` (elementary; `λ = [0, 1]` passes
  `checkLin` with no columns) kills it.
- **N5** (the remainder without `w`'s part): with `w = 1` the difference was absorbed into a
  polynomial `c_r`. With `w = 1/(x − 2)` it is not.

The review's R1, R2, R4 and R8 are killed by its probes (q1, q3, q4) and by the special entries'
certificates (`b = x + 1`, non-constant). A mutant that tries the remainder before the identity is
not listed: by G8 the two never both pass, so no input can tell it apart (an equivalent mutant).

**Statement-level controls** (decision 7; checked by the re-review with a concrete Lean witness
for each, `~/scratch/review-adr13v2/wmut.txt`, V1). M1–M6, R1, R2, R4 and R8 make G9 false;
N1–N5 and N7 make G7 false; M7 and N6 make G3 false (they change only the run, and they need
`sorry` in the answer's proof field, so the axiom check catches them first). K3 is sound (G3, G7
hold for every producer) and costs only completeness; its guard is a completeness control (T6
would also catch it at S3).

## Commands run (2026-11-10)

- `cat Draft.lean Tests.lean > Check.lean; lake env lean Check.lean` (in a worktree at
  `origin/main` `91f468d`, the Mathlib pin; under `flock ~/scratch/ci-local/lock timeout 900`):
  0 errors, 10 `sorry` warnings (G1–G10), all 65 guards pass; 3.26 s, 3.38 GB peak (`/usr/bin/time`).
- `python3 ~/scratch/adr13/v2/mutate.py` (under the lock): 21 of 21 mutants caught (table above).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr13/v2/Draft.lean`: passed, 15 rows; the negative control fails as it should.
- `~/venvs/risch/bin/python -I notes/research/adr13-producer-proto.py --selftest`: 0 failures
  (7 honest, 2 `notElementary`, 1 negative).
- `… adr13-producer-proto.py --all ~/scratch/adr13/v2/proto_all.json` (8 workers, 240 s per entry):
  202 stage-2a refusals; 74 `integral` (28 general, 46 Pell), 2 `notElementary` (both Rubi
  special), 126 refused for irrational residues (60 Rubi elementary, 66 special); no timeouts.
- The review's provenance check: `~/scratch/adr13/v2/prov.py` (see the review note).

## Appendix A: the Lean draft (`~/scratch/adr13/v2/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0013 draft v2: stage 2b-1, log-part certificates over `ℚ` on `y² = P`

Definitions F1–F6 for sign-off, and statements G1–G10 as sketches (`sorry`: proofs are stages
S1–S2). Stage 2a (`rischHyp`, ADR 0011) answers integrands whose odd part has no residues and
refuses the rest. This stage adds answers for odd parts **with residues**, when the residues are
rational: `integralLog`, and (v2, review R1) `notElementaryLog` when the residue divisor is
torsion and the remainder is not elementary. The certificate is a Liouville form of the odd part over `ℚ`:
`B·y = (w·y)′ + Σⱼ cⱼ·((log uⱼ)′ − (log σuⱼ)′)`, with `uⱼ = aⱼ + bⱼ·y`, `σ : y ↦ −y`, `cⱼ ∈ ℚ`.
It is checked as one identity in `ℚ(x)`:
`B = w′ + w·P′/(2P) + Σⱼ cⱼ·2·(aⱼ·(bⱼ′ + bⱼ·P′/(2P)) − aⱼ′·bⱼ)/(aⱼ² − bⱼ²·P)`.
The even part `A` is ADR 0011's H4. There is no new theorem: soundness is differentiation,
Liouville's converse (`hasElementaryIntegral_of_liouville`) and H4.

`notElementaryLog` (v2): when the identity fails, the run computes the remainder
`B − w′ − w·P′/(2P) − Σ c·logOdd` (`remInput`) and asks stage 2a's producer for a certificate on
it. If that certificate is a checked inconsistency vector (H8's checks), the source is not
elementary: an elementary integral of the source would give one of the remainder
(H4, `liouville_anyConstants`, adding the log terms), which H8 refutes. Divisors of infinite
order still need 2b-3's torsion theorem. The curve code takes `ℚ` as ADR 0011
does; it moves to `LvlK K` with ADR 0012's refactor (the lead's decision 2).
-/

universe u

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## F1–F2: the certificate -/

/-- **F1.** A log term `c·(log u − log σu)`, `u = a + b·y`, `c ∈ ℚ`. -/
structure LogTerm where
  c : ℚ
  a : Lvl 0
  b : Lvl 0

/-- **F1.** The certificate: a Bézout pair for the curve (as stage 2a's), the algebraic part
`w·y`, and the log terms. Witnesses only (rule 9c): the identity is computed by the run from the
stored integrand. -/
structure HypLogCert where
  s : Lvl 0
  t : Lvl 0
  w : Lvl 0
  logs : List LogTerm

/-- The curve part of a log certificate, as a stage-2a certificate (`checkCurve` reads only
`s`, `t`). -/
def HypLogCert.toCert (c : HypLogCert) : HypCert := ⟨c.s, c.t, 0, .sol 0⟩

/-- **F2.** The odd part of `(log u)′ − (log σu)′`, divided by `y`:
`2·(a·(b′ + b·P′/(2P)) − a′·b)/(a² − b²P)` (`0` when `a = b = 0`). -/
def logOdd (P : Lvl 0) (l : LogTerm) : Lvl 0 :=
  2 * (l.a * (D0 l.b + l.b * D0 P / (2 * P)) - D0 l.a * l.b) / (l.a ^ 2 - l.b ^ 2 * P)

/-- **F2.** The checked identity: `B = w′ + w·P′/(2P) + Σ c·logOdd`. -/
def checkLog (inp : HypInput) (c : HypLogCert) : Bool :=
  decide (inp.B = D0 c.w + c.w * D0 inp.P / (2 * inp.P) +
    (c.logs.map fun l => (l.c : Lvl 0) * logOdd inp.P l).sum)

/-! ## F6: the remainder (v2) -/

/-- **F6.** The remainder of the stored odd part after the certificate's algebraic and log parts,
as a stage-2a problem: `B − (w′ + w·P′/(2P)) − Σ c·logOdd`, same curve and source. Computed by the
run from the input and the witness (rule 9c); stage 2a's checks on it read only `P` and `B`. -/
def remInput (inp : HypInput) (c : HypLogCert) : HypInput :=
  { inp with B := inp.B - (D0 c.w + c.w * D0 inp.P / (2 * inp.P)) -
      (c.logs.map fun l => (l.c : Lvl 0) * logOdd inp.P l).sum }

/-- **F6.** Stage 2a's checks (H8's, except the source check) on the remainder, with a stage-2a
certificate for it. -/
def checkRem (inp : HypInput) (c : HypLogCert) (c₂ : HypCert) : Bool :=
  let r := remInput inp c
  checkCurve r c₂ && isPoly (crOf r c₂) && checkInf r c₂ && checkLin r c₂

/-! ## F3–F4: the answer and the run -/

/-- **F3.** Why the log check refused (it claims nothing). `identityFails`: the identity fails, and
no checked stage-2a inconsistency vector for the remainder was produced. -/
inductive HypLogRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | identityFails
  deriving DecidableEq, Repr

/-- **F3.** The answer of stage 2b-1: stage 2a's answer when it gives one, else an `integral`
from a checked log certificate, else a `notElementary` from a log certificate and a checked
stage-2a inconsistency vector on its remainder, else a refusal with both reasons. -/
inductive HypBResult (inp : HypInput) where
  | stage2a (r : HypResult inp)
  | integralLog (c : HypLogCert)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
  | notElementaryLog (c : HypLogCert) (c₂ : HypCert)
      (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
      (hl : ∃ lam, c₂.lin = .incons lam)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse)

/-- **F4.** The run: stage 2a first (unchanged), then the log certificate on stage 2a's refusals:
the identity, else stage 2a's producer on the remainder (an inconsistency vector). -/
def rischHypB (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (inp : HypInput) : HypBResult inp :=
  match rischHyp prodA inp with
  | .refused why =>
    match prodL inp with
    | none => .refused why .noCertificate
    | some c =>
      if hcur : checkCurve inp c.toCert = true then
        if hsrc : checkSrcH inp = true then
          if hl : checkLog inp c = true then .integralLog c (by simp [hcur, hsrc, hl])
          else
            match prodA (remInput inp c) with
            | some c₂ =>
              if hr : checkRem inp c c₂ = true then
                match hc : c₂.lin with
                | .incons lam => .notElementaryLog c c₂ (by simp [hcur, hsrc, hr]) ⟨lam, hc⟩
                | .sol _ => .refused why .identityFails
              else .refused why .identityFails
            | none => .refused why .identityFails
        else .refused why .sourceMismatch
      else .refused why .notCurve
  | r => .stage2a r

/-! ## F5: meaning -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **F5.** The log part's value in a realization: `Σ c·((log u)′ − (log σu)′)`. -/
def HypLogCert.logVal {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) : L :=
  (c.logs.map fun l => ((l.c : ℚ) : L) *
    (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
      Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum

/-- **F5.** What an answer means: stage 2a's meaning for its answers (`HypResult.Holds`); for
`integralLog`, the certificate's antiderivative read through the realization: the source is the
even part plus `(w·y)′` and the log part (`HasElementaryIntegral` is the corollary G2, G10); for
`notElementaryLog`, both certificates read through the realization (cf. ADR 0012 review H-1 and
its E9):
1. the source is the even part, the remainder, the algebraic part and the log part (`c`);
2. the remainder is `c₂`'s Hermite part plus `c_r/y` (`c₂`);
3. `c_r/y` has no elementary integral, with any constants (`c₂`);
4. the source has none.
Refusals claim nothing. -/
def HypBResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.Holds R
  | .integralLog c .. => R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R
  | .notElementaryLog c c₂ .. =>
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## Statements (sketches; `sorry` until S1–S2) -/

/-- **G1 (the Liouville form).** With a checked curve and a checked identity, in every
realization the odd part is `(w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
theorem checkLog_liouville {inp : HypInput} {c : HypLogCert}
    (hc : checkCurve inp c.toCert = true) (hl : checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.ev inp.B * R.y = (R.ev c.w * R.y)′ + c.logVal R := by
  sorry

/-- **G2 (soundness of the log certificate).** A checked curve, source and identity give an
elementary integral of the source, in every realization. -/
theorem checkLog_sound {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) : HasElementaryIntegral L R.srcVal := by
  sorry

/-- **G9 (`integralLog`'s meaning).** A checked curve, source and identity give the source as the
even part plus the certificate's antiderivative, differentiated, in every realization. -/
theorem checkLog_srcVal {inp : HypInput} {c : HypLogCert}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true)
    (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R := by
  sorry

/-- **G3 (soundness).** Every answer of `rischHypB` holds in every realization, for every pair of
producers. -/
theorem rischHypB_sound (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).Holds R := by
  sorry

/-- **G10 (the corollary).** An `integralLog` answer gives an elementary integral of the source. -/
theorem rischHypB_integralLog_elementary (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {c : HypLogCert} {h : checkCurve inp c.toCert && checkSrcH inp && checkLog inp c = true}
    (he : rischHypB prodA prodL inp = .integralLog c h) : HasElementaryIntegral L R.srcVal := by
  sorry

/-- **G4 (stage 2a unchanged).** When stage 2a answers, `rischHypB` returns that answer. -/
theorem rischHypB_stage2a (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    (h : ∀ why, rischHyp prodA inp ≠ .refused why) :
    rischHypB prodA prodL inp = .stage2a (rischHyp prodA inp) := by
  sorry

/-- **G5 (refusals).** `rischHypB` refuses exactly when stage 2a refuses and the log certificate
fails, with the first failing check as the reason (`identityFails`: the identity fails and no
checked inconsistency vector for the remainder was produced). -/
theorem rischHypB_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (why : HypRefuse) :
    (rischHypB prodA prodL inp = .refused why .noCertificate ↔
      rischHyp prodA inp = .refused why ∧ prodL inp = none) ∧
    (∀ c, prodL inp = some c →
      (rischHypB prodA prodL inp = .refused why .notCurve ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = false) ∧
      (rischHypB prodA prodL inp = .refused why .sourceMismatch ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = false) ∧
      (rischHypB prodA prodL inp = .refused why .identityFails ↔
        rischHyp prodA inp = .refused why ∧ checkCurve inp c.toCert = true ∧
          checkSrcH inp = true ∧ checkLog inp c = false ∧
          ¬ ∃ c₂ lam, prodA (remInput inp c) = some c₂ ∧ checkRem inp c c₂ = true ∧
            c₂.lin = .incons lam)) := by
  sorry

/-- **G6 (no contradictory certificates).** A checked log certificate and a fully checked
stage-2a inconsistency vector never coexist for one input. -/
theorem checkLog_consistent {inp : HypInput} {c₁ : HypLogCert} {c₂ : HypCert}
    (h₁ : checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true) : ∀ lam, c₂.lin ≠ .incons lam := by
  sorry

/-- **G7 (soundness of `notElementaryLog`).** A checked curve and source, and stage 2a's checks
with an inconsistency vector on the remainder, give `notElementaryLog`'s meaning in every
realization: the decomposition, and no elementary integral of the remainder or the source. -/
theorem checkRem_sound {inp : HypInput} {c : HypLogCert} {c₂ : HypCert} {lam : List ℚ}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
    (hl : c₂.lin = .incons lam) (R : HypRealization inp C L) :
    R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  sorry

/-- **G8 (no contradictory certificates, `notElementaryLog`).** A checked `notElementaryLog` pair
never coexists with a checked log certificate, nor with a fully checked stage-2a solution. -/
theorem checkRem_consistent {inp : HypInput} {c : HypLogCert} {c₂ : HypCert} {lam : List ℚ}
    (h : checkCurve inp c.toCert && checkSrcH inp && checkRem inp c c₂ = true)
    (hl : c₂.lin = .incons lam) :
    (∀ c₁ : HypLogCert, (checkCurve inp c₁.toCert && checkSrcH inp && checkLog inp c₁) = false) ∧
    (∀ c₃ : HypCert, checkCurve inp c₃ && checkSrcH inp && isPoly (crOf inp c₃) &&
      checkInf inp c₃ && checkLin inp c₃ = true → ∀ b, c₃.lin ≠ .sol b) := by
  sorry

end Risch.Hyp
```

## Appendix B: the tests (`~/scratch/adr13/v2/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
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
```
