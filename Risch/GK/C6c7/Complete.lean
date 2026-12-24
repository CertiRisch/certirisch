import Risch.GK.C6c7.Run
import Risch.GK.Transfer
import Risch.GC.R2InfFacts
import Risch.GK.C6c.RBKExits
import Risch.GK.C6c.SemMixedK
import Risch.GK.C6c5.RBK1Total
import Risch.GK.C6c5.SemRB1b

set_option autoImplicit false

/-!
# ADR 0065 stage 1: S-K1 `completeOn_MCcK` against D-K2 (amendment B), S-K2 and the `NF P` headline

Signed off by the lead (2026-12-22, ADR 0065 §28.54). Mirrors `Risch/GC/C6c/RunARef.lean` (`integrateMC0_refused`),
the old run's `Risch/GC/C6c5/Refused.lean` (removed in ADR 0065 §28.59) (`integrateMC1_refused`), `C6c/SemSound5`, `C6c5/Sound` and the old run's `Risch/GC/C6c7/Core.lean` (removed in ADR 0065 §28.59)
(S1–S5) over `K`, through group 4–5's wrappers `logBranchC0K_holds`/`_ne_refused`, `logBranchC1K_holds`/`_ne_refused`
(all on the run's `hacc`).
-/

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgCK Risch.GK.GCInt

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

omit [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K] in
/-- A valid curve has the run's shape (`Curve.Valid`). -/
lemma shape_of_validK {C : Curve K} (h : C.Valid = true) : 2 ≤ C.n ∧ C.low.length = C.n := by
  simpa only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h

omit [ClassCBase K] [PresComplete K] in
/-- Under `SCK`, the accepted certificates pass `checkAccept` (`absIrrDecide_complete`). -/
lemma checkAccept_of_SCK {inp : AlgInputK K} (hS : SCK inp) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hacc : R2.absIrrDecide inp.C = .accept B mc Bi mci δ) :
    AC.checkAccept inp.C B mc Bi mci δ = true := by
  obtain ⟨hn, hl⟩ := shape_of_validK hS.1.1
  obtain ⟨B', mc', Bi', mci', δ', hacc', hck⟩ := R2.absIrrDecide_complete hn hl hS.2
  rw [hacc] at hacc'
  cases hacc'
  exact hck

omit [ClassCBase K] [PresComplete K] in
/-- Under `SCK`, `absIrrDecide` accepts. -/
lemma accept_of_SCK {inp : AlgInputK K} (hS : SCK inp) :
    ∃ B mc Bi mci δ, R2.absIrrDecide inp.C = .accept B mc Bi mci δ := by
  obtain ⟨hn, hl⟩ := shape_of_validK hS.1.1
  obtain ⟨B, mc, Bi, mci, δ, hacc, -⟩ := R2.absIrrDecide_complete hn hl hS.2
  exact ⟨B, mc, Bi, mci, δ, hacc⟩

/-! ## Genus 0 -/

omit [PresComplete K] in
/-- `integrateMC0K`'s accepted branch is group 4's `logBranchC0K`. -/
lemma integrateMC0K_logBranch (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (δ : List ℤ) :
    (if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0K inp B mc Bi δ
      else rbBranchC0K inp B mc Bi δ) = logBranchC0K inp B mc Bi δ := by rfl

/-- **`integrateMC0K` is sound** (C6c-2's `integrateMC0_sound` over `K`). -/
theorem integrateMC0K_sound (inp : AlgInputK K) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Algebra K Ck] [Field L] [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]
    (R : AlgRealK inp Ck L) : (integrateMC0K inp).Holds R := by
  unfold integrateMC0K
  by_cases hv : inp.C.Valid = false
  · rw [ite_eq_left hv]; trivial
  rw [ite_eq_right hv]
  by_cases hd : inp.den = 0
  · rw [ite_eq_left hd]; trivial
  rw [ite_eq_right hd]
  split
  · rename_i B mc Bi mci δ hacc
    by_cases hc : (AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0) = true
    · rw [ite_eq_left hc, integrateMC0K_logBranch]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hn, hl⟩ := shape_of_validK (by simpa using hv)
      exact logBranchC0K_holds inp hacc hc.1 hn hl hc.2 hd Ck L R
    · rw [ite_eq_right hc]; trivial
  · trivial

/-- **`integrateMC0K`'s refusals** (C6c-2-S11 `integrateMC0_refused` over `K`): only off `SCK ∧ genus = 0`. -/
theorem integrateMC0K_refused (inp : AlgInputK K) (why : AlgRefuse) (h : integrateMC0K inp = .refused why) :
    meaningK (fun inp => SCK inp ∧ genusMCK inp = 0) inp why := by
  unfold integrateMC0K at h
  by_cases hv : inp.C.Valid = false
  · rw [ite_eq_left hv] at h
    cases AlgResult2K.refused.inj h
    exact hv
  rw [ite_eq_right hv] at h
  by_cases hd : inp.den = 0
  · rw [ite_eq_left hd] at h
    cases AlgResult2K.refused.inj h
    exact hd
  rw [ite_eq_right hd] at h
  obtain ⟨hn, hl⟩ := shape_of_validK (by simpa using hv)
  split at h
  · rename_i B mc Bi mci δ hacc
    by_cases hc : (AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0) = true
    · rw [ite_eq_left hc, integrateMC0K_logBranch] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact absurd h (logBranchC0K_ne_refused inp hc.1 hn hl hd why)
    · rw [ite_eq_right hc] at h
      cases AlgResult2K.refused.inj h
      rintro ⟨hS, hg⟩
      apply hc
      unfold genusMCK at hg
      rw [hacc] at hg
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨checkAccept_of_SCK hS hacc, hg⟩
  · rename_i hna
    cases AlgResult2K.refused.inj h
    rintro ⟨hS, -⟩
    obtain ⟨B, mc, Bi, mci, δ, hacc⟩ := accept_of_SCK hS
    exact hna _ _ _ _ _ hacc

/-! ## Genus ≥ 1 -/

/-- `integrateMC1K`'s accepted branch is group 5's `logBranchC1K`. -/
lemma integrateMC1K_logBranch (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) (hn : 2 ≤ inp.C.n)
    (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    (if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1Ks inp B mc Bi mci δ hA hn hl
      else rbBranchC1K inp B mc Bi mci δ hA hn hl hd) = logBranchC1K inp B mc Bi mci δ hA hn hl hd := by rfl

/-- **`integrateMC1K` is sound** (C6c-5-S2 `integrateMC1_sound` over `K`; removed in ADR 0065 §28.59). -/
theorem integrateMC1K_sound (inp : AlgInputK K) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Algebra K Ck] [Field L] [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]
    (R : AlgRealK inp Ck L) : (integrateMC1K inp).Holds R := by
  unfold integrateMC1K
  by_cases hv : inp.C.Valid = false
  · rw [dite_eq_left hv]; trivial
  rw [dite_eq_right hv]
  by_cases hd : inp.den = 0
  · rw [dite_eq_left hd]; trivial
  rw [dite_eq_right hd]
  split
  · rename_i B mc Bi mci δ hacc
    by_cases hA : AC.checkAccept inp.C B mc Bi mci δ = true
    swap
    · rw [dite_eq_right hA]; trivial
    rw [dite_eq_left hA]
    by_cases hn : 2 ≤ inp.C.n
    swap
    · rw [dite_eq_right hn]; trivial
    rw [dite_eq_left hn]
    by_cases hl : inp.C.low.length = inp.C.n
    swap
    · rw [dite_eq_right hl]; trivial
    rw [dite_eq_left hl]
    by_cases hg : (C5c.genusC δ != 0) = true
    · rw [ite_eq_left hg, integrateMC1K_logBranch]
      exact logBranchC1K_holds inp hacc hA hn hl hd Ck L R
    · rw [ite_eq_right hg]; trivial
  · trivial

/-- **`integrateMC1K`'s refusals** (C6c-5-S3 `integrateMC1_refused` over `K`; removed in ADR 0065 §28.59): only off `SCK ∧ genus ≠ 0`. -/
theorem integrateMC1K_refused (inp : AlgInputK K) (why : AlgRefuse) (h : integrateMC1K inp = .refused why) :
    meaningK (fun inp => SCK inp ∧ genusMCK inp ≠ 0) inp why := by
  unfold integrateMC1K at h
  by_cases hv : inp.C.Valid = false
  · rw [dite_eq_left hv] at h
    cases AlgResult2K.refused.inj h
    exact hv
  rw [dite_eq_right hv] at h
  by_cases hd : inp.den = 0
  · rw [dite_eq_left hd] at h
    cases AlgResult2K.refused.inj h
    exact hd
  rw [dite_eq_right hd] at h
  split at h
  · rename_i B mc Bi mci δ hacc
    by_cases hA : AC.checkAccept inp.C B mc Bi mci δ = true
    swap
    · rw [dite_eq_right hA] at h
      cases AlgResult2K.refused.inj h
      rintro ⟨hS, -⟩
      exact hA (checkAccept_of_SCK hS hacc)
    rw [dite_eq_left hA] at h
    by_cases hn : 2 ≤ inp.C.n
    swap
    · rw [dite_eq_right hn] at h
      cases AlgResult2K.refused.inj h
      rintro ⟨hS, -⟩
      exact hn (shape_of_validK hS.1.1).1
    rw [dite_eq_left hn] at h
    by_cases hl : inp.C.low.length = inp.C.n
    swap
    · rw [dite_eq_right hl] at h
      cases AlgResult2K.refused.inj h
      rintro ⟨hS, -⟩
      exact hl (shape_of_validK hS.1.1).2
    rw [dite_eq_left hl] at h
    by_cases hg0 : (C5c.genusC δ != 0) = true
    · rw [ite_eq_left hg0, integrateMC1K_logBranch] at h
      exact absurd h (logBranchC1K_ne_refused inp hacc hA hn hl hd why)
    · rw [ite_eq_right hg0] at h
      cases AlgResult2K.refused.inj h
      rintro ⟨-, hg⟩
      apply hg0
      unfold genusMCK at hg
      rw [hacc] at hg
      simpa using hg
  · rename_i hna
    cases AlgResult2K.refused.inj h
    rintro ⟨hS, -⟩
    obtain ⟨B, mc, Bi, mci, δ, hacc⟩ := accept_of_SCK hS
    exact hna _ _ _ _ _ hacc

end Risch.GK.C6c

namespace Risch.AlgCK

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt
open Risch.GK.C6c (genusMCK integrateMC0K integrateMC1K)

section Core

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] [PresComplete K₀]

/-- **S1 over `K₀`.** Every answer of the generic run holds in every realization. -/
theorem integrateMCcK_sound (inp : AlgInputK K₀) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Algebra K₀ Ck] [Field L] [Differential L] [Algebra K₀ L] [Algebra Ck L] [IsScalarTower K₀ Ck L] [CharZero L]
    (R : AlgRealK inp Ck L) : (integrateMCcK inp).Holds R := by
  unfold integrateMCcK
  split
  · exact Risch.GK.C6c.integrateMC0K_sound inp Ck L R
  · exact Risch.GK.C6c.integrateMC1K_sound inp Ck L R

/-- **S2 over `K₀`.** The generic run's refusals mean what they say for `SCK`. -/
theorem integrateMCcK_refused (inp : AlgInputK K₀) (why : AlgRefuse) (h : integrateMCcK inp = .refused why) :
    meaningK SCK inp why := by
  unfold integrateMCcK at h
  split at h
  · rename_i hg
    have hm := Risch.GK.C6c.integrateMC0K_refused inp why h
    cases why
    · exact hm
    · exact hm
    · exact hm
    · exact fun hS => hm ⟨hS, hg⟩
  · rename_i hg
    have hm := Risch.GK.C6c.integrateMC1K_refused inp why h
    cases why
    · exact hm
    · exact hm
    · exact hm
    · exact fun hS => hm ⟨hS, hg⟩

/-- **S3 over `K₀`.** The generic run never refuses a valid input in `SCK`. -/
theorem integrateMCcK_total (inp : AlgInputK K₀) (hv : inp.Valid) (hS : SCK inp) (why : AlgRefuse) :
    integrateMCcK inp ≠ .refused why := by
  intro h
  have hm := integrateMCcK_refused inp why h
  obtain ⟨hcv, hirr, hd⟩ := hv
  cases why
  · change inp.C.Valid = false at hm
    rw [hcv] at hm; exact Bool.noConfusion hm
  · exact hm hirr
  · exact hd hm
  · exact hm hS

omit [PresComplete K₀] in
/-- `integrateMC0K` refuses every invalid input. -/
lemma integrateMC0K_refused_of_invalid (inp : AlgInputK K₀) (hv : ¬ inp.Valid) :
    ∃ why, integrateMC0K inp = .refused why := by
  have hno : ∀ {B mc Bi mci δ}, AC.checkAccept inp.C B mc Bi mci δ = true → inp.C.Valid = true →
      inp.den ≠ 0 → False := fun hA hcv hd => hv ⟨hcv, Risch.GK.C6c.irr_of_accept hA, hd⟩
  unfold integrateMC0K
  by_cases hcv : inp.C.Valid = false
  · exact ⟨_, ite_eq_left hcv⟩
  rw [ite_eq_right hcv]
  by_cases hd : inp.den = 0
  · exact ⟨_, ite_eq_left hd⟩
  rw [ite_eq_right hd]
  have hcv' : inp.C.Valid = true := by simpa using hcv
  split
  · rename_i B mc Bi mci δ _
    have hf : AC.checkAccept inp.C B mc Bi mci δ = false := by
      cases hA : AC.checkAccept inp.C B mc Bi mci δ
      · rfl
      · exact (hno hA hcv' hd).elim
    rw [hf, Bool.false_and]
    exact ⟨_, ite_eq_right (by decide)⟩
  · exact ⟨_, rfl⟩

/-- `integrateMC1K` refuses every invalid input. -/
lemma integrateMC1K_refused_of_invalid (inp : AlgInputK K₀) (hv : ¬ inp.Valid) :
    ∃ why, integrateMC1K inp = .refused why := by
  have hno : ∀ {B mc Bi mci δ}, AC.checkAccept inp.C B mc Bi mci δ = true → inp.C.Valid = true →
      inp.den ≠ 0 → False := fun hA hcv hd => hv ⟨hcv, Risch.GK.C6c.irr_of_accept hA, hd⟩
  unfold integrateMC1K
  by_cases hcv : inp.C.Valid = false
  · exact ⟨_, dite_eq_left hcv⟩
  rw [dite_eq_right hcv]
  by_cases hd : inp.den = 0
  · exact ⟨_, dite_eq_left hd⟩
  rw [dite_eq_right hd]
  have hcv' : inp.C.Valid = true := by simpa using hcv
  split
  · rename_i B mc Bi mci δ _
    have hf : ¬ AC.checkAccept inp.C B mc Bi mci δ = true := fun hA => hno hA hcv' hd
    exact ⟨_, dite_eq_right hf⟩
  · exact ⟨_, rfl⟩

/-- **S4 over `K₀`.** The generic run refuses every invalid input. -/
theorem integrateMCcK_refused_of_invalid (inp : AlgInputK K₀) (hv : ¬ inp.Valid) :
    ∃ why, integrateMCcK inp = .refused why := by
  unfold integrateMCcK
  split
  · exact integrateMC0K_refused_of_invalid inp hv
  · exact integrateMC1K_refused_of_invalid inp hv

end Core

section Headlines

variable {K₀ : Type} [Field K₀]
variable [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] [PresComplete K₀]

/-- **S-K1. The generic headline.** (Signed text; amendment A: `[PresComplete K₀]` among the section's instances.) -/
theorem completeOn_MCcK : CompleteOn2K K₀ SCK (integrateMCcK (K₀ := K₀)) := by
  exact
  { sound := fun inp Ck L _ _ _ _ _ _ _ _ _ _ R => integrateMCcK_sound inp Ck L R
    total := fun inp hv hS why => integrateMCcK_total inp hv hS why
    refused_of_invalid := fun inp hv => integrateMCcK_refused_of_invalid inp hv
    refused_meaning := fun inp why h => integrateMCcK_refused inp why h }

end Headlines

/-- **S-K2. The ℚ run is complete on the signed scope** (route R; from S-K1 at `ℚ` by `completeOn2_of_K`).
(Amendment B: no class binder; the library instances `ClassCBase ℚ`, `presComplete_Q`.) -/
theorem completeOn_MCcQ : CompleteOn2 Risch.GC.C6c.SC integrateMCcQ :=
  completeOn2_of_K _ _ (fun _ => rfl) _ completeOn_MCcK

/-- **The `NF P` headline** (amendment B, §28.49's failure-site row "the generic run at `NF P`"): S-K1 at
`K₀ := NF P` with the library instances; the `Fact` is its only binder. -/
theorem completeOn_MCcNF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] :
    CompleteOn2K (Risch.NumField.NF P) SCK integrateMCcK :=
  completeOn_MCcK

end Risch.AlgCK
