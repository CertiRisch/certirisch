import Risch.Exp.Spec.RdeX
import Risch.Exp.Spec.ExpPoly
import Risch.Exp.Spec.ExpStepSpec
import Risch.Exp.Spec.BaseChange
import Risch.Run.RischSound
import Risch.Run.IntCheck
import Risch.Run.RunTotal

/-!
# P11a item (3): the run `runU` is correct (draft v5 §7, signed off)

Proved for the run with **any correct element-form oracle** (`runUWith orc`, `OracleCorrect orc`;
P11-iff's refactor), then instantiated at `risch`'s oracle `expFam` under the signed-off names.

* `runU_logTower`: on log towers nothing is cited; `runU_total`: never `internalError` or
  `notYetImplemented` on regular P11a towers;
* `runU_no`, `runU_undecided`: a `no` (and an `undecided` whose every cited question is
  unsolvable) means no elementary integral in the model `MO C n` (Thm 5.9.1 via `expPoly_no`,
  `expPoly_a0_of_eq_deriv`, `rde_baseChange`; P10's `runX_no` on log prefixes);
* `runU_int_check` (no hypotheses): the run's own certificate passes S14′. It uses `rdeX_NE`:
  `rdeX` never returns `undecided []` (structural, on any tower).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

universe u

-- The facts formerly sorried here are now the proved `Risch.Exp` lemmas (commit 46629ae):
-- `rdeX_*`, `expLogStage_*`, `expPoly_no`, `expPoly_a0_of_eq_deriv`.

variable (orc : ElemOracleFam)

-- helpers for the run (this agent)
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section ListHelpers
variable {n : ℕ} {T : Tower n}

theorem any_no_true (l : List ℤ) (F : ℤ → RdeOutX T)
    (h : ((l.map fun i => (i, F i)).any fun r => match r.2 with | .no => true | _ => false) = true) :
    ∃ i ∈ l, F i = .no := by
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  refine ⟨i, hi, ?_⟩
  revert hm; cases F i <;> simp

theorem any_no_false (l : List ℤ) (F : ℤ → RdeOutX T)
    (h : ¬ ((l.map fun i => (i, F i)).any fun r => match r.2 with | .no => true | _ => false) = true) :
    ∀ i ∈ l, F i ≠ .no := by
  intro i hi he
  apply h
  exact List.any_eq_true.mpr ⟨(i, F i), List.mem_map.mpr ⟨i, hi, rfl⟩, by simp [he]⟩

theorem any_err_false (l : List ℤ) (F : ℤ → RdeOutX T) (hF : ∀ i ∈ l, F i ≠ .err) :
    ¬ ((l.map fun i => (i, F i)).any fun r => match r.2 with | .err => true | _ => false) = true := by
  intro h
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  revert hm; have := hF i hi; cases hF' : F i <;> simp_all

theorem any_err_false' (l : List ℤ) (F : ℤ → RdeOutX T)
    (h : ¬ ((l.map fun i => (i, F i)).any fun r => match r.2 with | .err => true | _ => false) = true) :
    ∀ i ∈ l, F i ≠ .err := by
  intro i hi he
  apply h
  exact List.any_eq_true.mpr ⟨(i, F i), List.mem_map.mpr ⟨i, hi, rfl⟩, by simp [he]⟩

theorem mem_qs (b0 : Lvl n) (l : List ℤ) (F : ℤ → RdeOutX T) (q : PLDQ (T.snoc (.exp b0)))
    (h : q ∈ (l.map fun i => (i, F i)).flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []) :
    ∃ i ∈ l, ∃ qs, F i = .undecided qs ∧ ∃ q₀ ∈ qs, q = q₀.lift (.exp b0) := by
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  refine ⟨i, hi, ?_⟩
  revert hm; cases F i <;> simp
  rename_i qs
  rintro q₀ hq₀ rfl
  exact ⟨q₀, hq₀, rfl⟩

theorem qs_ne_nil (b0 : Lvl n) (l : List ℤ) (F : ℤ → RdeOutX T)
    (h : ((l.map fun i => (i, F i)).flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []) ≠ []) :
    ∃ i ∈ l, ∃ qs, F i = .undecided qs ∧ ∃ q₀ ∈ qs,
      q₀.lift (.exp b0) ∈ (l.map fun i => (i, F i)).flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => [] := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨i, hi, qs, hF, q₀, hq₀, rfl⟩ := mem_qs b0 l F q hq
  exact ⟨i, hi, qs, hF, q₀, hq₀, hq⟩

theorem qs_nil (b0 : Lvl n) (l : List ℤ) (F : ℤ → RdeOutX T)
    (h : ¬ ((l.map fun i => (i, F i)).flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []) ≠ []) :
    ∀ i ∈ l, ∀ qs, F i = .undecided qs → qs = [] := by
  intro i hi qs he
  push Not at h
  have : qs.map (PLDQ.lift (.exp b0)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    have : q ∈ (l.map fun i => (i, F i)).flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => [] :=
      List.mem_flatMap.mpr ⟨(i, F i), List.mem_map.mpr ⟨i, hi, rfl⟩, by simpa [he] using hq⟩
    rw [h] at this; cases this
  simpa using this

end ListHelpers

theorem mem_qs_of {n : ℕ} {T : Tower n} (b0 : Lvl n) (l : List ℤ) (F : ℤ → RdeOutX T) (i : ℤ) (hi : i ∈ l)
    (qs : List (PLDQ T)) (hF : F i = .undecided qs) (q₀ : PLDQ T) (hq : q₀ ∈ qs) :
    q₀.lift (.exp b0) ∈ (l.map fun i => (i, F i)).flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => [] :=
  List.mem_flatMap.mpr ⟨(i, F i), List.mem_map.mpr ⟨i, hi, rfl⟩, by
    simp only [hF]; exact List.mem_map.mpr ⟨q₀, hq, rfl⟩⟩

theorem sum_sort_map {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (g : ℤ → M) :
    ((s.sort (· ≤ ·)).map g).sum = ∑ i ∈ s, g i := by
  rw [(List.Perm.map g (Finset.sort_perm_toList s _)).sum_eq, Finset.sum_map_toList]

section StepCases
variable {n : ℕ} (T : Tower n) (b0 : Lvl n) (down : Lvl n → RunResU T) (f : Lvl (n + 1))

theorem stepExpUWith_no_cases (h : stepExpUWith orc T b0 down f = .no) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b0) (fun R => [R]) (ofL f) = .no ∨
      ∃ v₀ logs roots s a, expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a ∧
        (down (a 0) = .no ∨ ∃ i ∈ s, rdeXWith orc T ((i : Lvl n) * T.D b0) (a i) = .no) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => exact Or.inl rfl
  | err => unfold stepExpUWith at h; simp only [hs] at h; cases h
  | ok v₀ logs roots s a =>
    right
    refine ⟨v₀, logs, roots, s, a, rfl, ?_⟩
    unfold stepExpUWith at h
    simp only [hs] at h
    have key : ∀ (hb : ((List.map (fun (i : ℤ) => (i, rdeXWith orc T ((i : Lvl n) * T.D b0) (a i)))
        (s.sort fun x1 x2 => x1 ≤ x2)).any fun r => match r.2 with | .no => true | _ => false) = true),
        ∃ i ∈ s, rdeXWith orc T ((i : Lvl n) * T.D b0) (a i) = .no := fun hb => by
      obtain ⟨i, hi, he⟩ := any_no_true _ _ hb
      exact ⟨i, (Finset.mem_sort _).mp hi, he⟩
    split_ifs at h with h1 h2
    all_goals first
      | exact Or.inr (key (by assumption))
      | (split at h <;> first | (cases h; done) | exact Or.inl ‹_› | exact Or.inr (key (by assumption)))

theorem stepExpUWith_undec_cases (qs' : List (PLDQ (T.snoc (.exp b0))))
    (h : stepExpUWith orc T b0 down f = .undecided qs') :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∃ v₀ logs roots s a, expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a ∧
      ((∃ qd, down (a 0) = .undecided qd ∧ (∀ q₀ ∈ qd, q₀.lift (.exp b0) ∈ qs') ∧
          (qd ≠ [] → qs' ≠ [])) ∨
        (∃ i ∈ s, ∃ qsi, rdeXWith orc T ((i : Lvl n) * T.D b0) (a i) = .undecided qsi ∧ qsi ≠ [] ∧
          ∀ q₀ ∈ qsi, q₀.lift (.exp b0) ∈ qs')) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpUWith at h; simp only [hs] at h; cases h
  | err => unfold stepExpUWith at h; simp only [hs] at h; cases h
  | ok v₀ logs roots s a =>
    refine ⟨v₀, logs, roots, s, a, rfl, ?_⟩
    unfold stepExpUWith at h
    simp only [hs] at h
    split_ifs at h with h1 h2 h3
    · split at h <;> cases h
    · obtain ⟨i, hi, qsi, hF, q₀, hq₀, -⟩ := qs_ne_nil b0 _ _ h3
      refine Or.inr ⟨i, (Finset.mem_sort _).mp hi, qsi, hF, List.ne_nil_of_mem hq₀, fun q hq => ?_⟩
      have hm := mem_qs_of b0 _ (fun (i : ℤ) => rdeXWith orc T ((i : Lvl n) * T.D b0) (a i)) i hi qsi hF q hq
      split at h <;> cases h
      · exact List.mem_append_left _ hm
      · exact hm
    · split at h <;> try (cases h; done)
      rename_i qd hd
      cases h
      refine Or.inl ⟨qd, hd, fun q₀ hq₀ => List.mem_append_right _ (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩),
        fun hqd => ?_⟩
      obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hqd
      exact List.ne_nil_of_mem (List.mem_append_right _ (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩))

theorem stepExpUWith_int_cases (hNE : ∀ g g' qs, rdeXWith orc T g g' = .undecided qs → qs ≠ [])
    (V : Lvl (n + 1)) (L : List (ℚ × Lvl (n + 1))) (R : List (RootSumX (n + 1)))
    (h : stepExpUWith orc T b0 down f = .int V L R) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∃ v₀ logs roots s a v' logs' roots', ∃ y : ℤ → Lvl n,
      expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a ∧
      down (a 0) = .int v' logs' roots' ∧
      (∀ i ∈ s, rdeXWith orc T ((i : Lvl n) * T.D b0) (a i) = .sol (y i)) ∧
      V = toL (v₀ + ∑ i ∈ s, Frac.C (y i) * Frac.X ^ i + Frac.C v') ∧
      L = logs ++ logs'.map (fun cu => (cu.1, Frac.C cu.2)) ∧
      R = roots ++ roots'.map (RootSumG.map Frac.C) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpUWith at h; simp only [hs] at h; cases h
  | err => unfold stepExpUWith at h; simp only [hs] at h; cases h
  | ok v₀ logs roots s a =>
    unfold stepExpUWith at h
    simp only [hs] at h
    split_ifs at h with h1 h2 h3
    · split at h <;> exact nomatch h
    · split at h <;> exact nomatch h
    split at h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    rename_i v' logs' roots' hd
    injection h with hV hL hR
    subst hL hR
    let F : ℤ → RdeOutX T := fun (i : ℤ) => rdeXWith orc T ((i : Lvl n) * T.D b0) (a i)
    let y : ℤ → Lvl n := fun i => match F i with | .sol y => y | _ => 0
    have hsol : ∀ i ∈ s, F i = .sol (y i) := by
      intro i hi
      have hi' : i ∈ s.sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
      have e1 := any_err_false' _ F h1 i hi'
      have e2 := any_no_false _ F h2 i hi'
      have e3 := qs_nil b0 _ F h3 i hi'
      simp only [y]
      cases hF : F i with
      | sol z => rfl
      | no => exact absurd hF e2
      | err => exact absurd hF e1
      | undecided qs => exact absurd (e3 qs hF) (hNE _ _ qs hF)
    refine ⟨v₀, logs, roots, s, a, v', logs', roots', y, rfl, hd, hsol, ?_, rfl, rfl⟩
    rw [← hV, List.map_map, sum_sort_map (M := Frac (Lvl n))]
    apply congrArg toL
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Function.comp_apply]
    have := hsol i hi
    simp only [F] at this
    simp only [this]

end StepCases


section NE
variable {A Q : Type*}

theorem all_NE : ∀ (l : List (Ans3 A Q)), (∀ x ∈ l, ∀ qs, x = .undecided qs → qs ≠ []) →
    ∀ qs, Ans3.all l = .undecided qs → qs ≠ []
  | [], _, qs, h => by simp [Ans3.all] at h
  | x :: l, hl, qs, h => by
    have ih := all_NE l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx := hl x List.mem_cons_self
    cases x <;> cases hal : Ans3.all l <;> simp [Ans3.all, hal] at h
    · subst h; exact ih _ hal
    · subst h; exact hx _ rfl
    · subst h; rename_i q₁ q₂
      exact fun he => hx q₁ rfl (List.append_eq_nil_iff.mp he).1

theorem map_NE {B : Type*} (g : A → B) (x : Ans3 A Q) (hx : ∀ qs, x = .undecided qs → qs ≠ []) :
    ∀ qs, x.map g = .undecided qs → qs ≠ [] := by
  intro qs h; cases x <;> simp [Ans3.map] at h; subst h; exact hx _ rfl

theorem finishWith_NE {Q : Type} {K : Type} [Field K] [DecidableEq K] (pend : List Q) (o : SolOutU (Poly K) Q)
    (ho : ∀ qs, o = .undecided qs → qs ≠ []) :
    ∀ qs, finishWith pend o = .undecided qs → qs ≠ [] := by
  intro qs h
  cases o with
  | no => simp only [finishWith] at h; split_ifs at h with hp; cases h; exact hp
  | undecided qs' =>
    simp only [finishWith] at h; cases h
    exact fun he => ho qs' rfl (List.append_eq_nil_iff.mp he).2
  | sol q => simp [finishWith] at h
  | reject => simp [finishWith] at h

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

theorem spdeLoop_NE (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (ht : ∀ b c m qs, term b c m = .undecided qs → qs ≠ []) :
    ∀ fuel a b c n qs, spdeLoop tp term fuel a b c n = .undecided qs → qs ≠ []
  | 0, a, b, c, n, qs, h => by simp [spdeLoop] at h
  | fuel + 1, a, b, c, n, qs, h => by
    unfold spdeLoop at h
    dsimp only at h
    split_ifs at h
    all_goals first
      | (simp at h; done)
      | exact ht _ _ _ _ h
      | (split at h <;> first
         | exact SolOutU.noConfusion h
         | (simp at h; done)
         | exact spdeLoop_NE tp term ht fuel _ _ _ _ _ h)

theorem cancelExpLoopX_NE (η₀ b : K) (rde : K → K → Ans3 K Q)
    (hr : ∀ x y qs, rde x y = .undecided qs → qs ≠ []) :
    ∀ fuel c n acc qs, cancelExpLoopX η₀ b rde fuel c n acc = .undecided qs → qs ≠ []
  | 0, c, n, acc, qs, h => by simp [cancelExpLoopX] at h
  | fuel + 1, c, n, acc, qs, h => by
    unfold cancelExpLoopX at h
    split_ifs at h
    split at h
    · split_ifs at h
      exact cancelExpLoopX_NE η₀ b rde hr fuel _ _ _ _ h
    · cases h
    · cases h; exact hr _ _ _ ‹_›

theorem cancelExpStageX_NE (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (intAns : Ans3 (Poly K) Q) (rde : K → K → Ans3 K Q) (c : Poly K) (n : ℤ)
    (hi : ∀ qs, intAns = .undecided qs → qs ≠ []) (hr : ∀ x y qs, rde x y = .undecided qs → qs ≠ []) :
    ∀ qs, cancelExpStageX ask η₀ b ansb intAns rde c n = .undecided qs → qs ≠ [] := by
  intro qs h
  unfold cancelExpStageX at h
  split at h
  · split_ifs at h
    split at h
    · split_ifs at h
    · cases h
    · cases h; exact hi _ rfl
  · exact cancelExpLoopX_NE η₀ b rde hr _ _ _ _ _ h
  · split at h
    · cases h; simp
    · cases h; simp
    · exact cancelExpLoopX_NE η₀ b rde hr _ _ _ _ _ h

theorem intExpX_NE (η₀ b : K) (m : ℤ) (z : K) (rde : K → K → Ans3 K Q) (deriv : K → Ans3 K Q)
    (c : Poly K) (n : ℤ) (hr : ∀ x y qs, rde x y = .undecided qs → qs ≠ [])
    (hd : ∀ x qs, deriv x = .undecided qs → qs ≠ []) :
    ∀ qs, intExpX η₀ b m z rde deriv c n = .undecided qs → qs ≠ [] := by
  intro qs h
  unfold intExpX at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · cases h
    refine all_NE _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ _ _ hq

theorem cancelExpZeroX_NE (η₀ : K) (rde : K → K → Ans3 K Q) (deriv : K → Ans3 K Q)
    (c : Poly K) (n : ℤ) (hr : ∀ x y qs, rde x y = .undecided qs → qs ≠ [])
    (hd : ∀ x qs, deriv x = .undecided qs → qs ≠ []) :
    ∀ qs, cancelExpZeroX η₀ rde deriv c n = .undecided qs → qs ≠ [] := by
  intro qs h
  unfold cancelExpZeroX at h
  split_ifs at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · cases h
    refine all_NE _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ _ _ hq

end NE

macro "ne_step" h:ident : tactic =>
  `(tactic| first | (simp at $h:ident; done) | (extract_lets at $h:ident) | split_ifs at $h:ident | split at $h:ident)

macro "ne_step2" h:ident : tactic =>
  `(tactic| first | (simp at $h:ident; done) | (simp only at $h:ident) | split_ifs at $h:ident | split at $h:ident)

theorem rdeBase_NE (f g : Lvl 0) (qs : List (PLDQ Tower.base)) (h : rdeBase f g = .undecided qs) :
    qs ≠ [] := by
  unfold rdeBase at h
  iterate 10 (all_goals (try ne_step h))
  all_goals
    cases h
    refine spdeLoop_NE _ _ ?_ _ _ _ _ _ _ ‹_›
    intro b c m qs hq
    simp +zetaDelta only at hq
  iterate 6 (all_goals (try ne_step hq))


theorem rdeAns_NE {n : ℕ} {T : Tower n} (s : Step n) (o : RdeOutX T)
    (ho : ∀ qs, o = .undecided qs → qs ≠ []) :
    ∀ qs, rdeAns s o = .undecided qs → qs ≠ [] := by
  intro qs h
  cases o <;> simp [rdeAns] at h
  subst h; simpa using ho _ rfl

theorem derivAns_NE {n : ℕ} {T : Tower n} (s : Step n) (o : Ans3 (Lvl n) (PLDQ T))
    (ho : ∀ qs, o = .undecided qs → qs ≠ []) :
    ∀ qs, derivAns s o = .undecided qs → qs ≠ [] := by
  intro qs h
  cases o <;> simp [derivAns] at h
  subst h; simpa using ho _ rfl

theorem rdeLog_NE {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (f g : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.log u hu))))
    (h : rdeLog T' u hu rdeBelow f g = .undecided qs) : qs ≠ [] := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeLog at h
  iterate 30 (all_goals (try ne_step2 h))
  all_goals
    cases h
    refine spdeLoop_NE _ _ ?_ _ _ _ _ _ _ ‹_›
    intro b c m qs hq
    try simp only at hq
  iterate 20 (all_goals (try ne_step2 hq))

theorem rdeExp_NE {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : ∀ x y qs, rdeBelow x y = .undecided qs → qs ≠ [])
    (hd : ∀ x qs, derivBelow x = .undecided qs → qs ≠ [])
    (f g : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 elem rdeBelow derivBelow f g = .undecided qs) : qs ≠ [] := by
  have hr' := fun x y => rdeAns_NE (.exp b0) _ (hr x y)
  have hd' := fun x => derivAns_NE (.exp b0) _ (hd x)
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeExp at h
  iterate 30 (all_goals (try ne_step h))
  all_goals
    cases h
    refine finishWith_NE _ _ ?_ _ ‹_›
    refine spdeLoop_NE _ _ ?_ _ _ _ _ _
    intro b c m qs hq
    simp +zetaDelta only at hq
  iterate 12 (all_goals (try ne_step hq))
  all_goals first
    | exact cancelExpZeroX_NE _ _ _ _ _ hr' hd' _ hq
    | exact cancelExpStageX_NE _ _ _ _ _ _ _ _ (intExpX_NE _ _ _ _ _ _ _ _ hr' hd') hr' _ hq
    | exact cancelExpStageX_NE _ _ _ _ _ _ _ _ (by simp) hr' _ hq

theorem derivExp_NE {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : ∀ x y qs, rdeBelow x y = .undecided qs → qs ≠ [])
    (hd : ∀ x qs, derivBelow x = .undecided qs → qs ≠ [])
    (γ : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : derivExp T' b0 rdeBelow derivBelow γ = .undecided qs) : qs ≠ [] := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold derivExp at h
  simp only at h
  split at h
  · refine map_NE _ _ (all_NE _ ?_) _ h
    intro x hx qs' hq
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact map_NE _ _ (rdeAns_NE _ _ (hr _ _)) _ hq
    · rw [List.mem_singleton] at hx
      subst hx
      exact map_NE _ _ (derivAns_NE _ _ (hd _)) _ hq
  · cases h
  · cases h
  · cases h

theorem derivLog_NE {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (γ : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.log u hu))))
    (h : derivLog T' u hu rdeBelow γ = .undecided qs) : qs ≠ [] := by
  unfold derivLog at h
  split at h
  · cases h
  · cases h
  · cases h; exact rdeLog_NE T' u hu rdeBelow _ _ _ ‹_›
  · cases h

theorem rdeDWith_NE : ∀ {n : ℕ} (T : Tower n), (∀ f g qs, rdeXWith orc T f g = .undecided qs → qs ≠ []) ∧
    (∀ γ qs, derivXWith orc T γ = .undecided qs → qs ≠ [])
  | 0, .base => ⟨fun f g qs h => rdeBase_NE f g qs h, fun γ qs h => by
      simp only [derivXWith, rdeDWith] at h
      split at h <;> cases h⟩
  | _, .snoc T' (.exp b0) =>
    have ih := rdeDWith_NE T'
    ⟨fun f g qs h => rdeExp_NE T' b0 _ _ _ ih.1 ih.2 f g qs h,
      fun γ qs h => derivExp_NE T' b0 _ _ ih.1 ih.2 γ qs h⟩
  | _, .snoc T' (.log u hu) =>
    ⟨fun f g qs h => rdeLog_NE T' u hu _ f g qs h, fun γ qs h => derivLog_NE T' u hu _ γ qs h⟩

theorem rdeXWith_NE {n : ℕ} (T : Tower n) (f g : Lvl n) (qs : List (PLDQ T))
    (h : rdeXWith orc T f g = .undecided qs) : qs ≠ [] := (rdeDWith_NE orc T).1 f g qs h



theorem deriv_C_mul_X_zpowR {K : Type} [Field K] [DecidableEq K] [Differential K] (η₀ y : K) (i : ℤ) :
    Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (Frac.C y * Frac.X ^ i) =
      Frac.C (y′ + (i : K) * η₀ * y) * Frac.X ^ i := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, Frac.derivation_X_of_C_mul_X, Frac.derivation_C]
  have hX : (Frac.X : Frac K) ≠ 0 := Frac.X_ne_zero
  simp only [smul_eq_mul, zsmul_eq_mul, map_add, map_mul, map_intCast]
  have : (Frac.X : Frac K) ^ (i - 1) * Frac.X = Frac.X ^ i := by
    rw [zpow_sub_one₀ hX, inv_mul_cancel_right₀ hX]
  linear_combination (Frac.C y * (i : Frac K) * Frac.C η₀) * this


theorem logPartT_logs_any {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]
    [FastResultant K] (fast : Bool) (tp : Poly K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K)
    (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
    (h : logPartT fast tp Rs a B d R = some (logs, roots)) :
    ∃ Rm, readMonic R = some Rm ∧ logs = (Poly.fastRationalRoots (sqfreeQ Rm)).map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU d (a - CompPoly.CPolynomial.C (c : K) * B)))) := by
  unfold logPartT at h
  cases hRm : readMonic R with
  | none => rw [hRm] at h; cases h
  | some Rm =>
    rw [hRm] at h
    simp only at h
    refine ⟨Rm, rfl, ?_⟩
    split_ifs at h with h0 hf
    · cases h; rfl
    · obtain ⟨rss, -, hr⟩ := Option.map_eq_some_iff.mp h
      cases hr; rfl
    · obtain ⟨rss, -, hr⟩ := Option.map_eq_some_iff.mp h
      cases hr; rfl

theorem xI_logs_ne_zero {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]
    [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (tp : Poly K) (f : Frac K) (Rm : Poly ℚ) (hRm : readMonic (xI tp f).2.2.2 = some Rm) :
    ∀ cu ∈ (Poly.fastRationalRoots (sqfreeQ Rm)).map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU (xI tp f).2.2.1
        ((xI tp f).1 - CompPoly.CPolynomial.C (c : K) * (xI tp f).2.1)))),
      cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  obtain ⟨-, -, -, hRq0, -⟩ := xI_data hread tp f Rm hRm
  have hd0 : CompPoly.CPolynomial.toPoly (xI tp f).2.2.1 ≠ 0 := by
    have := xI_den_monic tp f
    intro h0
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly, h0, Polynomial.leadingCoeff_zero] at this
    exact zero_ne_one this
  intro cu hcu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcu
  refine ⟨fun h0 => hRq0 ?_, fun h0 => ?_⟩
  · have hc0 : c = 0 := h0
    have := Poly.mem_fastRationalRoots hc
    rw [hc0] at this
    rw [CompPoly.CPolynomial.eval_toPoly]; exact this
  · have h0' : Frac.mk (RatFn.ofPoly (CompPoly.CPolynomial.gcdU (xI tp f).2.2.1
        ((xI tp f).1 - CompPoly.CPolynomial.C (c : K) * (xI tp f).2.1))) = 0 := h0
    have hT := congrArg Frac.toRF h0'
    rw [Frac.toRF_mk, RatFn.toRatFunc_ofPoly, Frac.toRF_zero, CompPoly.CPolynomial.gcdU_eq,
      CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd] at hT
    have hg := (RatFunc.algebraMap_ne_zero (K := K) (x := normalize (EuclideanDomain.gcd
      (CompPoly.CPolynomial.toPoly (xI tp f).2.2.1) (CompPoly.CPolynomial.toPoly
        ((xI tp f).1 - CompPoly.CPolynomial.C (c : K) * (xI tp f).2.1)))) (by
      rw [Ne, normalize_eq_zero, EuclideanDomain.gcd_eq_zero_iff]; exact fun h' => hd0 h'.1))
    exact hg hT

theorem expLogStage_ok_logs_ne_zero {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] [FastResultant K] (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ Rs f = .ok v₀ logs roots s a) :
    (∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0) ∧
      letI : Differential (Frac K) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      ∀ rs ∈ roots, rootOkG rs = true := by
  have key : ∀ fast, expLogTail (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f
      (Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f.1).1)
      (logPartT fast (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) Rs
        (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).1
        (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.1
        (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.1
        (xI (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f).2.2.2) =
        some (.ok v₀ logs roots s a) → (∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0) ∧
      letI : Differential (Frac K) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      ∀ rs ∈ roots, rootOkG rs = true := by
    intro fast hl
    obtain ⟨logs', roots', s', a', he, hlr, hroots, -⟩ := expLogTail_some _ _ _ _ _ hl
    simp only [LogResE.ok.injEq] at he
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he
    refine ⟨?_, hroots⟩
    obtain ⟨Rm, hRm, rfl⟩ := logPartT_logs_any fast _ Rs _ _ _ _ _ _ hlr
    exact xI_logs_ne_zero hread _ f Rm hRm
  unfold expLogStage at h
  dsimp only at h
  split_ifs at h with hc
  split at h
  · rename_i r hr; subst h; exact key true hr
  · split at h
    · rename_i r hr; subst h; exact key false hr
    · cases h


-- the run (this file's task)

theorem ofRunResG_ne_undecided {n : ℕ} {T : Tower n} (r : RunResG (Lvl n)) (qs : List (PLDQ T)) :
    (ofRunResG r : RunResU T) ≠ .undecided qs := by
  cases r <;> simp [ofRunResG]

theorem runUWith_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) (qs : List (PLDQ T)) :
    runUWith orc T f ≠ .undecided qs := by
  unfold runUWith
  split_ifs
  · match n, T, hT with
    | 0, .base, _ => exact ofRunResG_ne_undecided _ _
    | _, .snoc T' (.log u hu), _ =>
      simp only [runUcoreWith]
      split_ifs
      · exact ofRunResG_ne_undecided _ _
      · simp
  · simp

theorem isLogBelowExpB_iff : {n : ℕ} → (T : Tower n) → (T.isLogBelowExpB = true ↔ T.IsLogBelowExp)
  | 0, .base => by simp [Tower.isLogBelowExpB, Tower.IsLogBelowExp]
  | _, .snoc T (.log _ _) => by
    simp only [Tower.isLogBelowExpB, Tower.IsLogBelowExp]; exact Tower.isLogB_iff T
  | _, .snoc T (.exp _) => by
    simp only [Tower.isLogBelowExpB, Tower.IsLogBelowExp]; exact isLogBelowExpB_iff T

theorem ofRunResG_total {n : ℕ} {T : Tower n} (r : RunResG (Lvl n))
    (h : r ≠ .internalError ∧ r ≠ .notYetImplemented) :
    (ofRunResG r : RunResU T) ≠ .internalError ∧ (ofRunResG r : RunResU T) ≠ .notYetImplemented := by
  cases r <;> simp_all [ofRunResG]

theorem stepExpUWith_total (hc : OracleCorrect orc) {n : ℕ} (T : Tower n) (hT' : T.IsLogBelowExp) (b0 : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b0))) (down : Lvl n → RunResU T)
    (ih : ∀ g, down g ≠ .internalError ∧ down g ≠ .notYetImplemented) (f : Lvl (n + 1)) :
    stepExpUWith orc T b0 down f ≠ .internalError ∧ stepExpUWith orc T b0 down f ≠ .notYetImplemented := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have he := expLogStage_ne_err T hT' hreg.of_snoc b0 hreg f
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpUWith; simp only [hs]; exact ⟨nofun, nofun⟩
  | err => exact absurd hs he
  | ok v₀ logs roots s a =>
    unfold stepExpUWith
    simp only [hs]
    have hd := ih (a 0)
    split_ifs with h1
    all_goals first
      | exact absurd h1 (any_err_false _ (fun (i : ℤ) => rdeXWith orc T ((i : Lvl n) * T.D b0) (a i))
          (fun i _ => rdeXWith_ne_err orc hc T hT' hreg.of_snoc _ _))
      | (split <;> first | exact absurd ‹_› hd.1 | exact absurd ‹_› hd.2 | exact ⟨nofun, nofun⟩)

theorem runUcoreWith_total (hc : OracleCorrect orc) : {n : ℕ} → (T : Tower n) → T.IsLogBelowExp → IsRegularTower T →
    (f : Lvl n) → runUcoreWith orc T f ≠ .internalError ∧ runUcoreWith orc T f ≠ .notYetImplemented
  | 0, .base, _, hreg, f => ofRunResG_total _ (runX_total .base trivial hreg f)
  | _, .snoc T (.log u hu), hT, hreg, f => by
    have hT' : T.IsLogTower := hT
    have hb : T.isLogB = true := (Tower.isLogB_iff T).mpr hT'
    simp only [runUcoreWith, hb, ite_true]
    exact ofRunResG_total _ (runX_total (T.snoc (.log u hu)) hT' hreg f)
  | _, .snoc T (.exp b0), hT, hreg, f => by
    rw [runUcoreWith_exp orc]
    exact stepExpUWith_total orc hc T hT b0 hreg _ (runUcoreWith_total hc T hT hreg.of_snoc) f

theorem runUWith_total (hc : OracleCorrect orc) {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) : runUWith orc T f ≠ .internalError ∧ runUWith orc T f ≠ .notYetImplemented := by
  unfold runUWith
  rw [if_pos ((isLogBelowExpB_iff T).mpr hT)]
  exact runUcoreWith_total orc hc T hT hreg f

theorem exp_hasElem_iff {n : ℕ} (T : Tower n) (b0 : Lvl n) (hreg' : IsRegularTower (T.snoc (.exp b0)))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) (v₀ : Lvl (n + 1))
    (logs : List (ℚ × Lvl (n + 1))) (roots : List (RootSumX (n + 1))) (s : Finset ℤ)
    (a : ℤ → Lvl n)
    (hroots : ∀ rs ∈ roots, rootSumOk (T.snoc (.exp b0)) rs = true)
    (e1 : f = (T.snoc (.exp b0)).D v₀ +
        (logs.map fun cu => (cu.1 : Lvl (n + 1)) * ((T.snoc (.exp b0)).D cu.2 / cu.2)).sum +
        (roots.map (contrib (T.snoc (.exp b0)))).sum +
        ∑ i ∈ insert 0 s, (Lvl.up (a i) : Lvl (n + 1)) * Lvl.t n ^ i) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    letI : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b0))⟩
    (HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f) ↔
      HasElementaryIntegralAnyConstants (MonomialExt (MO C n) (Polynomial.C (emb C n (T.D b0)) * X))
        (∑ i ∈ insert 0 s, algebraMap (MO C n) (MonomialExt (MO C n) (Polynomial.C (emb C n (T.D b0)) * X))
          (emb C n (a i)) * MonomialExt.t ^ i)) := by
  classical
  let _ : Differential (MO C n) := ⟨MD C T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b0))⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have : CharZero (MO C (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
  set η : (MO C n)[X] := Polynomial.C (emb C n (T.D b0)) * X with hη
  have hDeq : ∀ x : MO C (n + 1), MD C (T.snoc (.exp b0)) x =
      monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n)) η) x := fun x => by
    change monomialDerivation (RatFunc.C (emb C n (T.D b0)) * RatFunc.X) x = _
    rw [hη, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  let e : MO C (n + 1) ≃+* MonomialExt (MO C n) η := RingEquiv.refl (RatFunc (MO C n))
  have he : ∀ x, e (x′) = (e x)′ := hDeq
  have hcongr := hasElementaryIntegralAnyConstants_congr e he (constantsAlgClosed_MO hreg' C)
  -- the polynomial part in the model
  set P : Lvl (n + 1) := ∑ i ∈ insert 0 s, (Lvl.up (a i) : Lvl (n + 1)) * Lvl.t n ^ i with hP
  have hPe : e (emb C (n + 1) P) = ∑ i ∈ insert 0 s,
      algebraMap (MO C n) (MonomialExt (MO C n) η) (emb C n (a i)) * MonomialExt.t ^ i := by
    simp only [hP, map_sum, map_mul, map_zpow₀, emb_up, emb_t]
    rfl
  rw [← hPe, ← hcongr]
  -- the stages' identity in the model
  have h1 := congrArg (emb C (n + 1)) e1
  rw [map_add, map_add, map_add, emb_D, map_list_sum, map_list_sum, List.map_map, List.map_map] at h1
  have hl : ∀ cu ∈ logs, (emb C (n + 1) ∘ fun cu : ℚ × Lvl (n + 1) =>
      (cu.1 : Lvl (n + 1)) * ((T.snoc (.exp b0)).D cu.2 / cu.2)) cu =
      (cu.1 : MO C (n + 1)) * Differential.logDeriv (emb C (n + 1) cu.2) := fun cu _ => by
    simp only [Function.comp_apply, map_mul, map_ratCast, map_div₀, emb_D, Differential.logDeriv]
    rfl
  rw [List.map_congr_left hl] at h1
  rw [List.map_congr_left (f := ⇑(emb C (n + 1)) ∘ contrib (T.snoc (.exp b0))) (fun rs hrs => contrib_sound (T.snoc (.exp b0)) rs (hroots rs hrs) C)] at h1
  have hP' : emb C (n + 1) P = emb C (n + 1) f - (emb C (n + 1) v₀)′ -
      (logs.map fun cu => (cu.1 : MO C (n + 1)) * Differential.logDeriv (emb C (n + 1) cu.2)).sum -
      (roots.map fun rs =>
        ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
          algebraMap C (MO C (n + 1)) α * Differential.logDeriv
            (((CompPoly.CPolynomial.toPoly rs.S).map (emb C (n + 1))).eval
              (algebraMap C (MO C (n + 1)) α))).sum := by
    rw [h1]
    show _ = MD C (T.snoc (.exp b0)) (emb C (n + 1) v₀) + _ + _ + _ -
      MD C (T.snoc (.exp b0)) (emb C (n + 1) v₀) - _ - _
    ring
  rw [hP']
  have hconst : ∀ c : C, (algebraMap C (MO C (n + 1)) c)′ = 0 := fun c => MD_algC C _ c
  rw [hasElemAny_sub_listSum _ _ _ fun rs _ X => hasElemAny_sub_finset X _ _ _ fun α => hconst α]
  rw [hasElemAny_sub_listSum _ _ _ fun cu _ X =>
    hasElemAny_sub_logDeriv' X (cu.1 : MO C (n + 1)) _ (deriv_ratCast' _)]
  exact (hasElemAny_sub_deriv (F := MO C (n + 1)) _ _).symm


theorem exp_step_no {n : ℕ} (T : Tower n) (b0 : Lvl n) (hreg' : IsRegularTower (T.snoc (.exp b0)))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) {v₀ : Frac (Lvl n)}
    {logs : List (ℚ × Frac (Lvl n))} {roots : List (RootSumG (Frac (Lvl n)))} {s : Finset ℤ}
    {a : ℤ → Lvl n}
    (hs : letI : Differential (Lvl n) := ⟨T.D⟩
      expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a)
    (hcase : (∃ i ∈ s, ¬ ∃ y : Lvl n, T.D y + ((i : Lvl n) * T.D b0) * y = a i) ∨
      (letI : Differential (MO C n) := ⟨MD C T⟩;
        ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n (a 0)))) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b0))⟩
    ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f) := by
  classical
  let _ : Differential (Lvl n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MD C T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b0))⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  obtain ⟨-, hroots⟩ := expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound n x q hx) _ _ _ hs
  have e1 := expLogStage_ok_eq _ _ _ hs
  have h0 := expLogStage_ok_zero _ _ _ hs
  rw [exp_hasElem_iff T b0 hreg' C f v₀ logs roots s a hroots e1]
  have hη := not_isLogDerivRadical_emb T b0 hreg' C
  have hCF := constantsAlgClosed_MO hreg'.of_snoc C
  have hb : emb C n (T.D b0) = (emb C n b0)′ := emb_D C T b0
  have hno : ∀ i ∈ s, (¬ ∃ v : MO C n, v′ + (i : MO C n) * emb C n (T.D b0) * v = emb C n (a i)) →
      ¬ HasElementaryIntegralAnyConstants
        (MonomialExt (MO C n) (Polynomial.C (emb C n (T.D b0)) * X))
        (∑ i ∈ insert 0 s, algebraMap (MO C n)
          (MonomialExt (MO C n) (Polynomial.C (emb C n (T.D b0)) * X)) (emb C n (a i)) *
            MonomialExt.t ^ i) := fun i hi hn =>
    expPoly_no _ hη hCF s (fun i => emb C n (a i)) i hi (ne_of_mem_of_not_mem hi h0) hn
  rcases hcase with ⟨i, hi, hn⟩ | ha0
  · apply hno i hi
    rintro ⟨v, hv⟩
    apply hn
    apply (rde_baseChange T hreg'.of_snoc C _ _).mp
    refine ⟨v, ?_⟩
    rw [map_mul, map_intCast]
    exact hv
  · by_cases hall : ∀ i ∈ s, ∃ v : MO C n, v′ + (i : MO C n) * emb C n (T.D b0) * v = emb C n (a i)
    · choose v hv using hall
      let v' : ℤ → MO C n := fun i => if h : i ∈ s then v i h else 0
      have hv' : ∀ i ∈ s, (v' i)′ + (i : MO C n) * emb C n (T.D b0) * v' i = emb C n (a i) :=
        fun i hi => by simp only [v', dif_pos hi]; exact hv i hi
      rw [expPoly_a0_of_eq_deriv _ hη hCF (emb C n b0) hb s _ v' h0 hv']
      exact ha0
    · push Not at hall
      obtain ⟨i, hi, hn⟩ := hall
      exact hno i hi (by push Not; exact hn)


theorem runUcoreWith_no (hc : OracleCorrect orc) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] : ∀ {n : ℕ} (T : Tower n),
    T.IsLogBelowExp → IsRegularTower T → ∀ (f : Lvl n), runUcoreWith orc T f = .no →
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)
  | 0, .base, _, hreg, f, h => by
    change ofRunResG (runX .base f) = _ at h
    cases hr : runX .base f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;> try cases h
    exact runX_no .base trivial hreg f hr C
  | _, .snoc T (.log u hu), hT, hreg, f, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    · cases hr : runX (T.snoc (.log u hu)) f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;>
        try cases h
      exact runX_no (T.snoc (.log u hu)) hT hreg f hr C
  | _, .snoc T (.exp b0), hT, hreg, f, h => by
    have hT' : T.IsLogBelowExp := hT
    rw [runUcoreWith_exp orc] at h
    rcases stepExpUWith_no_cases orc T b0 _ f h with hs | ⟨v₀, logs, roots, s, a, hs, hd | ⟨i, hi, hi'⟩⟩
    · exact expLogStage_no T hreg.of_snoc b0 hreg f C hs
    · exact exp_step_no T b0 hreg C f hs (Or.inr (runUcoreWith_no hc C T hT' hreg.of_snoc (a 0) hd))
    · exact exp_step_no T b0 hreg C f hs
        (Or.inl ⟨i, hi, rdeXWith_no orc hc T hT' hreg.of_snoc _ _ hi'⟩)

theorem runUWith_no (hc : OracleCorrect orc) {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (h : runUWith orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := by
  unfold runUWith at h
  rw [if_pos ((isLogBelowExpB_iff T).mpr hT)] at h
  exact runUcoreWith_no orc hc C T hT hreg f h

theorem runUcoreWith_undecided (hc : OracleCorrect orc) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∀ {n : ℕ} (T : Tower n), T.IsLogBelowExp → IsRegularTower T → ∀ (f : Lvl n)
    (qs : List (PLDQ T)), runUcoreWith orc T f = .undecided qs →
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Good) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f))
  | 0, .base, _, _, f, qs, h => absurd h (ofRunResG_ne_undecided _ _)
  | _, .snoc T (.log u hu), _, _, f, qs, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    · exact absurd h (ofRunResG_ne_undecided _ _)
  | _, .snoc T (.exp b0), hT, hreg, f, qs, h => by
    have hT' : T.IsLogBelowExp := hT
    rw [runUcoreWith_exp orc] at h
    obtain ⟨v₀, logs, roots, s, a, hs, hcase⟩ := stepExpUWith_undec_cases orc T b0 _ f qs h
    rcases hcase with ⟨qd, hd, hsub, hne⟩ | ⟨i, hi, qsi, hF, hqsi, hsub⟩
    · have ih := runUcoreWith_undecided hc C T hT' hreg.of_snoc (a 0) qd hd
      refine ⟨hne ih.1, fun hq => ?_⟩
      refine exp_step_no T b0 hreg C f hs (Or.inr (ih.2 fun q₀ hq₀ hh => ?_))
      exact hq _ (hsub q₀ hq₀) ((good_lift _ q₀).mpr hh)
    · obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hqsi
      refine ⟨List.ne_nil_of_mem (hsub q₀ hq₀), fun hq => ?_⟩
      have hu := (rdeXWith_undecided_good orc hc T hT' hreg.of_snoc _ _ qsi hF).2
        (fun q hq' hh => hq _ (hsub q hq') ((good_lift _ q).mpr hh))
      exact exp_step_no T b0 hreg C f hs (Or.inl ⟨i, hi, hu⟩)

theorem runUWith_undecided (hc : OracleCorrect orc) {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (qs : List (PLDQ T))
    (h : runUWith orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Good) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := by
  unfold runUWith at h
  rw [if_pos ((isLogBelowExpB_iff T).mpr hT)] at h
  exact runUcoreWith_undecided orc hc C T hT hreg f qs h

theorem stepExpUWith_int_check {n : ℕ} (T : Tower n) (b0 : Lvl n) (down : Lvl n → RunResU T)
    (hdown : ∀ g v' l' r', down g = .int v' l' r' → checkTowerIntegral T g (certOf v' l' r') = true)
    (f : Lvl (n + 1)) (V : Lvl (n + 1)) (L : List (ℚ × Lvl (n + 1))) (R : List (RootSumX (n + 1)))
    (h : stepExpUWith orc T b0 down f = .int V L R) :
    checkTowerIntegral (T.snoc (.exp b0)) f (certOf V L R) = true := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  obtain ⟨v₀, logs, roots, s, a, v', logs', roots', y, hs, hd, hsol, rfl, rfl, rfl⟩ :=
    stepExpUWith_int_cases orc T b0 down f (fun g g' qs h => rdeXWith_NE orc T g g' qs h) V L R h
  have hc := checkTowerIntegral_up (.exp b0) _ (hdown _ _ _ _ hd)
  unfold checkTowerIntegral TowerIntegralCert.up certOf at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hl', hr'⟩, e2⟩ := hc
  obtain ⟨hlogs, hroots⟩ :=
    expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound n x q hx) _ _ _ hs
  have e1 := expLogStage_ok_eq _ _ _ hs
  have hy : ∀ i ∈ s, T.D (y i) + ((i : Lvl n) * T.D b0) * y i = a i :=
    fun i hi => rdeXWith_sol orc T _ _ _ (hsol i hi)
  unfold checkTowerIntegral certOf
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨List.all_eq_true.mpr fun cu hcu => ?_, List.all_eq_true.mpr fun rs hrs => ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases List.mem_append.mp hcu with hcu | hcu
    · exact hlogs cu hcu
    · exact hl' cu hcu
  · rcases List.mem_append.mp hrs with hrs | hrs
    · exact hroots rs hrs
    · exact hr' rs hrs
  · let D' : Derivation ℤ (Frac (Lvl n)) (Frac (Lvl n)) :=
      Frac.derivation (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X)
    have h0 := expLogStage_ok_zero _ _ _ hs
    have e1' : (ofL f : Frac (Lvl n)) = D' v₀ +
        (logs.map fun cu => (cu.1 : Frac (Lvl n)) * (D' cu.2 / cu.2)).sum +
        (roots.map contribG).sum + ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i := e1
    have e2' : (Frac.C (a 0) : Frac (Lvl n)) = D' (Frac.C v') +
        ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (Lvl n)))).map
          fun cu => (cu.1 : Frac (Lvl n)) * (D' cu.2 / cu.2)).sum +
        ((roots'.map (RootSumG.map Frac.C)).map contribG).sum := e2
    have e3 : D' (∑ i ∈ s, Frac.C (y i) * Frac.X ^ i) = ∑ i ∈ s, Frac.C (a i) * Frac.X ^ i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [deriv_C_mul_X_zpowR, ← hy i hi]
      rfl
    have hP : ∑ i ∈ insert 0 s, (Frac.C (a i) : Frac (Lvl n)) * Frac.X ^ i =
        Frac.C (a 0) + ∑ i ∈ s, Frac.C (a i) * Frac.X ^ i := by
      rw [Finset.sum_insert h0, zpow_zero, mul_one]
    show (ofL f : Frac (Lvl n)) = D' (v₀ + ∑ i ∈ s, Frac.C (y i) * Frac.X ^ i + Frac.C v') +
        ((logs ++ logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (Lvl n)))).map
          fun cu => (cu.1 : Frac (Lvl n)) * (D' cu.2 / cu.2)).sum +
        ((roots ++ roots'.map (RootSumG.map Frac.C)).map contribG).sum
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_add, map_add, e3]
    rw [hP] at e1'
    linear_combination e1' + e2'

theorem runUcoreWith_int_check : {n : ℕ} → (T : Tower n) → (f v : Lvl n) →
    (logs : List (ℚ × Lvl n)) → (roots : List (RootSumX n)) → runUcoreWith orc T f = .int v logs roots →
    checkTowerIntegral T f (certOf v logs roots) = true
  | 0, .base, f, v, logs, roots, h => by
    change ofRunResG (runX .base f) = _ at h
    cases hr : runX .base f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;> try cases h
    exact runX_int_check _ _ _ _ _ hr
  | _, .snoc T (.log u hu), f, v, logs, roots, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    · cases hr : runX (T.snoc (.log u hu)) f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;>
        try cases h
      exact runX_int_check _ _ _ _ _ hr
  | _, .snoc T (.exp b0), f, v, logs, roots, h => by
    rw [runUcoreWith_exp orc] at h
    exact stepExpUWith_int_check orc T b0 _ (runUcoreWith_int_check T) f v logs roots h

theorem runUWith_int_check {n : ℕ} (T : Tower n) (f v : Lvl n) (logs : List (ℚ × Lvl n))
    (roots : List (RootSumX n)) (h : runUWith orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := by
  unfold runUWith at h
  split_ifs at h
  exact runUcoreWith_int_check orc T f v logs roots h


/-! ## `risch`'s run (`expFam`): the signed-off statements, as instances -/

theorem rdeX_NE {n : ℕ} (T : Tower n) (f g : Lvl n) (qs : List (PLDQ T))
    (h : rdeX T f g = .undecided qs) : qs ≠ [] := rdeXWith_NE expFam T f g qs h

theorem runU_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) (qs : List (PLDQ T)) :
    runU T f ≠ .undecided qs := runUWith_logTower expFam T hT f qs

theorem runU_total {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) : runU T f ≠ .internalError ∧ runU T f ≠ .notYetImplemented :=
  runUWith_total expFam expFam_oracleCorrect T hT hreg f

theorem runU_no {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (h : runU T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) :=
  runUWith_no expFam expFam_oracleCorrect T hT hreg f C h

theorem runU_undecided {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (qs : List (PLDQ T))
    (h : runU T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) :=
  let h' := runUWith_undecided expFam expFam_oracleCorrect T hT hreg f C qs h
  ⟨h'.1, fun hall => h'.2 fun q hq hg => hall q hq (PLDQ.holds_of_good hg)⟩

theorem runU_int_check {n : ℕ} (T : Tower n) (f v : Lvl n) (logs : List (ℚ × Lvl n))
    (roots : List (RootSumX n)) (h : runU T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true :=
  runUWith_int_check expFam T f v logs roots h

end Risch.Exp

