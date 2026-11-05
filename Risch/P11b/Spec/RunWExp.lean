import Risch.P11b.Spec.RunW
import Risch.Exp.Spec.RunU

/-!
# P11b: the run's exp step with a given coefficient RDE (`stepExpR`)

`stepExpR` is P11a's `stepExpUWith` with the coefficient RDE `rdeXWith orc T'` replaced by any
`rde`. The case analyses (`stepExpR_no_cases`, `stepExpR_undec_cases`, `stepExpR_int_cases`) and
the certificate check (`stepExpR_int_check`) are P11a's proofs with `rde` in place of
`rdeXWith orc T'`.
-/

universe u

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section StepCases

variable {n : ℕ} (T : Tower n) (b0 : Lvl n) (rde : Lvl n → Lvl n → RdeOutX T)
  (down : Lvl n → RunResU T) (f : Lvl (n + 1))

theorem stepExpR_no_cases (h : stepExpR T b0 rde down f = .no) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b0) (fun R => [R]) (ofL f) = .no ∨
      ∃ v₀ logs roots s a, expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a ∧
        (down (a 0) = .no ∨ ∃ i ∈ s, rde ((i : Lvl n) * T.D b0) (a i) = .no) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => exact Or.inl rfl
  | err => unfold stepExpR at h; simp only [hs] at h; cases h
  | ok v₀ logs roots s a =>
    right
    refine ⟨v₀, logs, roots, s, a, rfl, ?_⟩
    unfold stepExpR at h
    simp only [hs] at h
    have key : ∀ (hb : ((List.map (fun (i : ℤ) => (i, rde ((i : Lvl n) * T.D b0) (a i)))
        (s.sort fun x1 x2 => x1 ≤ x2)).any fun r => match r.2 with | .no => true | _ => false) = true),
        ∃ i ∈ s, rde ((i : Lvl n) * T.D b0) (a i) = .no := fun hb => by
      obtain ⟨i, hi, he⟩ := any_no_true _ _ hb
      exact ⟨i, (Finset.mem_sort _).mp hi, he⟩
    split_ifs at h with h1 h2
    all_goals first
      | exact Or.inr (key (by assumption))
      | (split at h <;> first | (cases h; done) | exact Or.inl ‹_› | exact Or.inr (key (by assumption)))

theorem stepExpR_undec_cases (qs' : List (PLDQ (T.snoc (.exp b0))))
    (h : stepExpR T b0 rde down f = .undecided qs') :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∃ v₀ logs roots s a, expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a ∧
      ((∃ qd, down (a 0) = .undecided qd ∧ (∀ q₀ ∈ qd, q₀.lift (.exp b0) ∈ qs') ∧
          (qd ≠ [] → qs' ≠ [])) ∨
        (∃ i ∈ s, ∃ qsi, rde ((i : Lvl n) * T.D b0) (a i) = .undecided qsi ∧ qsi ≠ [] ∧
          ∀ q₀ ∈ qsi, q₀.lift (.exp b0) ∈ qs')) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpR at h; simp only [hs] at h; cases h
  | err => unfold stepExpR at h; simp only [hs] at h; cases h
  | ok v₀ logs roots s a =>
    refine ⟨v₀, logs, roots, s, a, rfl, ?_⟩
    unfold stepExpR at h
    simp only [hs] at h
    split_ifs at h with h1 h2 h3
    · split at h <;> cases h
    · obtain ⟨i, hi, qsi, hF, q₀, hq₀, -⟩ := qs_ne_nil b0 _ _ h3
      refine Or.inr ⟨i, (Finset.mem_sort _).mp hi, qsi, hF, List.ne_nil_of_mem hq₀, fun q hq => ?_⟩
      have hm := mem_qs_of b0 _ (fun (i : ℤ) => rde ((i : Lvl n) * T.D b0) (a i)) i hi qsi hF q hq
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

theorem stepExpR_int_cases (hNE : ∀ g g' qs, rde g g' = .undecided qs → qs ≠ [])
    (V : Lvl (n + 1)) (L : List (ℚ × Lvl (n + 1))) (R : List (RootSumX (n + 1)))
    (h : stepExpR T b0 rde down f = .int V L R) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∃ v₀ logs roots s a v' logs' roots', ∃ y : ℤ → Lvl n,
      expLogStage (T.D b0) (fun R => [R]) (ofL f) = .ok v₀ logs roots s a ∧
      down (a 0) = .int v' logs' roots' ∧
      (∀ i ∈ s, rde ((i : Lvl n) * T.D b0) (a i) = .sol (y i)) ∧
      V = toL (v₀ + ∑ i ∈ s, Frac.C (y i) * Frac.X ^ i + Frac.C v') ∧
      L = logs ++ logs'.map (fun cu => (cu.1, Frac.C cu.2)) ∧
      R = roots ++ roots'.map (RootSumG.map Frac.C) := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  cases hs : expLogStage (T.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpR at h; simp only [hs] at h; cases h
  | err => unfold stepExpR at h; simp only [hs] at h; cases h
  | ok v₀ logs roots s a =>
    unfold stepExpR at h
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
    let F : ℤ → RdeOutX T := fun (i : ℤ) => rde ((i : Lvl n) * T.D b0) (a i)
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

theorem stepExpR_int_check {n : ℕ} (T : Tower n) (b0 : Lvl n) (rde : Lvl n → Lvl n → RdeOutX T)
    (hNE : ∀ g g' qs, rde g g' = .undecided qs → qs ≠ [])
    (hrsol : ∀ g g' y, rde g g' = .sol y → T.D y + g * y = g') (down : Lvl n → RunResU T)
    (hdown : ∀ g v' l' r', down g = .int v' l' r' → checkTowerIntegral T g (certOf v' l' r') = true)
    (f : Lvl (n + 1)) (V : Lvl (n + 1)) (L : List (ℚ × Lvl (n + 1))) (R : List (RootSumX (n + 1)))
    (h : stepExpR T b0 rde down f = .int V L R) :
    checkTowerIntegral (T.snoc (.exp b0)) f (certOf V L R) = true := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  obtain ⟨v₀, logs, roots, s, a, v', logs', roots', y, hs, hd, hsol, rfl, rfl, rfl⟩ :=
    stepExpR_int_cases T b0 rde down f hNE V L R h
  have hc := checkTowerIntegral_up (.exp b0) _ (hdown _ _ _ _ hd)
  unfold checkTowerIntegral TowerIntegralCert.up certOf at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hl', hr'⟩, e2⟩ := hc
  obtain ⟨hlogs, hroots⟩ :=
    expLogStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound n x q hx) _ _ _ hs
  have e1 := expLogStage_ok_eq _ _ _ hs
  have hy : ∀ i ∈ s, T.D (y i) + ((i : Lvl n) * T.D b0) * y i = a i :=
    fun i hi => hrsol _ _ _ (hsol i hi)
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


section Sound

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

/-- A "no" in the model is a "no" in `Lvl n`. -/
theorem rde_no_lvl (g g' : Lvl n)
    (h : letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g') :
    ¬ ∃ y : Lvl n, T'.D y + g * y = g' := by
  let _ : Differential (MO C n) := ⟨MD C T'⟩
  rintro ⟨y, hy⟩
  refine h ⟨emb C n y, ?_⟩
  show MD C T' (emb C n y) + _ = _
  rw [← emb_D, ← map_mul, ← map_add, hy]

/-- **`stepExpR`'s `no` and `undecided` are sound** (Thm 5.9.1), given the coefficient RDE's and
`down`'s `no`/`undecided` one level down. -/
theorem stepExpR_sound (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (rde : Lvl n → Lvl n → RdeOutX T')
    (hrno : ∀ g g', rde g g' = .no → letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g')
    (hrund : ∀ g g' qs, rde g g' = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g'))
    (down : Lvl n → RunResU T')
    (hdno : ∀ a, down a = .no → letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a))
    (hdund : ∀ a qs, down a = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n a)))
    (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    (stepExpR T' b0 rde down f = .no →
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)) ∧
    (∀ qs, stepExpR T' b0 rde down f = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))) := by
  refine ⟨fun h => ?_, fun qs h => ?_⟩
  · rcases stepExpR_no_cases T' b0 rde down f h with hs | ⟨v₀, logs, roots, s, a, hs, hd | ⟨i, hi, hi'⟩⟩
    · exact expLogStage_no T' hreg.of_snoc b0 hreg f C hs
    · exact exp_step_no T' b0 hreg C f hs (Or.inr (hdno (a 0) hd))
    · exact exp_step_no T' b0 hreg C f hs
        (Or.inl ⟨i, hi, rde_no_lvl T' C _ _ (hrno _ _ hi')⟩)
  · obtain ⟨v₀, logs, roots, s, a, hs, hcase⟩ := stepExpR_undec_cases T' b0 rde down f qs h
    rcases hcase with ⟨qd, hd, hsub, hne⟩ | ⟨i, hi, qsi, hF, hqsi, hsub⟩
    · have ih := hdund (a 0) qd hd
      refine ⟨hne ih.1, fun hq => ?_⟩
      refine exp_step_no T' b0 hreg C f hs (Or.inr (ih.2 fun q₀ hq₀ hh => ?_))
      exact hq _ (hsub q₀ hq₀) ((PLDQ.lift_holds _ q₀).mpr hh)
    · obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hqsi
      refine ⟨List.ne_nil_of_mem (hsub q₀ hq₀), fun hq => ?_⟩
      have hu := (hrund _ _ qsi hF).2
        (fun q hq' hh => hq _ (hsub q hq') ((PLDQ.lift_holds _ q).mpr hh))
      exact exp_step_no T' b0 hreg C f hs (Or.inl ⟨i, hi, rde_no_lvl T' C _ _ hu⟩)

end Sound

end Risch.P11b
