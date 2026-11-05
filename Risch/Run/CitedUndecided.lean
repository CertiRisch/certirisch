import Risch.Run.UnknownIff
import Risch.Exp.Spec.QuestionsGen

/-!
# P11-iff (b), first half: every cited question is a consultation the oracle left undecided

For **any** element-form oracle `orc`: every question that `runUWith orc` cites is one at which
`orc` answered `undecided`, at the question's own level and data (`CitedBy`). For `risch`
(`orc = expFam`) this is the draft's `rischP11a_cited_undecided` (ADR 0005 Appendix K; review 3 H-2:
a run cannot cite a question its oracle decided). Structural, on every tower: the questions are
built only by `askAt` at the three sites, and only when the consulted answer is `undecided`
(the body equations P2/P3); everything else is a lift of a recursive call's question.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

set_option linter.unusedSectionVars false

/-- **`q` is a consultation `orc` left undecided**, at `q`'s level and data. -/
def CitedBy (orc : ElemOracleFam) {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  orc (T.prefix q.j (by have := q.hj; omega)) ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α =
    .undecided

theorem citedBy_lift (orc : ElemOracleFam) {n : ℕ} {T : Tower n} (s : Step n) (q : PLDQ T) :
    CitedBy orc (q.lift s) ↔ CitedBy orc q := by
  unfold CitedBy PLDQ.lift
  simp only
  rw [Tower.prefix_snoc_of_le T s q.j (by have := q.hj; omega)]

theorem citedBy_askAt (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (b α : Lvl n) (site : Site)
    (bound : ℤ) (inst : Option (Poly (Lvl n) × Poly (Lvl n) × Poly (Lvl n)) := none) :
    CitedBy orc (askAt T b α site bound inst) ↔ orc T (T.D b) α = .undecided := by
  unfold CitedBy askAt
  simp only
  rw [Tower.prefix_snoc_of_le T (.exp b) n le_rfl, Tower.prefix_self]


/-! ## The drivers -/

variable (orc : ElemOracleFam)

/-- Every question of an `undecided` driver answer is `CitedBy orc`. -/
def RdeCited {n : ℕ} {T : Tower n} (o : RdeOutX T) : Prop :=
  ∀ qs, o = .undecided qs → ∀ q ∈ qs, CitedBy orc q

theorem rdeAns_Q {n : ℕ} {T : Tower n} (s : Step n) (o : RdeOutX T) (ho : RdeCited orc o) :
    AllQ (CitedBy orc) (rdeAns s o) := by
  intro qs h
  cases o <;> simp [rdeAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  exact (citedBy_lift orc s q₀).mpr (ho _ rfl q₀ hq₀)

theorem derivAns_Q {n : ℕ} {T : Tower n} (s : Step n) (o : Ans3 (Lvl n) (PLDQ T))
    (ho : AllQ (CitedBy orc) o) : AllQ (CitedBy orc) (derivAns s o) := by
  intro qs h
  cases o <;> simp [derivAns] at h
  subst h
  intro q hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  exact (citedBy_lift orc s q₀).mpr (ho _ rfl q₀ hq₀)

macro "cq_step" h:ident : tactic =>
  `(tactic| first | (simp at $h:ident; done) | (extract_lets at $h:ident) | split_ifs at $h:ident | split at $h:ident)

/-- At an exp level the questions are `askAt` at the three sites when `orc T'` answered
`undecided`, or lifts of the level below's. -/
theorem rdeExp_Q {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : ∀ x y, RdeCited orc (rdeBelow x y)) (hd : ∀ x, AllQ (CitedBy orc) (derivBelow x))
    (f g : Lvl (n + 1)) : RdeCited orc (rdeExp T' b0 (orc T') rdeBelow derivBelow f g) := by
  intro qs h
  have hr' := fun x y => rdeAns_Q orc (.exp b0) _ (hr x y)
  have hd' := fun x => derivAns_Q orc (.exp b0) _ (hd x)
  have hpend : ∀ (ask : Bool) (α : Lvl n) (site : Site) (B : ℤ) inst,
      (ask && (if ask then orc T' (T'.D b0) α else .no).isUndec) = true →
      CitedBy orc (askAt T' b0 α site B inst) := by
    intro ask α site B inst hu
    rw [citedBy_askAt orc T' b0 α site B inst]
    cases ask
    · simp at hu
    · simp only [ite_true, Bool.true_and] at hu
      generalize orc T' (T'.D b0) α = a at hu ⊢
      cases a <;> simp_all [ExpLogDerivAns.isUndec]
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeExp at h
  iterate 30 (all_goals (try cq_step h))
  all_goals
    cases h
    rename_i hfin
    refine finishWith_Q (CitedBy orc) _ ?_ _ ?_ _ hfin
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      all_goals
        simp +zetaDelta only at hq
        first
          | exact (List.not_mem_nil hq).elim
          | (rw [List.mem_singleton] at hq; subst hq; exact hpend _ _ _ _ _ ‹_›)
    refine spdeLoop_Q (CitedBy orc) _ _ ?_ _ _ _ _ _
    intro b c m qs hq
    try simp +zetaDelta only at hq
  iterate 12 (all_goals (try cq_step hq))
  all_goals first
    | exact cancelExpZeroX_Q (CitedBy orc) _ _ _ _ _ hr' hd' _ hq
    | (refine cancelExpStageX_Q (CitedBy orc) _ _ _ _ ?_ _ _ _ _
        (intExpX_Q (CitedBy orc) _ _ _ _ _ _ _ _ hr' hd') hr' _ hq
       intro hu; exact (citedBy_askAt orc T' b0 _ _ _).mpr hu)
    | (refine cancelExpStageX_Q (CitedBy orc) _ _ _ _ ?_ _ _ _ _ (by intro qs h; cases h) hr' _ hq
       intro hu; exact (citedBy_askAt orc T' b0 _ _ _).mpr hu)

theorem derivExp_Q {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : ∀ x y, RdeCited orc (rdeBelow x y)) (hd : ∀ x, AllQ (CitedBy orc) (derivBelow x))
    (γ : Lvl (n + 1)) : AllQ (CitedBy orc) (derivExp T' b0 rdeBelow derivBelow γ) := by
  intro qs h
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold derivExp at h
  simp only at h
  split at h
  · refine map_Q _ _ _ (all_Q _ _ ?_) _ h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact map_Q _ _ _ (rdeAns_Q orc _ _ (hr _ _))
    · rw [List.mem_singleton] at hx
      subst hx
      exact map_Q _ _ _ (derivAns_Q orc _ _ (hd _))
  · cases h
  · cases h
  · cases h

theorem rdeDWith_Q : ∀ {n : ℕ} (T : Tower n),
    (∀ f g, RdeCited orc (rdeXWith orc T f g)) ∧ (∀ γ, AllQ (CitedBy orc) (derivXWith orc T γ))
  | 0, .base => ⟨fun f g qs h => absurd h (rdeBase_spec.2 f g qs), fun γ qs h => by
      simp only [derivXWith, rdeDWith] at h
      split at h <;> cases h⟩
  | _, .snoc T' (.exp b0) =>
    have ih := rdeDWith_Q T'
    ⟨fun f g => rdeExp_Q orc T' b0 _ _ ih.1 ih.2 f g,
      fun γ => derivExp_Q orc T' b0 _ _ ih.1 ih.2 γ⟩
  | _, .snoc T' (.log u hu) =>
    ⟨fun f g qs h => absurd h (rdeLog_NU T' u hu _ f g qs),
      fun γ qs h => absurd h (derivLog_NU T' u hu _ γ qs)⟩

theorem mem_flat_cited {n : ℕ} {T' : Tower n} (b0 : Lvl n) (l : List (ℤ × RdeOutX T'))
    (hl : ∀ r ∈ l, RdeCited orc r.2) (q : PLDQ (T'.snoc (.exp b0)))
    (hq : q ∈ l.flatMap fun r => match r.2 with
      | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []) : CitedBy orc q := by
  obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
  revert hqr
  have hc := hl r hr
  generalize r.2 = o at hc
  cases o with
  | undecided qsi =>
    intro hqr
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hqr
    exact (citedBy_lift orc _ q₀).mpr (hc _ rfl q₀ hq₀)
  | _ => intro hqr; cases hqr

set_option maxHeartbeats 4000000 in
/-- **Every question `runUWith orc` cites is a consultation `orc` left undecided.** -/
theorem runUcoreWith_cited : ∀ {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T)),
    runUcoreWith orc T f = .undecided qs → ∀ q ∈ qs, CitedBy orc q
  | 0, .base, f, qs, h => absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.log u hu), f, qs, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    exact absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.exp b0), f, qs, h => by
    rw [runUcoreWith_exp] at h
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    unfold stepExpUWith at h
    simp only at h
    split at h
    · cases h
    · cases h
    rename_i v₀ logs roots s a _
    have hrs : ∀ r ∈ (s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeXWith orc T' (((i : ℤ) : Lvl _) * T'.D b0) (a i))), RdeCited orc r.2 := by
      intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      exact (rdeDWith_Q orc T').1 _ _
    split at h
    · cases h
    cases hd : runUcoreWith orc T' (a 0) with
    | internalError => rw [hd] at h; cases h
    | notYetImplemented => rw [hd] at h; cases h
    | no => rw [hd] at h; cases h
    | undecided qd =>
      rw [hd] at h
      simp only at h
      split_ifs at h
      cases h
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact mem_flat_cited orc b0 _ hrs q hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact (citedBy_lift orc _ q₀).mpr (runUcoreWith_cited T' (a 0) qd hd q₀ hq₀)
    | int v' logs' roots' =>
      rw [hd] at h
      simp only at h
      split_ifs at h
      cases h
      exact mem_flat_cited orc b0 _ hrs

theorem runUWith_cited {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (h : runUWith orc T f = .undecided qs) : ∀ q ∈ qs, CitedBy orc q := by
  unfold runUWith at h
  split_ifs at h
  exact runUcoreWith_cited orc T f qs h

/-- **Every cited question is one the run's oracle left undecided** (Appendix K's
`rischP11a_cited_undecided`, for the switched `risch`). -/
theorem rischP11a_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischP11a T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := by
  have hr : runU T f = .undecided qs := by
    unfold rischP11a at h
    cases hr : runU T f with
    | int v logs roots => rw [hr] at h; simp only at h; split_ifs at h <;> cases h
    | no => rw [hr] at h; cases h
    | undecided qs' =>
      rw [hr] at h
      simp only at h
      split_ifs at h with h'
      · cases h; rfl
      · cases h
    | internalError => rw [hr] at h; cases h
    | notYetImplemented => rw [hr] at h; cases h
  exact runUWith_cited expFam T f qs hr

end Risch.Exp
