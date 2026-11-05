import Risch.Run.Headline

/-!
# P11-iff: the `unknown` answer is exactly the oracle's (ADR 0005 "P11-iff draft v1", signed off)

The run takes its element-form oracle as a parameter (`runUWith orc`, `Risch/Exp/Driver.lean`;
`risch`'s run is `runUWith expFam`, by `rfl`: `runUWith_expLogDerivX`). Here:
* `trueOracle_correct`, `trueOracle_decisive`: the classical oracle is correct and never undecided;
* `runUWith_decided`: a decisive oracle leaves nothing undecided (structural, any tower: the only
  sources of `undecided` are the oracle's answers);
* `runUWith_int_check`, `runUWith_no`, `runUWith_total` for any correct oracle
  (`Risch/Exp/Spec/RunU.lean`);
* **`rischP11a_unknown_iff`**: on a regular P11a tower, `∫ f` is elementary (new constants allowed, in
  any realization) iff the run with every consultation answered truthfully answers `int`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

universe u

namespace Risch.Exp

set_option linter.unusedSectionVars false

/-! ## The true oracle -/

theorem trueOracle_decisive : OracleDecisive trueOracle := by
  intro j T η α h
  unfold trueOracle at h
  simp only at h
  split_ifs at h

theorem trueOracle_correct : OracleCorrect trueOracle := by
  intro j T _ _ η α _
  letI : Differential (Lvl j) := ⟨T.D⟩
  classical
  unfold trueOracle
  simp only
  split_ifs with h
  · exact h.choose_spec.choose_spec
  · exact h

/-! ## A decisive oracle leaves nothing undecided -/

section NU
variable {A Q : Type*}

theorem all_NU : ∀ (l : List (Ans3 A Q)), (∀ x ∈ l, ∀ qs, x ≠ .undecided qs) →
    ∀ qs, Ans3.all l ≠ .undecided qs
  | [], _, qs, h => by simp [Ans3.all] at h
  | x :: l, hl, qs, h => by
    have ih := all_NU l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx := hl x List.mem_cons_self
    cases x <;> cases hal : Ans3.all l <;> simp [Ans3.all, hal] at h
    · exact ih _ hal
    · exact hx _ rfl
    · exact hx _ rfl

theorem map_NU {B : Type*} (g : A → B) (x : Ans3 A Q) (hx : ∀ qs, x ≠ .undecided qs) :
    ∀ qs, x.map g ≠ .undecided qs := by
  intro qs h; cases x <;> simp [Ans3.map] at h; exact hx _ rfl

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}

theorem spdeLoop_NU (tp : Poly K) (term : Poly K → Poly K → ℤ → SolOutU (Poly K) Q)
    (ht : ∀ b c m qs, term b c m ≠ .undecided qs) :
    ∀ fuel a b c n qs, spdeLoop tp term fuel a b c n ≠ .undecided qs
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
         | exact spdeLoop_NU tp term ht fuel _ _ _ _ _ h)

theorem cancelExpLoopX_NU (η₀ b : K) (rde : K → K → Ans3 K Q)
    (hr : ∀ x y qs, rde x y ≠ .undecided qs) :
    ∀ fuel c n acc qs, cancelExpLoopX η₀ b rde fuel c n acc ≠ .undecided qs
  | 0, c, n, acc, qs, h => by simp [cancelExpLoopX] at h
  | fuel + 1, c, n, acc, qs, h => by
    unfold cancelExpLoopX at h
    split_ifs at h
    split at h
    · split_ifs at h
      exact cancelExpLoopX_NU η₀ b rde hr fuel _ _ _ _ h
    · cases h
    · exact hr _ _ _ ‹_›

theorem cancelExpStageX_NU (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (hb : ansb ≠ .undecided)
    (intAns : Ans3 (Poly K) Q) (rde : K → K → Ans3 K Q) (c : Poly K) (n : ℤ)
    (hi : ∀ qs, intAns ≠ .undecided qs) (hr : ∀ x y qs, rde x y ≠ .undecided qs) :
    ∀ qs, cancelExpStageX ask η₀ b ansb intAns rde c n ≠ .undecided qs := by
  intro qs h
  unfold cancelExpStageX at h
  split at h
  · split_ifs at h
    split at h
    · split_ifs at h
    · cases h
    · cases h; exact hi _ rfl
  · exact cancelExpLoopX_NU η₀ b rde hr _ _ _ _ _ h
  · exact hb rfl

theorem intExpX_NU (η₀ b : K) (m : ℤ) (z : K) (rde : K → K → Ans3 K Q) (deriv : K → Ans3 K Q)
    (c : Poly K) (n : ℤ) (hr : ∀ x y qs, rde x y ≠ .undecided qs)
    (hd : ∀ x qs, deriv x ≠ .undecided qs) :
    ∀ qs, intExpX η₀ b m z rde deriv c n ≠ .undecided qs := by
  intro qs h
  unfold intExpX at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · refine all_NU _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ _ _ hq

theorem cancelExpZeroX_NU (η₀ : K) (rde : K → K → Ans3 K Q) (deriv : K → Ans3 K Q)
    (c : Poly K) (n : ℤ) (hr : ∀ x y qs, rde x y ≠ .undecided qs)
    (hd : ∀ x qs, deriv x ≠ .undecided qs) :
    ∀ qs, cancelExpZeroX η₀ rde deriv c n ≠ .undecided qs := by
  intro qs h
  unfold cancelExpZeroX at h
  split_ifs at h
  extract_lets coef at h
  split at h
  · extract_lets q at h; split_ifs at h
  · cases h
  · refine all_NU _ ?_ _ ‹_›
    intro x hx qs' hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [coef] at hq
    split_ifs at hq
    · exact hd _ _ hq
    · exact hr _ _ _ hq

end NU

theorem rdeAns_NU {n : ℕ} {T : Tower n} (s : Step n) (o : RdeOutX T)
    (ho : ∀ qs, o ≠ .undecided qs) : ∀ qs, rdeAns s o ≠ .undecided qs := by
  intro qs h
  cases o <;> simp [rdeAns] at h
  exact ho _ rfl

theorem derivAns_NU {n : ℕ} {T : Tower n} (s : Step n) (o : Ans3 (Lvl n) (PLDQ T))
    (ho : ∀ qs, o ≠ .undecided qs) : ∀ qs, derivAns s o ≠ .undecided qs := by
  intro qs h
  cases o <;> simp [derivAns] at h
  exact ho _ rfl

macro "nu_step" h:ident : tactic =>
  `(tactic| first | (simp at $h:ident; done) | (extract_lets at $h:ident) | split_ifs at $h:ident | split at $h:ident)

macro "nu_step2" h:ident : tactic =>
  `(tactic| first | (simp at $h:ident; done) | (simp only at $h:ident) | split_ifs at $h:ident | split at $h:ident)

/-- At a log level nothing is ever cited (structural: no stage there produces `undecided`). -/
theorem rdeLog_NU {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (f g : Lvl (n + 1))
    (qs : List (PLDQ (T'.snoc (.log u hu)))) : rdeLog T' u hu rdeBelow f g ≠ .undecided qs := by
  intro h
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold rdeLog at h
  iterate 30 (all_goals (try nu_step2 h))
  all_goals
    cases h
    refine spdeLoop_NU _ _ ?_ _ _ _ _ _ _ ‹_›
    intro b c m qs hq
    try simp only at hq
  iterate 20 (all_goals (try nu_step2 hq))

/-- At an exp level with a decisive oracle nothing is cited, given the level below. -/
theorem rdeExp_NU {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (elem : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) (he : ∀ η α, elem η α ≠ .undecided)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : ∀ x y qs, rdeBelow x y ≠ .undecided qs)
    (hd : ∀ x qs, derivBelow x ≠ .undecided qs)
    (f g : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.exp b0)))) :
    rdeExp T' b0 elem rdeBelow derivBelow f g ≠ .undecided qs := by
  intro h
  have hr' := fun x y => rdeAns_NU (.exp b0) _ (hr x y)
  have hd' := fun x => derivAns_NU (.exp b0) _ (hd x)
  have hU : ∀ η α, (elem η α).isUndec = false := fun η α => by
    have := he η α; revert this; cases elem η α <;> simp [ExpLogDerivAns.isUndec]
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have e : ∀ (ask : Bool) (α : Lvl n),
      (ask && (if ask then elem (T'.D b0) α else .no).isUndec) = false := by
    intro ask α
    cases ask
    · rfl
    · simpa using hU (T'.D b0) α
  have hfn : ∀ (o : SolOutU (Poly (Lvl n)) (PLDQ (T'.snoc (.exp b0)))), finishWith [] o = o := by
    intro o; cases o <;> simp [finishWith]
  unfold rdeExp at h
  simp only [e, Bool.false_eq_true, if_false, List.append_nil, hfn] at h
  iterate 30 (all_goals (try nu_step h))
  all_goals
    cases h
    refine spdeLoop_NU _ _ ?_ _ _ _ _ _ _ ‹_›
    intro b c m qs hq
    try simp +zetaDelta only at hq
  iterate 12 (all_goals (try nu_step hq))
  all_goals first
    | exact cancelExpZeroX_NU _ _ _ _ _ hr' hd' _ hq
    | exact cancelExpStageX_NU _ _ _ _ (he _ _) _ _ _ _ (intExpX_NU _ _ _ _ _ _ _ _ hr' hd') hr' _ hq
    | exact cancelExpStageX_NU _ _ _ _ (he _ _) _ _ _ _ (by simp) hr' _ hq

theorem derivExp_NU {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T'))
    (hr : ∀ x y qs, rdeBelow x y ≠ .undecided qs)
    (hd : ∀ x qs, derivBelow x ≠ .undecided qs)
    (γ : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.exp b0)))) :
    derivExp T' b0 rdeBelow derivBelow γ ≠ .undecided qs := by
  intro h
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold derivExp at h
  simp only at h
  split at h
  · refine map_NU _ _ (all_NU _ ?_) _ h
    intro x hx qs' hq
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact map_NU _ _ (rdeAns_NU _ _ (hr _ _)) _ hq
    · rw [List.mem_singleton] at hx
      subst hx
      exact map_NU _ _ (derivAns_NU _ _ (hd _)) _ hq
  · cases h
  · cases h
  · cases h

theorem derivLog_NU {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (γ : Lvl (n + 1))
    (qs : List (PLDQ (T'.snoc (.log u hu)))) : derivLog T' u hu rdeBelow γ ≠ .undecided qs := by
  intro h
  unfold derivLog at h
  split at h
  · cases h
  · cases h
  · exact rdeLog_NU T' u hu rdeBelow _ _ _ ‹_›
  · cases h

theorem rdeDWith_NU (orc : ElemOracleFam) (hd : OracleDecisive orc) : ∀ {n : ℕ} (T : Tower n),
    (∀ f g qs, rdeXWith orc T f g ≠ .undecided qs) ∧
    (∀ γ qs, derivXWith orc T γ ≠ .undecided qs)
  | 0, .base => ⟨fun f g qs => rdeBase_spec.2 f g qs, fun γ qs h => by
      simp only [derivXWith, rdeDWith] at h
      split at h <;> cases h⟩
  | _, .snoc T' (.exp b0) =>
    have ih := rdeDWith_NU orc hd T'
    ⟨fun f g qs => rdeExp_NU T' b0 _ (hd T') _ _ ih.1 ih.2 f g qs,
      fun γ qs => derivExp_NU T' b0 _ _ ih.1 ih.2 γ qs⟩
  | _, .snoc T' (.log u hu) =>
    ⟨fun f g qs => rdeLog_NU T' u hu _ f g qs, fun γ qs => derivLog_NU T' u hu _ γ qs⟩

theorem ofRunResG_NU {n : ℕ} {T : Tower n} (r : RunResG (Lvl n)) (qs : List (PLDQ T)) :
    (ofRunResG r : RunResU T) ≠ .undecided qs := by
  cases r <;> simp [ofRunResG]

theorem runUcoreWith_NU (orc : ElemOracleFam) (hd : OracleDecisive orc) :
    ∀ {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T)), runUcoreWith orc T f ≠ .undecided qs
  | 0, .base, f, qs => ofRunResG_NU _ _
  | _, .snoc T' (.log u hu), f, qs => by
    simp only [runUcoreWith]
    split_ifs
    · exact ofRunResG_NU _ _
    · simp
  | _, .snoc T' (.exp b0), f, qs => by
    intro h
    rw [runUcoreWith_exp] at h
    obtain ⟨v₀, logs, roots, s, a, -, hcase⟩ := stepExpUWith_undec_cases orc T' b0 _ f qs h
    rcases hcase with ⟨qd, hqd, -⟩ | ⟨i, -, qsi, hF, -⟩
    · exact runUcoreWith_NU orc hd T' (a 0) qd hqd
    · exact (rdeDWith_NU orc hd T').1 _ _ qsi hF

/-- **A decisive oracle leaves nothing undecided** (P11-iff, signed off): the only sources of
`undecided` are the oracle's answers. -/
theorem runUWith_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUWith orc T f ≠ .undecided qs := by
  unfold runUWith
  split_ifs
  · exact runUcoreWith_NU orc hd T f qs
  · simp

/-! ## P11-iff -/

/-- **The true-oracle run decides `∫ f`** (for every `f`; P11-iff without its `unknown`
hypothesis). -/
theorem runUWith_trueOracle_int_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUWith trueOracle T f = .int v logs roots := by
  constructor
  · intro hel
    obtain ⟨h1, h2⟩ := runUWith_total trueOracle trueOracle_correct T hT hreg f
    cases hr : runUWith trueOracle T f with
    | int v logs roots => exact ⟨v, logs, roots, rfl⟩
    | no =>
      exact absurd hel (transfer_negative hreg ρ f
        (runUWith_no trueOracle trueOracle_correct T hT hreg f C hr))
    | undecided qs' => exact absurd hr (runUWith_decided trueOracle trueOracle_decisive T f qs')
    | internalError => exact absurd hr h1
    | notYetImplemented => exact absurd hr h2
  · rintro ⟨v, logs, roots, hr⟩
    exact (integral_holds _ (runUWith_int_check trueOracle T f v logs roots hr) ρ).anyConstants

/-- **P11-iff** (signed off, global form). On a regular P11a tower, `∫ f` is elementary (new
constants allowed, in any realization) **iff** the run, with every consultation of the
element-form oracle answered truthfully, answers `int`. The hypothesis `h` (`risch` answered
`unknown`, citing `qs`) is where the statement carries information: the other answers of `risch`
are decided already (`rischP11a_sound`). -/
theorem rischP11a_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (_h : rischP11a T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUWith trueOracle T f = .int v logs roots :=
  runUWith_trueOracle_int_iff T hT hreg f ρ

/-- **Where `risch`'s run decides, the true-oracle run gives the same kind of answer** (proposed
for P11-iff (b); from soundness and `runUWith_trueOracle_int_iff`). -/
theorem trueOracle_agree_of_decided {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) :
    ((∃ v logs roots, runU T f = .int v logs roots) →
      ∃ v logs roots, runUWith trueOracle T f = .int v logs roots) ∧
    (runU T f = .no → runUWith trueOracle T f = .no) := by
  obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization T hreg (AlgebraicClosure ℚ)
  have hiff := runUWith_trueOracle_int_iff T hT hreg f ρ
  refine ⟨fun ⟨v, logs, roots, hr⟩ => hiff.mp
    (integral_holds _ (runU_int_check T f v logs roots hr) ρ).anyConstants, fun hr => ?_⟩
  have hne : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
    transfer_negative hreg ρ f (runU_no T hT hreg f _ hr)
  obtain ⟨h1, h2⟩ := runUWith_total trueOracle trueOracle_correct T hT hreg f
  cases ht : runUWith trueOracle T f with
  | int v logs roots => exact absurd (hiff.mpr ⟨v, logs, roots, ht⟩) hne
  | no => rfl
  | undecided qs' => exact absurd ht (runUWith_decided trueOracle trueOracle_decisive T f qs')
  | internalError => exact absurd ht h1
  | notYetImplemented => exact absurd ht h2

end Risch.Exp
