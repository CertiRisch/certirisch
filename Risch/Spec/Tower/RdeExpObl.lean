import Risch.Spec.Tower.RdeExp

/-!
# The integrator's transcendental core (S1), M3: amendment C's obligations per tree

ADR 0036 §14.8, per tree (before `p11bLevel` and `implComp` exist), for P11a's exp-level trees
`rdeExpProg`/`derivExpProg` (`RdeExp.lean`) asked at a regular P11a exp step `T'.snoc (.exp b0)`:

- **C-1** (`step_decides`' content): under a CHECKED strategy σ DECISIVE on the tree, the tree
  never fails, its `sol` solves, its `no` is true, and at a `QLogQ` question it is never
  `undecided` and its `no` is the library's (`rdeELib`/`dvLib`), so it is accepted.
  **Method:** σ agrees on its path with `fillS σ` (σ's answers; where σ passes, a TRUE answer for
  `rdeE`/`dv` and `combFam`'s for the leaf; `eval_fillS`), whose callbacks meet P11a's callback
  specs (`RdeSpec`, `DerivSpec`, `OracleCorrectAt`), so P11a's generic stage specs (`rdeExp_spec`,
  `derivExp_spec`) apply. A cited question would be ℚ-log (`rdeExp_qlog_full`) and left
  undecided by `combFam` (`fillS`'s leaf answers are undecided only where `combFam`'s are), which
  `not_cited_of_qlog` excludes.

  The tree's reading of a passed-through `rdeE`/`dv` question (`undecided []`, `RdeExp.lean`) is
  never used here: a decisive σ answers every question on the path, and `fillS` answers every
  other one. `ImplSound`/`Refines` quantify over ADMISSIBLE strategies, and `rdeE`/`dv` have
  `Pess := False`, so there too σ answers them on the path.

ADR 0036 (signed off by the lead 2026-11-16), M3; amendment C (§14, signed off 2026-11-17).
-/

namespace Risch.S1

open Risch Risch.S0 Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.Rde Risch.QLog
open scoped Differential

universe u

section Fill

variable {n : ℕ} (T' : Tower n)

open Classical in
/-- A TRUE answer to every `rdeE`/`dv` question (excluded middle), `combFam`'s to the leaf. -/
noncomputable def fillAns : (q : LQ n) → Option ((levelClass.{u} T').A q)
  | .rdeE β γ => some (if h : ∃ y : Lvl n, T'.D y + β * y = γ then some (.sol (Classical.choose h))
      else some .no)
  | .dv γ => some (if h : ∃ v : Lvl n, T'.D v = γ then some (.sol (Classical.choose h))
      else some .no)
  | .pld η α => some (combFam T' η α)
  | _ => none

/-- σ's answers, and `fillAns` where σ passes. -/
noncomputable def fillS (σ : Strategy (levelClass.{u} T')) : Strategy (levelClass.{u} T') :=
  fun q => match σ q with
  | some a => some a
  | none => fillAns.{u} T' q

/-- **On a decisive σ, filling it changes nothing** (it agrees with σ on σ's path). -/
theorem eval_fillS {R : Type} (σ : Strategy (levelClass.{u} T')) (p : Prog (levelClass.{u} T') R)
    (hd : DecisiveOn σ p) : p.eval σ = p.eval (fillS.{u} T' σ) :=
  (Prog.eval_path_congr σ _ p fun q hq => by
    unfold fillS
    cases h : σ q with
    | none => exact absurd h (hd q hq)
    | some a => rfl).1

variable {T'} {σ : Strategy (levelClass.{u} T')}

/-- `fillS`'s `rdeE` answers are true answers, never a pass-through. -/
theorem rdeEOf_fillS (hσ : Checked σ) (hreg : IsRegularTower T') (β γ : Lvl n) :
    (∃ y, rdeEOf T' (fillS.{u} T' σ) β γ = .sol y ∧ T'.D y + β * y = γ) ∨
      (rdeEOf T' (fillS.{u} T' σ) β γ = .no ∧ ¬ ∃ y : Lvl n, T'.D y + β * y = γ) := by
  unfold rdeEOf fillS
  cases h : σ (LQ.rdeE β γ) with
  | some a =>
    have hc := hσ _ _ h
    simp only
    rcases a with _ | (y | _)
    · exact absurd hc (by simp [levelClass, LChk])
    · exact .inl ⟨y, rfl, by simpa [levelClass, LChk] using hc⟩
    · exact .inr ⟨rfl, rdeELib_no T' hreg β γ (by simpa [levelClass, LChk] using hc)⟩
  | none =>
    simp only [fillAns]
    split_ifs with hex
    · exact .inl ⟨_, by simp [rdeERet, hex], Classical.choose_spec hex⟩
    · exact .inr ⟨by simp [rdeERet, hex], hex⟩

theorem dvOf_fillS (hσ : Checked σ) (hreg : IsRegularTower T') (γ : Lvl n) :
    (∃ v, dvOf T' (fillS.{u} T' σ) γ = .some v ∧ T'.D v = γ) ∨
      (dvOf T' (fillS.{u} T' σ) γ = .none ∧ ¬ ∃ v : Lvl n, T'.D v = γ) := by
  unfold dvOf fillS
  cases h : σ (LQ.dv γ) with
  | some a =>
    have hc := hσ _ _ h
    simp only
    rcases a with _ | (v | _)
    · exact absurd hc (by simp [levelClass, LChk])
    · exact .inl ⟨v, rfl, by simpa [levelClass, LChk] using hc⟩
    · exact .inr ⟨rfl, dvLib_no T' hreg γ (by simpa [levelClass, LChk] using hc)⟩
  | none =>
    simp only [fillAns]
    split_ifs with hex
    · exact .inl ⟨_, by simp [dvRet, hex], Classical.choose_spec hex⟩
    · exact .inr ⟨by simp [dvRet, hex], hex⟩

/-- **The filled callbacks meet P11a's callback specs.** -/
theorem rdeSpec_fillS (hσ : Checked σ) (hreg : IsRegularTower T') :
    RdeSpec T' (rdeEOf T' (fillS.{u} T' σ)) := by
  intro f g
  rcases rdeEOf_fillS hσ hreg f g with ⟨y, h, hy⟩ | ⟨h, hn⟩ <;> rw [h]
  · exact ⟨by simp, fun y' h' => by cases h'; exact hy, by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ => hn, by simp⟩

theorem derivSpec_fillS (hσ : Checked σ) (hreg : IsRegularTower T') :
    DerivSpec T' (dvOf T' (fillS.{u} T' σ)) := by
  intro γ
  rcases dvOf_fillS hσ hreg γ with ⟨v, h, hv⟩ | ⟨h, hn⟩ <;> rw [h]
  · exact hv
  · exact hn

/-- `fillS`'s leaf answers: σ's checked ones, else `combFam`'s. -/
theorem pldOf_fillS (hσ : Checked σ) (η α : Lvl n) :
    (∃ a, σ (LQ.pld η α) = some a ∧ LChk T' (.pld η α) a = true ∧
      pldOf T' (fillS.{u} T' σ) η α = a) ∨ pldOf T' (fillS.{u} T' σ) η α = combFam T' η α := by
  unfold pldOf fillS
  cases h : σ (LQ.pld η α) with
  | some a => exact .inl ⟨a, rfl, hσ _ _ h, rfl⟩
  | none => exact .inr rfl

theorem oracleCorrectAt_fillS (hσ : Checked σ) (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower T') :
    OracleCorrectAt T' (pldOf T' (fillS.{u} T' σ)) := by
  intro η α hη
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  rcases pldOf_fillS hσ η α with ⟨a, -, hc, h⟩ | h
  · rw [h]
    cases a with
    | yes m z => simpa [LChk] using hc
    | no =>
      have hlib : combFam T' η α = .no := by
        simp only [LChk] at hc; split at hc <;> simp_all
      have := combFam_oc T' hT' hreg η α hη
      simp only [hlib] at this
      exact this
    | undecided => trivial
  · rw [h]; exact combFam_oc T' hT' hreg η α hη

/-- `fillS`'s leaf answer is `undecided` only where `combFam`'s is (a checked answer never is). -/
theorem pldOf_fillS_undec (hσ : Checked σ) (η α : Lvl n)
    (h : pldOf T' (fillS.{u} T' σ) η α = .undecided) : combFam T' η α = .undecided := by
  rcases pldOf_fillS hσ η α with ⟨a, -, hc, ha⟩ | ha
  · rw [ha] at h; subst h; simp [LChk] at hc
  · rwa [ha] at h

end Fill

/-! ## An oracle family that is a given oracle at `T'` and `combFam` elsewhere -/

section OrcAt

open Classical in
/-- `e` at `T'`, `combFam` at every other tower (to apply P11a's family-indexed citation lemmas). -/
noncomputable def orcAt {n : ℕ} (T' : Tower n) (e : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) :
    ElemOracleFam := fun {j} T η α =>
  if h : j = n then
    (h.symm ▸ (fun (T₀ : Tower n) (η₀ α₀ : Lvl n) =>
        if T₀ = T' then e η₀ α₀ else combFam T₀ η₀ α₀) :
      Tower j → Lvl j → Lvl j → ExpLogDerivAns (Lvl j)) T η α
  else combFam T η α

theorem orcAt_self {n : ℕ} (T' : Tower n) (e : Lvl n → Lvl n → ExpLogDerivAns (Lvl n)) :
    orcAt T' e T' = e := by
  funext η α; simp [orcAt]

/-- If `e` is undecided only where `combFam` is, so is `orcAt T' e`. -/
theorem orcAt_undec {n : ℕ} (T' : Tower n) (e : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (he : ∀ η α, e η α = .undecided → combFam T' η α = .undecided) :
    ∀ {j : ℕ} (T : Tower j) (η α : Lvl j), orcAt T' e T η α = .undecided →
      combFam T η α = .undecided := by
  intro j T η α h
  unfold orcAt at h
  split_ifs at h with hj
  · subst hj
    simp only at h
    split_ifs at h with hT
    · subst hT; exact he η α h
    · exact h
  · exact h

theorem citedBy_orcAt {n : ℕ} (T' : Tower n) (e : Lvl n → Lvl n → ExpLogDerivAns (Lvl n))
    (he : ∀ η α, e η α = .undecided → combFam T' η α = .undecided) {m : ℕ} {T : Tower m}
    (q : PLDQ T) (h : CitedBy (orcAt T' e) q) : CitedBy combFam q :=
  orcAt_undec T' e he _ _ _ h

end OrcAt

/-! ## C-1: `rdeExp`'s and `derivExp`'s trees decide, under a checked σ decisive on them -/

section Decide

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **C-1 for `rdeExp`, soundness part.** Under a checked σ decisive on the tree, at a regular
P11a exp step, the tree is `rdeExp` with callbacks meeting P11a's specs, so its outcome meets
`RdeSpec`: no failure, a `sol` solves, a `no` is true, an `undecided` cites something. -/
theorem rdeExpProg_spec (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) (f g : Lvl (n + 1))
    (hd : DecisiveOn σ (rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g)) :
    (rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g).eval σ =
        rdeExp T' b0 (pldOf T' (fillS.{u} T' σ)) (rdeEOf T' (fillS.{u} T' σ))
          (dvOf T' (fillS.{u} T' σ)) f g ∧
      RdeSpec (T'.snoc (.exp b0)) (rdeExp T' b0 (pldOf T' (fillS.{u} T' σ))
          (rdeEOf T' (fillS.{u} T' σ)) (dvOf T' (fillS.{u} T' σ))) := by
  have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
  refine ⟨?_, rdeExp_spec T' b0 hT' hreg _ (oracleCorrectAt_fillS hσ hT' hreg') _ _
    (rdeSpec_fillS hσ hreg') (derivSpec_fillS hσ hreg')⟩
  rw [eval_fillS T' σ _ hd]
  exact rdeExpProg_eval (σ := fillS.{u} T' σ) T' b0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    f g

/-- **C-1 for `rdeExp`.** Under a checked σ decisive on the tree, at a regular P11a exp step and a
`QLogQ` question (`f` ℚ-log): the tree answers `sol y` with `y` a solution, or `no` and the library
answers `no` too (so the checker accepts it: `rdeE_dv_no_chk_iff_ok`). -/
theorem rdeExpProg_decides (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (hd : DecisiveOn σ (rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g)) :
    (∃ y, (rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g).eval σ = .sol y ∧
        (T'.snoc (.exp b0)).D y + f * y = g) ∨
      ((rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g).eval σ = .no ∧
        rdeELib (T'.snoc (.exp b0)) f g = some .no) := by
  have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
  obtain ⟨he, hs⟩ := rdeExpProg_spec T' b0 hT' hreg σ hσ f g hd
  rw [he]
  obtain ⟨hne, hsol, hno, hund⟩ := hs f g
  -- the callbacks never cite, so a cited question is one of `rdeExp`'s own leaves
  let orc : ElemOracleFam := orcAt T' (pldOf T' (fillS.{u} T' σ))
  have hself : orc T' = pldOf T' (fillS.{u} T' σ) := orcAt_self T' _
  have hrC : ∀ x y, RdeCited orc (rdeEOf T' (fillS.{u} T' σ) x y) := by
    intro x y qs h
    rcases rdeEOf_fillS hσ hreg' x y with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  have hdC : ∀ x, AllQ (CitedBy orc) (dvOf T' (fillS.{u} T' σ) x) := by
    intro x qs h
    rcases dvOf_fillS hσ hreg' x with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  have hrQ : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ x, IsQLogForm x → ∀ y, RdeQ (rdeEOf T' (fillS.{u} T' σ) x y) := by
    intro x _ y qs h
    rcases rdeEOf_fillS hσ hreg' x y with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  have hdQ : ∀ x, AllQ PLDQ.QLog (dvOf T' (fillS.{u} T' σ) x) := by
    intro x qs h
    rcases dvOf_fillS hσ hreg' x with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  have hC := rdeExp_Q orc T' b0 _ _ hrC hdC f g
  have hQ := rdeExp_qlog_full T' b0 hreg orc _ _ hrQ hdQ f g hf
  rw [hself] at hC hQ
  generalize rdeExp T' b0 (pldOf T' (fillS.{u} T' σ)) (rdeEOf T' (fillS.{u} T' σ))
    (dvOf T' (fillS.{u} T' σ)) f g = o at hne hsol hno hund hC hQ ⊢
  cases o with
  | sol y => exact .inl ⟨y, rfl, hsol y rfl⟩
  | no =>
    refine .inr ⟨rfl, rdeELib_eq_no_of_ok.{u} (T'.snoc (.exp b0)) hT' hreg f g hf ?_⟩
    exact fun _ => hno rfl
  | err => exact absurd rfl hne
  | undecided qs =>
    exfalso
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs (hund qs rfl).1
    exact not_cited_of_qlog _ hreg q (hQ qs rfl q hq)
      (citedBy_orcAt T' _ (pldOf_fillS_undec hσ) q (hC qs rfl q hq))

/-- **C-1 for `derivExp`.** Under a checked σ decisive on the tree, at a regular P11a exp step:
the tree answers `some v` with `v′ = γ`, or `none` and the library answers `no` too. (`dv`'s
`QLogQ` is only `IsLogBelowExp`: no coefficient condition.) -/
theorem derivExpProg_decides (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (hσ : Checked σ) (γ : Lvl (n + 1))
    (hd : DecisiveOn σ (derivExpProg T' b0 (rdeET.{u} T') (dvT.{u} T') γ)) :
    (∃ v, (derivExpProg T' b0 (rdeET.{u} T') (dvT.{u} T') γ).eval σ = .some v ∧
        (T'.snoc (.exp b0)).D v = γ) ∨
      ((derivExpProg T' b0 (rdeET.{u} T') (dvT.{u} T') γ).eval σ = .none ∧
        dvLib (T'.snoc (.exp b0)) γ = some .no) := by
  have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
  have heq : (derivExpProg T' b0 (rdeET.{u} T') (dvT.{u} T') γ).eval (fillS.{u} T' σ) =
      derivExp T' b0 (rdeEOf T' (fillS.{u} T' σ)) (dvOf T' (fillS.{u} T' σ)) γ :=
    derivExpProg_eval (σ := fillS.{u} T' σ) T' b0 (fun _ _ => rfl) (fun _ => rfl) γ
  rw [eval_fillS T' σ _ hd, heq]
  have hs := derivExp_spec T' b0 hT' hreg _ _ (rdeSpec_fillS hσ hreg') (derivSpec_fillS hσ hreg') γ
  -- with an oracle that never answers `undecided`, nothing is cited
  let orc : ElemOracleFam := fun _ _ _ => .no
  have hrC : ∀ x y, RdeCited orc (rdeEOf T' (fillS.{u} T' σ) x y) := by
    intro x y qs h
    rcases rdeEOf_fillS hσ hreg' x y with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  have hdC : ∀ x, AllQ (CitedBy orc) (dvOf T' (fillS.{u} T' σ) x) := by
    intro x qs h
    rcases dvOf_fillS hσ hreg' x with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  have hC := derivExp_Q orc T' b0 _ _ hrC hdC γ
  generalize derivExp T' b0 (rdeEOf T' (fillS.{u} T' σ)) (dvOf T' (fillS.{u} T' σ)) γ = o at hs hC ⊢
  cases o with
  | some v => exact .inl ⟨v, rfl, hs⟩
  | none => exact .inr ⟨rfl, dvLib_eq_no_of_ok.{u} (T'.snoc (.exp b0)) hT' hreg γ fun _ => hs⟩
  | undecided qs =>
    exfalso
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hs.1
    exact absurd (hC qs rfl q hq) (by simp [CitedBy, orc])

end Decide

end Risch.S1
