import Risch.Spec.Tower.RdeExp
import Risch.Spec.Tower.Obligations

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

/-! ## C-3: the trees' path forms (every question asked is `QLogQ`, for every strategy) -/

section PathGen

variable {K : Type} [Field K] [DecidableEq K] [Differential K] {P : Problems} {σ : Strategy P}
  {Q : Type} {G : P.Q → Prop} (R : K → Prop)

/-- A list of trees, each with a good path, has a good path. -/
theorem seqProg_good {A : Type} : ∀ ps : List (Prog P A), (∀ p ∈ ps, PathGood G σ p) →
    PathGood G σ (seqProg ps)
  | [], _ => pathGood_ret _
  | p :: ps, h => pathGood_bind (h p List.mem_cons_self) <|
      pathGood_bind (seqProg_good ps fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
        (pathGood_ret _)

theorem cancelExpLoopXProg_good (η₀ b : K) (rdeP : K → K → Prog P (Ans3 K Q))
    (hR : ∀ k : ℕ, R (b + (k : K) * η₀)) (hr : ∀ x, R x → ∀ y, PathGood G σ (rdeP x y)) :
    ∀ fuel c n acc, PathGood G σ (cancelExpLoopXProg η₀ b rdeP fuel c n acc)
  | 0, _, _, _ => pathGood_ret _
  | fuel + 1, c, n, acc => by
    unfold cancelExpLoopXProg
    refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
    refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
    refine pathGood_bind (hr _ (hR _) _) ?_
    split
    · exact pathGood_ite (fun _ => cancelExpLoopXProg_good η₀ b rdeP hR hr fuel _ _ _)
        (fun _ => pathGood_ret _)
    · exact pathGood_ret _
    · exact pathGood_ret _

theorem cancelExpStageXProg_good (ask : K → Q) (η₀ b : K) (ansb : ExpLogDerivAns K)
    (intP : Prog P (Ans3 (Poly K) Q)) (rdeP : K → K → Prog P (Ans3 K Q)) (c : Poly K) (n : ℤ)
    (hi : PathGood G σ intP) (hR : ∀ k : ℕ, R (b + (k : K) * η₀))
    (hr : ∀ x, R x → ∀ y, PathGood G σ (rdeP x y)) :
    PathGood G σ (cancelExpStageXProg ask η₀ b ansb intP rdeP c n) := by
  unfold cancelExpStageXProg
  split
  · refine pathGood_ite (fun _ => pathGood_ret _) fun _ => pathGood_bind hi ?_
    split <;> exact pathGood_ret _
  · exact cancelExpLoopXProg_good R η₀ b rdeP hR hr _ _ _ _
  · exact pathGood_bind (cancelExpLoopXProg_good R η₀ b rdeP hR hr _ _ _ _) (pathGood_ret _)

omit [Differential K] in
theorem intExpXProg_good (η₀ b : K) (m : ℤ) (z : K) (rdeP : K → K → Prog P (Ans3 K Q))
    (derivP : K → Prog P (Ans3 K Q)) (c : Poly K) (n : ℤ) (hR : ∀ i : ℤ, R ((i : K) * η₀))
    (hr : ∀ x, R x → ∀ y, PathGood G σ (rdeP x y)) (hd : ∀ x, PathGood G σ (derivP x)) :
    PathGood G σ (intExpXProg η₀ b m z rdeP derivP c n) := by
  unfold intExpXProg
  refine pathGood_bind (seqProg_good _ ?_) (pathGood_ret _)
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => pathGood_ite (fun _ => hd _) fun _ => ?_
  exact hr _ (hR _) _

theorem cancelExpZeroXProg_good (η₀ : K) (rdeP : K → K → Prog P (Ans3 K Q))
    (derivP : K → Prog P (Ans3 K Q)) (c : Poly K) (n : ℤ) (hR : ∀ i : ℕ, R ((i : K) * η₀))
    (hr : ∀ x, R x → ∀ y, PathGood G σ (rdeP x y)) (hd : ∀ x, PathGood G σ (derivP x)) :
    PathGood G σ (cancelExpZeroXProg η₀ rdeP derivP c n) := by
  unfold cancelExpZeroXProg
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
  refine pathGood_bind (seqProg_good _ ?_) (pathGood_ret _)
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => pathGood_ite (fun _ => hd _) fun _ => ?_
  exact hr _ (hR _) _

theorem spdeLoopProg_good (tp : Poly K)
    (termP : Poly K → Poly K → ℤ → Prog P (SolOutU (Poly K) Q))
    (I : Poly K → Poly K → Prop) (J : Poly K → Prop)
    (hrec : ∀ a b c, I a b → (spdeWit a b c).check a b c = true →
      (spdeWit a b c).g.qa.natDegree ≠ 0 →
      I (spdeWit a b c).g.qa ((spdeWit a b c).g.qb + Poly.polyDM tp (spdeWit a b c).g.qa))
    (hterm : ∀ a b c, I a b → (spdeWit a b c).check a b c = true →
      (spdeWit a b c).g.qa.natDegree = 0 →
      J (CompPoly.CPolynomial.C ((spdeWit a b c).g.qa.coeff 0)⁻¹ * (spdeWit a b c).g.qb))
    (ht : ∀ b c m, J b → PathGood G σ (termP b c m)) :
    ∀ fuel a b c n, I a b → PathGood G σ (spdeLoopProg tp termP fuel a b c n)
  | 0, _, _, _, _, _ => pathGood_ret _
  | fuel + 1, a, b, c, n, hI => by
    unfold spdeLoopProg
    dsimp only
    refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
    refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
    refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
    refine pathGood_ite (fun _ => pathGood_ret _) fun hc => ?_
    have hc' : (spdeWit a b c).check a b c = true := by simpa using hc
    refine pathGood_ite (fun h0 => ht _ _ _ (hterm a b c hI hc' h0)) fun h0 => ?_
    exact pathGood_bind (spdeLoopProg_good tp termP I J hrec hterm ht fuel _ _ _ _
      (hrec a b c hI hc' h0)) (pathGood_ret _)

end PathGen

/-! ## C-3 at a tower level: the trees ask only `QLogQ` questions, under EVERY strategy -/

section PathTower

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **C-3 for `rdeExp`'s tree** (`step_qlog`'s and `step_qlog_coeff`'s shape, under every
strategy): at a regular P11a exp step and a ℚ-log `f`, every question on the path is `QLogQ` one
level down: the leaves at `η₀ = Db₀` with ℚ-log `α` (`qlog_alphaSDX`, `qlog_alphaDB`, and the
cancellation `β` by `qlog_beta` from the SPDE invariant), `rdeE` at ℚ-log coefficients (`i·η₀`,
`β + k·η₀`), `dv` (P11a tower). The path form of `rdeExp_qlog_full`. -/
theorem rdeExpProg_qlogq (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (σ : Strategy (levelClass.{u} T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f) :
    PathGood (QLogQ T') σ (rdeExpProg T' b0 (pldT.{u} T') (rdeET.{u} T') (dvT.{u} T') f g) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  have hη₀ : IsQLogForm (T'.D b0) := IsQLogForm.deriv b0
  have hnat : ∀ i : ℕ, IsQLogForm ((i : Lvl n) * T'.D b0) := fun i => by
    have := qlog_int_mul_deriv (k := Lvl n) (i : ℤ) b0
    rw [Int.cast_natCast] at this
    exact this
  have hint : ∀ i : ℤ, IsQLogForm ((i : Lvl n) * T'.D b0) := fun i => qlog_int_mul_deriv i b0
  have hpld : ∀ α, IsQLogForm α → PathGood (QLogQ T') σ (pldT.{u} T' (T'.D b0) α) := by
    intro α hα q hq
    simp only [pldT, Prog.path] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨b0, rfl, hα⟩
  have hrde : ∀ x, IsQLogForm x → ∀ y, PathGood (QLogQ T') σ
      ((rdeET.{u} T' x y).bind fun o => .ret (rdeAns (.exp b0) o) :
        Prog (levelClass.{u} T') (Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0))))) := by
    intro x hx y
    refine pathGood_bind ?_ (pathGood_ret _)
    intro q hq
    simp only [rdeET, Prog.path] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨hT', hx⟩
  have hdv : ∀ y, PathGood (QLogQ T') σ
      ((dvT.{u} T' y).bind fun o => .ret (derivAns (.exp b0) o) :
        Prog (levelClass.{u} T') (Ans3 (Lvl n) (PLDQ (T'.snoc (.exp b0))))) := by
    intro y
    refine pathGood_bind ?_ (pathGood_ret _)
    intro q hq
    simp only [dvT, Prog.path] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact hT'
  have hβ : ∀ (b : Poly (Lvl n)), PolQ (T'.D b0) b → b.natDegree = 0 →
      IsQLogForm (b.coeff 0) := fun b hb hdeg => qlog_beta (T'.D b0) hη hη₀ b hb hdeg
  have hβk : ∀ (b : Poly (Lvl n)), PolQ (T'.D b0) b → b.natDegree = 0 →
      ∀ k : ℕ, IsQLogForm (b.coeff 0 + (k : Lvl n) * T'.D b0) :=
    fun b hb hdeg k => (hβ b hb hdeg).add (hnat k)
  unfold rdeExpProg
  dsimp only
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
  refine pathGood_ite (fun _ => pathGood_ret _) fun _ => ?_
  refine pathGood_bind (pathGood_ite (fun h1 => hpld _ (qlog_alphaSDX T' b0 hreg f hf _ _ _ h1))
    fun _ => pathGood_ret _) ?_
  split
  · exact pathGood_ret _
  rename_i a' b' c' nsd hsd
  split
  · rename_i bP cP hbP hcP
    refine pathGood_bind (pathGood_ite
      (fun h2 => hpld _ (qlog_alphaDB T' b0 hreg f hf _ _ _ _ _ _ _ _ _ _ hsd hbP h2))
      fun _ => pathGood_ret _) ?_
    split
    · exact pathGood_ret _
    refine pathGood_bind (spdeLoopProg_good _ _ (RatQ (T'.D b0)) (PolQ (T'.D b0))
      (fun a b c hI hc hd => ratQ_step (T'.D b0) a b c hI hc hd)
      (fun a b c hI hc hd => polQ_term (T'.D b0) a b c hI hc hd) ?_ _ _ _ _ _
      (qlog_ratioDB T' b0 hreg f hf _ _ _ _ _ _ _ _ _ _ hsd hbP)) (pathGood_ret _)
    intro b c m hJ
    refine pathGood_ite (fun _ => cancelExpZeroXProg_good IsQLogForm _ _ _ _ _ hnat hrde hdv)
      fun _ => ?_
    refine pathGood_ite (fun hdeg => ?_) fun _ => pathGood_ret _
    refine pathGood_bind (hpld _ (hβ b hJ hdeg)) ?_
    refine cancelExpStageXProg_good IsQLogForm _ _ _ _ _ _ _ _ ?_ (hβk b hJ hdeg) hrde
    split
    · exact intExpXProg_good IsQLogForm _ _ _ _ _ _ _ _ hint hrde hdv
    · exact pathGood_ret _
  · exact pathGood_ret _

/-- **C-3 for `derivExp`'s tree**: it asks `rdeE (i·η₀)` (ℚ-log) and `dv`, under every strategy. -/
theorem derivExpProg_qlogq (hT' : T'.IsLogBelowExp) (σ : Strategy (levelClass.{u} T'))
    (γ : Lvl (n + 1)) :
    PathGood (QLogQ T') σ (derivExpProg T' b0 (rdeET.{u} T') (dvT.{u} T') γ) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  unfold derivExpProg
  dsimp only
  split
  · refine pathGood_bind (seqProg_good _ ?_) ?_
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      refine pathGood_bind ?_ (pathGood_ret _)
      intro q hq
      simp only [rdeET, Prog.path] at hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨hT', qlog_int_mul_deriv i b0⟩
    · refine pathGood_bind ?_ (pathGood_ret _)
      intro q hq
      simp only [dvT, Prog.path] at hq
      obtain rfl := List.mem_singleton.mp hq
      exact hT'
  all_goals exact pathGood_ret _

end PathTower

/-! ## C-5: `int` at a P11a exp step (`stepExpUWith`'s tree), sound and exact -/

section IntExp

variable {n : ℕ} (T' : Tower n)

open Classical in
/-- A true answer to `rdeE`/`dv` (as `fillAns`), a certificate for an `int` question that is not
pessimistic and has one, and nothing elsewhere: so it is `none` exactly where a pessimistic
question may be passed through. -/
noncomputable def fillAnsI : (q : LQ n) → Option ((levelClass.{u} T').A q)
  | .rdeE β γ => fillAns.{u} T' (.rdeE β γ)
  | .dv γ => fillAns.{u} T' (.dv γ)
  | .int a => if h : ¬ LPess.{u} T' (.int a) ∧ ∃ c, checkTowerIntegral T' a c = true then
      some (some (Classical.choose h.2)) else none
  | _ => none

/-- σ's answers, and `fillAnsI` where σ passes. -/
noncomputable def fillI (σ : Strategy (levelClass.{u} T')) : Strategy (levelClass.{u} T') :=
  fun q => match σ q with
  | some a => some a
  | none => fillAnsI.{u} T' q

theorem fillAnsI_of_pess (q : LQ n) (h : LPess.{u} T' q) : fillAnsI.{u} T' q = none := by
  cases q with
  | rdeE β γ => exact h.elim
  | dv γ => exact h.elim
  | int a =>
    simp only [fillAnsI]
    split_ifs with h'
    · exact absurd h h'.1
    · rfl
  | _ => rfl

/-- **On an admissible σ, filling it changes nothing**: σ passes only pessimistic questions on its
path (`AdmissibleOn`), where `fillAnsI` is `none` too. -/
theorem eval_fillI {R : Type} (σ : Strategy (levelClass.{u} T')) (p : Prog (levelClass.{u} T') R)
    (hadm : AdmissibleOn σ (p.path σ)) : p.eval σ = p.eval (fillI.{u} T' σ) :=
  (Prog.eval_path_congr σ _ p fun q hq => by
    unfold fillI
    cases h : σ q with
    | none => exact (fillAnsI_of_pess T' q (hadm q hq h)).symm
    | some a => rfl).1

variable {T'} {σ : Strategy (levelClass.{u} T')}

theorem rdeEOf_fillI (hσ : Correct σ) (hT' : T'.IsLogBelowExp) (hreg : IsRegularTower T')
    (β γ : Lvl n) :
    (∃ y, rdeEOf T' (fillI.{u} T' σ) β γ = .sol y ∧ T'.D y + β * y = γ) ∨
      (rdeEOf T' (fillI.{u} T' σ) β γ = .no ∧ ¬ ∃ y : Lvl n, T'.D y + β * y = γ) := by
  unfold rdeEOf fillI
  cases h : σ (LQ.rdeE β γ) with
  | some a =>
    have hc : LOk.{u} T' (.rdeE β γ) a := hσ _ _ h
    simp only
    rcases a with _ | (y | _)
    · exact (hc hreg hT').elim
    · exact .inl ⟨y, rfl, hc⟩
    · exact .inr ⟨rfl, hc hreg⟩
  | none =>
    simp only [fillAnsI, fillAns]
    split_ifs with hex
    · exact .inl ⟨_, by simp [rdeERet, hex], Classical.choose_spec hex⟩
    · exact .inr ⟨by simp [rdeERet, hex], hex⟩

theorem downOf_fillI (hσ : Correct σ) (hreg : IsRegularTower T') (a : Lvl n) :
    (downOf T' (fillI.{u} T' σ) a = .no → LPess.{u} T' (.int a)) ∧
      ∀ qs, downOf T' (fillI.{u} T' σ) a ≠ .undecided qs := by
  unfold downOf fillI
  cases h : σ (LQ.int a) with
  | some x =>
    have hc : LOk.{u} T' (.int a) x := hσ _ _ h
    simp only
    rcases x with _ | c
    · exact ⟨fun _ => hc, fun qs h' => by simp [intRet] at h'⟩
    · exact ⟨fun h' => by simp [intRet] at h', fun qs h' => by simp [intRet] at h'⟩
  | none =>
    simp only [fillAnsI]
    split_ifs with hc
    · exact ⟨fun h' => by simp [intRet] at h', fun qs h' => by simp [intRet] at h'⟩
    · refine ⟨fun _ => ?_, fun qs h' => by simp [intRet] at h'⟩
      by_contra hp
      obtain ⟨x, hx⟩ := levelClass_okComplete.{u} T' hreg (.int a)
      rcases x with _ | c
      · exact hp hx
      · exact hc ⟨hp, c, hx⟩

/-- `stepExpR` calls its coefficient RDE only at `i·Db₀`. -/
theorem stepExpR_congr (b0 : Lvl n) (rde rde' : Lvl n → Lvl n → RdeOutX T')
    (h : ∀ (i : ℤ) (g' : Lvl n), rde ((i : Lvl n) * T'.D b0) g' = rde' ((i : Lvl n) * T'.D b0) g')
    (down : Lvl n → RunResU T') (f : Lvl (n + 1)) :
    stepExpR T' b0 rde down f = stepExpR T' b0 rde' down f := by
  unfold stepExpR
  simp only [h]

/-- **C-5: `int` at a P11a exp step** (`stepExpUWith`'s tree: `stepExpRProg` asking `rdeE (i·Db₀)`
and `int`). Under every CORRECT strategy (so every checked one) admissible on its path, at a
regular P11a exp step: its `no` means no elementary integral in any model, and its `undecided`
cites questions whose negation means the same (`stepExpR_sound`, Thm 5.9.1), with the RDE's `no`
in every model from `rdeE_no_models` at the ℚ-log `i·Db₀`. `ImplSound`/`ImplExact`'s content for
this tree (the `IOut` wrapper is built with `p11bLevel`). -/
theorem stepExpUProg_sound (b0 : Lvl n) (hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (hσ : Correct σ) (f : Lvl (n + 1))
    (hadm : AdmissibleOn σ ((stepExpRProg T' b0 (fun {_} => askRdeET.{u} T' b0)
      (fun {_} => askIntT.{u} T') f).path σ))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    ((stepExpRProg T' b0 (fun {_} => askRdeET.{u} T' b0) (fun {_} => askIntT.{u} T') f).eval σ =
        .no → ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)) ∧
      (∀ qs, (stepExpRProg T' b0 (fun {_} => askRdeET.{u} T' b0)
          (fun {_} => askIntT.{u} T') f).eval σ = .undecided qs → qs ≠ [] ∧
        ((∀ q ∈ qs, ¬ q.Holds) →
          ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))) := by
  classical
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
  let rde'' : Lvl n → Lvl n → RdeOutX T' := fun g g' =>
    if IsQLogForm g then rdeEOf T' (fillI.{u} T' σ) g g' else .err
  have he : (stepExpRProg T' b0 (fun {_} => askRdeET.{u} T' b0) (fun {_} => askIntT.{u} T') f).eval σ =
      stepExpR T' b0 rde'' (downOf T' (fillI.{u} T' σ)) f := by
    rw [eval_fillI T' σ _ hadm,
      stepExpRProg_eval (σ := fillI.{u} T' σ) T' b0 (fun {_} => askRdeET.{u} T' b0)
        (fun {_} => askIntT.{u} T') (rde := rdeEOf T' (fillI.{u} T' σ))
        (down := downOf T' (fillI.{u} T' σ)) (fun _ _ _ => rfl) (fun _ _ => rfl) f]
    refine stepExpR_congr b0 _ _ (fun i g' => ?_) _ f
    simp only [rde'']
    split_ifs with hq
    · rfl
    · exact absurd (qlog_int_mul_deriv i b0) hq
  rw [he]
  refine P11b.stepExpR_sound T' b0 C hreg rde'' ?_ ?_ _ ?_ ?_ f
  · intro g g' h
    simp only [rde''] at h
    split_ifs at h with hg
    rcases rdeEOf_fillI hσ hT' hreg' g g' with ⟨_, h', -⟩ | ⟨-, hn⟩
    · rw [h'] at h; cases h
    · exact rdeE_no_models.{u} T' hreg' g g' hg (fun _ => hn) C
  · intro g g' qs h
    simp only [rde''] at h
    split_ifs at h
    rcases rdeEOf_fillI hσ hT' hreg' g g' with ⟨_, h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
  · intro a h
    exact (downOf_fillI hσ hreg' a).1 h C
  · intro a qs h
    exact absurd h ((downOf_fillI hσ hreg' a).2 qs)

end IntExp

end Risch.S1
