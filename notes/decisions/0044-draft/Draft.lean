import Risch

/-!
# ADR 0044 draft: the parametric front end

Expressions with symbolic parameters are `ExprK (QT k)`: the parameters are the indeterminates
`cvar k i` of `QT k = ℚ(c₀, …, c_k)` (ADR 0039 D4), as constants. The run: an untrusted producer
offers a representation certificate (witnesses only, rule 9c); `repOfS` checks it over any
`ConstSpan` field (ADR 0018's walk, then `checkTowerS` in place of `checkTowerK`); on a log tower,
`rischK₀` with `dyn`'s parameters (ADR 0039, S10a with `dyn_sound`) answers; otherwise the run
refuses.

The meaning (P-D7, P-S5): every answer is a statement about the integrand **with its parameters as
indeterminates**: in every exp/log structure on a field `L` with algebraically closed constants
`C`, for every field hom `κ : K →+* C` (so the parameters go to constants algebraically
independent over `ℚ`), at `X` with `X′ = 1`, where `e` is defined and `L` is generated over `C` by
`X` and the subterms' values. Specialization to numeric values is not claimed.

Compiled against `main` with the in-place change P-C0 (the unused `[ConstCoords K]` binders
dropped from `Risch/BuildK/{Walk,Model,Embed,Rep}.lean`; `regularB_iffK`, `repOfK_ok`,
`towerModelK`, `repOfK_sound` keep theirs explicitly).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.PF

open Risch Risch.Run Risch.Exp Risch.P11b Risch.M2I Risch.S2
open Risch.Build (ExpLog)
open scoped Differential

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **P-D1.** Regularity, decided by ADR 0039's `checkTowerS` (over `ConstSpan`). -/
def regularS {n : ℕ} (T : TowerK K n) : Bool :=
  match checkTowerS T with
  | .regular => true
  | _ => false

/-- **P-D2. The representation checker over `ConstSpan`:** ADR 0018's `repOfK` (D4) with
`regularS` in place of `regularB`. Walk all positions with the checker's own step (`walk`),
check regularity, return the tower and the value of `e` (the last position). -/
def repOfS (e : ExprK K) (c : RepCertK) : Except String (RepOutK K) := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularS s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-- **P-D3.** Every step is a log (the `Bool` of `TowerK.IsLogTower`). -/
def logTowerB : {n : ℕ} → TowerK K n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => logTowerB T
  | _, .snoc _ (.exp _) => false

/-- **P-D4.** `dyn`'s parameters over `K` (ADR 0039 M5; `Sound` by `RunParamsK.dyn_sound`). -/
def PD : RunParamsK K :=
  RunParamsK.ofFP (FactorProducer.dyn0 K) (fun n => FactorProducer.dyn K (LvlK K n))
    (fun T lc w => limitedIntegrateXK T lc w)

/-- **P-D5. The answer:** `rischK₀`'s answer on the tower and value a checked certificate gives,
on a log tower; or a refusal (claims nothing). -/
inductive ParamResult (e : ExprK K) where
  | ran (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) (hL : logTowerB o.T = true)
      (r : RischResultK o.T o.top)
  | refused (why : String)

/-- **P-D6. The run.** The producer `prod` is untrusted (it offers witnesses only); the tower,
the values and every identity are computed from `e` and checked (rule 9c). -/
def integrateP (prod : ExprK K → Option RepCertK) (e : ExprK K) : ParamResult e :=
  match prod e with
  | none => .refused "no representation offered"
  | some c =>
    match h : repOfS e c with
    | .error m => .refused m
    | .ok o =>
      if hL : logTowerB o.T = true then .ran c o h hL (rischK₀ PD checkTowerS o.T o.top)
      else .refused "an exp step (S2b)"

/-- **P-D8 (untrusted producer).** ADR 0018's `decideK` over `ConstSpan` (`spanQS` for `spanQK`),
with every report a refusal (`none`). -/
def decideS (sub : List (ExprK K)) (s : St K) (p : ℕ) : Option Ann := do
  let node ← sub[p]?
  let ch (c : ExprK K) : Option (LvlK K s.n) := s.get (posOf sub c)
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .exp b => do
      let v ← ch b
      match spanQS s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let q ← constOfK ((N : LvlK K s.n) * v - combZ (vecOf k s.n) s.T.theta)
        if q = 0 ∧ N = 1 then pure (.rw 1 k) else none
  | .log b => do
      let v ← ch b
      if v = 0 then none
      match spanQS s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let κ ← constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad)
        if κ = 1 ∧ N = 1 then pure (.rw 1 k) else none
  | _ => pure .plain

/-- **P-D8 (untrusted producer).** Visit the subterms in order (children first: `subterms` is
post-order), deciding each witness with `decideS` and advancing with the checker's own step. -/
def buildS (e : ExprK K) : Option RepCertK :=
  let sub := e.subterms
  let rec go : List ℕ → St K → List (ℕ × Ann) → Option RepCertK
    | [], _, acc => some ⟨acc⟩
    | p :: ps, s, acc => do
      let a ← decideS sub s p
      match visitOne sub s p a with
      | .ok s' => go ps s' (acc ++ [(p, a)])
      | .error _ => none
  go (List.range sub.length) St.init []

end Defs

/-! ## P-D7: what an answer means -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **P-D7. The meaning** in `S` at `X`, with the parameters read by `κ : K →+* C` (a field hom:
the parameters go to constants of `L` algebraically independent over `ℚ`). -/
def ParamResult.Holds {e : ExprK K} (κ : K →+* C) (S : ExpLog L) (X : L) : ParamResult e → Prop
  | .ran _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) S X)
    | .notElementary =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .refused _ => True

end Meaning

/-! ## Statements -/

section Statements

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **P-S0.** `logTowerB` decides `IsLogTower`. -/
theorem logTowerB_iff : {n : ℕ} → (T : TowerK K n) → (logTowerB T = true ↔ T.IsLogTower)
  | 0, .base => by simp [logTowerB, TowerK.IsLogTower]
  | _, .snoc T (.log _ _) => by simp only [logTowerB, TowerK.IsLogTower]; exact logTowerB_iff T
  | _, .snoc _ (.exp _) => by simp [logTowerB, TowerK.IsLogTower]

/-- **P-S0.** `regularS` decides regularity (ADR 0039's `checkTowerS_regular_iff`). -/
theorem regularS_iff {n : ℕ} (T : TowerK K n) : regularS T = true ↔ IsRegularTowerK T := by
  rw [← checkTowerS_regular_iff]
  unfold regularS
  split <;> simp_all

set_option linter.unusedSimpArgs false in
/-- **P-S1.** What `repOfS` checked. -/
theorem repOfS_ok {e : ExprK K} {c : RepCertK} {o : RepOutK K} (h : repOfS e c = .ok o) :
    ∃ s : St K, walk e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTowerK s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
      o = ⟨s.n, s.T, s.val, v⟩ := by
  unfold repOfS at h
  cases hw : walk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s =>
    simp only [hw, bind, Except.bind] at h
    by_cases hl : s.val.length = e.subterms.length
    · by_cases hr : regularS s.T = true
      · simp only [hl, hr, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true,
          pure, Except.pure] at h
        cases hv : s.get (e.subterms.length - 1) with
        | none => simp [St.getE, hv, throw, throwThe, MonadExceptOf.throw] at h
        | some v =>
          simp only [St.getE, hv] at h
          cases h
          exact ⟨s, rfl, hl, (regularS_iff _).mp hr, v, hv, rfl⟩
      · simp [hl, hr, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at h

variable {L : Type u} [Field L] [Differential L]

/-- **P-S2 (K9 with constant constants).** The base: `X′ = 1` and any `σ : K →+* L` whose values
are constants give a differential embedding of `K(x)` with `x ↦ X` and `φ ∘ cst = σ`. (K9 derives
`hσ` from `K` algebraic over `ℚ`; here it is a hypothesis, since `ℚ(c)` is not algebraic.) -/
theorem exists_baseS [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = σ c := by
  let _ : Differential K := ⟨0⟩
  let _ : Algebra K L := σ.toAlgebra
  have _ : DifferentialAlgebra K L := ⟨fun c => by
    change (σ c)′ = σ ((0 : Derivation ℤ K K) c)
    rw [hσ, Derivation.zero_apply, map_zero]⟩
  have htr : Transcendental K X := by
    intro halg
    obtain ⟨v, hv⟩ := Risch.Build.s3_log_core X halg.isIntegral (1 : K) (by rw [hX, map_one])
    exact one_ne_zero (hv.symm.trans rfl)
  obtain ⟨ψ, hD, hC, hXψ⟩ := Risch.Build.exists_fracLift X htr (CompPoly.CPolynomial.C 1) (by
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, hX, map_one])
  exact ⟨ψ, hD, hXψ, fun c => hC c⟩

/-- **P-S3 (`walk_repK` with constant constants).** The walk gives an embedding on every regular
end state. -/
theorem walk_repS [CharZero L] {σ : K →+* L} (hσ : ∀ c, (σ c)′ = 0) {e : ExprK K} {S : ExpLog L}
    {X : L} (hX : X′ = 1) (hdef : e.Defined σ S X) {vs : List (ℕ × Ann)} {s : St K}
    (hw : walk e.subterms vs = .ok s) (hreg : IsRegularTowerK s.T) :
    ∃ φ, RepInvK σ e.subterms S X s φ := by
  have hloc := (ExprK.defined_iff σ S X e).mp hdef
  refine walk_induction' (sub := e.subterms)
    (fun s => IsRegularTowerK s.T → ∃ φ, RepInvK σ e.subterms S X s φ) ?_ ?_ hw hreg
  · intro _
    obtain ⟨φ, hD, hx, hc⟩ := exists_baseS σ hσ X hX
    refine ⟨φ, ?_⟩
    unfold RepInvK
    exact ⟨hD, hx, hc, (fun pv hpv => by cases hpv), fun j => Fin.elim0 j⟩
  · intro s p s' _ hv ih hreg'
    obtain ⟨φ, hφ⟩ := ih (hv.regular_ofK hreg')
    exact RepInvK.visit hloc hv hreg' hφ

/-- **P-S4 (K11 over `ConstSpan`).** A checked certificate gives a tower regular over `K` in
which every subterm has a value, and in every exp/log structure in which `e` is defined, for
every `σ` with constant values, a differential embedding of the tower with `IsRepK σ` sends the
top value to `e`'s. -/
theorem repOfS_sound [CharZero L] (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) :
    IsRegularTowerK o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (σ : K →+* L), (∀ c, (σ c)′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined σ S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by
  obtain ⟨s, hw, hl, hreg, v, hv, rfl⟩ := repOfS_ok h
  refine ⟨hreg, ?_, ?_⟩
  · have hpos : PosInvK e.subterms s :=
      walk_induction' (PosInvK e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
        (fun _ _ _ hn hv h => h.visit hn hv) hw
    exact hpos.covers hl
  · intro σ hσ S X hX hdef
    obtain ⟨φ, hD, hx, hc, hvals, -⟩ := walk_repS hσ hX hdef hw hreg
    refine ⟨φ, ⟨hD, hx, hc, hvals⟩, ?_⟩
    rw [hvals _ (St.mem_val_of_get hv), getD_of_getElem?K (ExprK.getElem?_subterms_last e)]

/-- **P-S6 (K14 over `ConstSpan`).** The tower model on the computed tower's own field, with the
constants read by `LvlK.cst`, makes `e` defined with the computed value. -/
theorem towerModelS (e : ExprK K) (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOfS_ok h
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  exact ⟨towerExpLogK s.T hreg, hinv.eval hreg e _ v (St.mem_val_of_get hv)
    (ExprK.getElem?_subterms_last e)⟩

/-- Every visited value's image generates: `X` and the subterms' values lie in `φ`'s range. -/
theorem adjoin_range_of_isRepS {C : Type u} [Field C] [Algebra C L] (σ : K →+* L) (e : ExprK K)
    (o : RepOutK K) (hcov : ∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) (S : ExpLog L) (X : L)
    (φ : LvlK K o.n →+* L) (hφ : IsRepK σ e.subterms o.T o.vals S X φ)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤) :
    IntermediateField.adjoin C (Set.range φ) = ⊤ := by
  refine eq_top_iff.2 (hgen ▸ IntermediateField.adjoin.mono C _ _ ?_)
  rintro y (rfl | ⟨s, hs, rfl⟩)
  · exact ⟨LvlK.x o.n, hφ.2.1⟩
  · obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hs
    obtain ⟨v, hv⟩ := hcov p hp
    refine ⟨v, ?_⟩
    rw [hφ.2.2.2 _ hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hps]

/-- **P-S5 (E2E, the front end's correctness).** For any producer, if `L`'s constants are an
algebraically closed `C`, `L` is generated over `C` by `X` and the values of `e`'s subterms, and
`κ : K →+* C` reads the parameters, then in every exp/log structure on `L` in which `e` is
defined at `X` (`X′ = 1`), `integrateP prod e`'s answer holds. -/
theorem integrateP_sound (prod : ExprK K → Option RepCertK) (e : ExprK K) {C : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e.Defined ((algebraMap C L).comp κ) S X) :
    (integrateP prod e).Holds κ S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  unfold integrateP
  split
  · trivial
  · rename_i c _
    split
    · trivial
    · rename_i o h
      split
      · rename_i hL
        set σ : K →+* L := (algebraMap C L).comp κ
        have hσ : ∀ c, (σ c)′ = 0 := fun c => hconst (κ c)
        obtain ⟨-, hcov, hrep⟩ := repOfS_sound (L := L) e c o h
        obtain ⟨φ, hφ, htop⟩ := hrep σ hσ S X hX hdef
        let ρ : RealizationK o.T C L :=
          { ρ := φ
            κ := κ
            cst := hφ.2.2.1
            deriv := hφ.1
            const := hconst
            constants := hC
            gen := adjoin_range_of_isRepS σ e o hcov S X φ hφ hgen }
        have hs := rischK₀_sound PD checkTowerS RunParamsK.dyn_sound o.T
          ((logTowerB_iff o.T).mp hL) o.top ρ
        have hρ : ρ.ρ o.top = e.eval σ S X := htop
        unfold ParamResult.Holds
        generalize rischK₀ PD checkTowerS o.T o.top = r at hs
        cases r with
        | integral a b => simpa [RischResultK.Holds, hρ] using hs
        | notElementary => simpa [RischResultK.Holds, hρ] using hs
        | invalidTower w => simpa [RischResultK.Holds] using hs
        | unknown => trivial
      · trivial

/-- **P-S7 (non-vacuity of P-S5's hypotheses; v2, review L-3: for every `C` and `κ`).** For every
checked certificate, every algebraically closed `C` of characteristic 0 and every field hom
`κ : K →+* C`, there are `L`, `S` and `X` satisfying P-S5's hypotheses. So the meaning is non-vacuous
for each generic reading, a consumer's actual constants included. *Plan: `L` = ADR 0039's model
`MO C o.n` with `embK` (`exists_realizationK` at `C`, `κ`); the structure `towerExpLogK` carried along
`embK` (`ofFamilies` on the images of `θ` and `ρ`); `hgen` from `embK_gen` and every generator being
a visited value (an invariant of the walk: each `push` is a `.gen` visit).* -/
theorem integrateP_nonvacuous (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (κ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ ∧
      e.Defined ((algebraMap C L).comp κ) S X := by
  sorry

/-- **P-S8 (v2, review L-1).** `dyn`'s parameters are total with `checkTowerS` (assembled from
ADR 0039's components: `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `limitedIntegrateXK_LI_ne_fail`,
`limitedIntegrateXK_LI_sol_ok`, `checkTowerS_ne_failed`). -/
theorem PD_total : (PD : RunParamsK K).Total checkTowerS :=
  ⟨fun T u hu f hT hreg => logStageK_dyn_ok (fun n => lvlToConst_lawful n) T u hu f hT hreg,
    fun f => logStageK0_dyn_ok f,
    fun T u hu lc hT hreg => limitedIntegrateXK_LI_ne_fail T u hu lc hT hreg,
    fun T u hu p b c hT hreg h => limitedIntegrateXK_LI_sol_ok T u hu p b c hT hreg h,
    fun T => checkTowerS_ne_failed T⟩

/-- **P-S8 (v2, review L-1).** The run never answers `unknown` on a log tower (ADR 0039's
`rischK₀_total_log` with `PD_total`). -/
theorem integrateP_ne_unknown {n : ℕ} (T : TowerK K n) (hT : T.IsLogTower) (f : LvlK K n) :
    rischK₀ PD checkTowerS T f ≠ .unknown :=
  rischK₀_total_log PD checkTowerS PD_total (fun T h => checkTowerS_regular T h) T hT f

end Statements

/-! ## P-S9: the meaning in terms of algebraically independent values (v2, review L-2) -/

section Indep

open scoped Differential

/-- **P-S9 (v2, review L-2).** For algebraically independent `γ`, the reading `cᵢ ↦ γᵢ` exists
(ADR 0039's S7, `evalQT_exists`), and the answer holds for it in every structure meeting P-S5's
hypotheses. With P-S5's `κ` (a field hom: its images are algebraically independent), this is the
meaning sentence "generic parameters"; specialization is its complement, not claimed. -/
theorem integrateP_sound_indep (k : ℕ) (prod : ExprK (QT k) → Option RepCertK) (e : ExprK (QT k))
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : QT k →+* C, (∀ i, κ (cvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L),
        X′ = 1 →
        IntermediateField.adjoin C
          (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
        e.Defined ((algebraMap C L).comp κ) S X → (integrateP prod e).Holds κ S X := by
  obtain ⟨κ, hκ⟩ := evalQT_exists k γ hγ
  exact ⟨κ, hκ, fun hconst hC S X hX hgen hdef =>
    integrateP_sound prod e κ hconst hC S X hX hgen hdef⟩

end Indep

end Risch.PF
