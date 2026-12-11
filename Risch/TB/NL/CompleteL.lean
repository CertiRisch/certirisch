import Risch.TB.NL.WalkL
import Risch.TB.NL.Ab
import Risch.TB.S8
import Risch.TB.Sound3

/-!
# ADR 0063 step 4.3: pass 1 on ledger runs in class, over `FQ`

From the run's own hypotheses: `NoWitRun` (no witness generator in pass 1) and `IndepRun` (`κ`
extends to `κ'` under which every reached pass-1 ledger is consistent in `cS r`). Pass 1's log
entries are exact (`bpass_ab`), so consistency is realization (`lreal_of_consistent`); the input's
definedness and chain transfer to `e₀.mapC ι` read by `κ'` (`ExprK.defined_mapC`,
`chainTrans_mapC`). Then pass 1 never refuses `rootOverLog` (`loopA_ne_root_indep`) and no restart
repeats a charge (`loopA_no_repeat_indep`), by step 4.3's walk (`WalkL`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
  Risch.TB.L5
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

section Transfer

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]

/-- **The transcendental chain transfers along an injective coefficient map.** -/
theorem chainTrans_mapC {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L] {ι : K₀ →+* K}
    (hι : Function.Injective ι) {σ : K →+* L} {S : ExpLog L} {X : L} {e : ExprK K₀}
    (h : ChainTrans (C := C) (σ.comp ι) S X e) : ChainTrans (C := C) σ S X (e.mapC ι) := by
  have hg : ∀ q, (e.mapC ι).subterms.getD q .x = (e.subterms.getD q .x).mapC ι := by
    intro q
    rw [subterms_mapC hι, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases e.subterms[q]? <;> rfl
  intro p hp hm
  rw [subterms_mapC hι, List.length_map] at hp
  have hm' : (match e.subterms.getD p .x with | .exp _ | .log _ => True | _ => False) := by
    rw [hg] at hm
    cases hq : e.subterms.getD p .x <;> simp_all [ExprK.mapC]
  have := h p hp hm'
  have e1 : insert X {y | ∃ q < p, y = ExprK.eval σ S X ((e.mapC ι).subterms.getD q .x)} =
      insert X {y | ∃ q < p, y = ExprK.eval (σ.comp ι) S X (e.subterms.getD q .x)} := by
    congr 1; ext y; simp only [Set.mem_setOf_eq, hg, Risch.TB.ExprK.eval_mapC]
  dsimp only at this ⊢
  rw [e1, hg p, Risch.TB.ExprK.eval_mapC]
  exact this

end Transfer

section Real

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {z₀ : ℂ}
  {S : ExpLog (M z₀)}

/-- **On exact entries, consistency is realization.** -/
theorem lreal_of_consistent {σ : List K} {L : List (LedgerE K)} {κ' : K →+* ℂ}
    (h : LedgerConsistent σ L κ' S) (hab : ∀ ent ∈ L, ent.abF) :
    LReal ((algebraMap ℂ (M z₀)).comp κ') S σ L := by
  intro ent he
  obtain ⟨h1, h2⟩ := h ent he
  refine ⟨h1, ?_⟩
  have hf := hab ent he
  cases ent with
  | logK i c b ab =>
    simp only [LedgerE.abF] at hf
    subst hf
    exact h2
  | expK i a => exact h2

end Real

section NoRepeat

variable {K₁ K : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {z₀ : ℂ} {κ : K →+* ℂ} {κ'' : K →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K} {sub0 : List (ExprK K₁)}

/-- **On a realized-ledger witness-free run, no restart repeats a charge.** -/
theorem loopStep_no_repeatL (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn →
      LReal κ'' S cf.σ (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))).L ∧
      hasW (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))) = false)
    {rn : BRun K} (hr : Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn) {tw : Bool}
    {b : BSt K₁ K} {rn' : BRun K} {tw' : Bool} :
    loopStep cf (e₀.mapC (RingHom.id K)).subterms sub0 rn tw ≠
      .inl (.fail (.outOfScope "repeat") b, rn', tw') := by
  intro h
  obtain ⟨hsc, hlc⟩ := reached_scaleL hκ hdef hch hnl hr
  have hfr : ∀ new : List (ℕ × ℕ), new ≠ [] → (∀ kp ∈ new, kp ∉ rn.charged) → new.Nodup →
      (!new.isEmpty && new.all (fun kp => !rn.charged.contains kp) && decide new.Nodup) = true := by
    intro new h1 h2 h3
    simp only [Bool.and_eq_true, List.isEmpty_eq_false_iff, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨⟨h1, fun kp hk => h2 kp hk⟩, h3⟩
  unfold loopStep at h
  dsimp only at h
  split at h
  · rename_i upd p bb hbp
    obtain ⟨hL, hW⟩ := hnl rn hr
    exact (bpass_nrL hκ hdef hch hsc hlc (reached_shift hr) hL hW).2 upd p hbp
  · rename_i ps bb hbp
    obtain ⟨hne, hnd, hns⟩ := bpass_rescaleS_fresh cf rn _ _ _ _ _ hbp
    have hf := hfr _ (by simpa using hne) (fun kp hk hc => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hk
      exact hns g hg (reached_split hr g hc)) (hnd.map fun _ _ e => by simpa using e)
    split_ifs at h with hc
    rw [hf] at hc; cases hc
  · rename_i upd p bb hbp
    have hf := hfr _ (by simp) (fun kp hk hc => by
      rw [List.mem_singleton.mp hk] at hc
      exact bpass_rescaleE_fresh cf rn _ _ _ _ _ hbp hc) (List.nodup_singleton _)
    split_ifs at h with hc
    rw [hf] at hc; cases hc
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    have := bpass_notOOS cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some [])
    rw [h.1] at this
    exact this

theorem loopA_no_repeatL (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    (hnl : ∀ rn, Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn →
      LReal κ'' S cf.σ (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))).L ∧
      hasW (stOf (bpass cf rn (e₀.mapC (RingHom.id K)).subterms sub0 [] [] (some []))) = false) :
    ∀ (f : ℕ) (rn : BRun K) (tw : Bool) (b0 b : BSt K₁ K),
      Reached cf (e₀.mapC (RingHom.id K)).subterms sub0 rn →
      (loopA cf (e₀.mapC (RingHom.id K)).subterms sub0 f rn tw b0).1 ≠ .fail (.outOfScope "repeat") b
  | 0, rn, tw, b0, b, _ => by
    simp only [loopA, ne_eq, BR.fail.injEq, RefuseC.outOfScope.injEq, not_and]
    intro h; exact absurd h (by decide)
  | f + 1, rn, tw, b0, b, hr => by
    rw [loopA]
    cases hs : loopStep cf (e₀.mapC (RingHom.id K)).subterms sub0 rn tw with
    | inl x =>
      obtain ⟨r0, rn1, tw1⟩ := x
      intro heq
      simp only at heq
      rw [heq] at hs
      exact loopStep_no_repeatL hκ hdef hch hnl hr hs
    | inr x =>
      obtain ⟨rn', tw', b2⟩ := x
      exact loopA_no_repeatL hκ hdef hch hnl f rn' tw' b2 b (.step hr hs)

end NoRepeat

section FQ

/-- **The walk's hypothesis from the class**: on `NoWitRun` with `κ'` reading every reached
pass-1 ledger consistently, every reached pass-1 ledger is realized and witness-free. -/
theorem hnl_of_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (r : ℝ)
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (κ' : FQ (k + nEL e₀) →+* ℂ)
    (hcons : ∀ rn, Reached (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms
      e₀.subterms rn →
      LedgerConsistent (cfFQ rep k (nEL e₀)).σ
        (BR.st (bpass (cfFQ rep k (nEL e₀)) rn (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms
          [] [] (some []))).L κ' (cS r)) :
    ∀ rn, Reached (cfFQ rep k (nEL e₀))
        ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).mapC (RingHom.id _)).subterms e₀.subterms rn →
      LReal ((algebraMap ℂ (M (r : ℂ))).comp κ') (cS r) (cfFQ rep k (nEL e₀)).σ
        (stOf (bpass (cfFQ rep k (nEL e₀)) rn
          ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).mapC (RingHom.id _)).subterms e₀.subterms [] [] (some []))).L ∧
      hasW (stOf (bpass (cfFQ rep k (nEL e₀)) rn
          ((e₀.mapC (cfFQ rep k (nEL e₀)).ι).mapC (RingHom.id _)).subterms e₀.subterms [] [] (some []))) =
        false := by
  intro rn hr
  rw [ExprK.mapC_id'] at hr ⊢
  refine ⟨?_, NoWitRun.reached hw hr⟩
  rw [stOf_eq]
  exact lreal_of_consistent (hcons rn hr) (bpass_ab rn)

/-- The input read by `κ'` over `K`: defined and a transcendental chain. -/
theorem class_mapC (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (κ' : FQ (k + nEL e₀) →+* ℂ) (hext : ∀ c₀, κ' ((cfFQ rep k (nEL e₀)).ι c₀) = κ c₀)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀) :
    (e₀.mapC (cfFQ rep k (nEL e₀)).ι).Defined ((algebraMap ℂ (M (r : ℂ))).comp κ') (cS r) (X (r : ℂ)) ∧
      ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ') (cS r) (X (r : ℂ))
        (e₀.mapC (cfFQ rep k (nEL e₀)).ι) := by
  have hc : ((algebraMap ℂ (M (r : ℂ))).comp κ').comp (liftHom k (nEL e₀)) =
      (algebraMap ℂ (M (r : ℂ))).comp κ := RingHom.ext fun c => by
    simp only [RingHom.comp_apply]; rw [← hext c]; rfl
  refine ⟨(Risch.TB.ExprK.defined_mapC (liftHom k (nEL e₀)) _ _ _ e₀).mpr (hc ▸ hdef), ?_⟩
  exact chainTrans_mapC (ι := liftHom k (nEL e₀)) (liftHom k (nEL e₀)).injective (hc ▸ hch)

/-- **(ADR 0063 S4-S2, the loop part) Pass 1 never refuses `rootOverLog`** on a witness-free run
whose ledgers are read consistently by an extension `κ'` of `κ`. -/
theorem loopA_ne_root_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r)
    (f : ℕ) (tw : Bool) (b0 b : BSt (FQ k) (FQ (k + nEL e₀))) :
    (loopA (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms f {} tw b0).1 ≠
      .fail .rootOverLog b := by
  obtain ⟨κ', hext, hcons⟩ := hi
  obtain ⟨hdK, hcK⟩ := class_mapC rep k e₀ κ r κ' hext hdef hch
  have := loopA_ne_rootL (κ := κ') (fun _ => rfl) hdK hcK (hnl_of_indep rep k e₀ r hw κ' hcons) f tw b0 b
  rwa [ExprK.mapC_id'] at this

/-- **(ADR 0063 S4-S2, the loop part) No restart repeats a charge** on a witness-free run whose
ledgers are read consistently by an extension `κ'` of `κ`. -/
theorem loopA_no_repeat_indep (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hch : ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀)
    (hw : NoWitRun (cfFQ rep k (nEL e₀)) e₀) (hi : IndepRun (cfFQ rep k (nEL e₀)) e₀ κ r)
    (f : ℕ) (tw : Bool) (b0 b : BSt (FQ k) (FQ (k + nEL e₀))) :
    (loopA (cfFQ rep k (nEL e₀)) (e₀.mapC (cfFQ rep k (nEL e₀)).ι).subterms e₀.subterms f {} tw b0).1 ≠
      .fail (.outOfScope "repeat") b := by
  obtain ⟨κ', hext, hcons⟩ := hi
  obtain ⟨hdK, hcK⟩ := class_mapC rep k e₀ κ r κ' hext hdef hch
  have := loopA_no_repeatL (κ := κ') (fun _ => rfl) hdK hcK (hnl_of_indep rep k e₀ r hw κ' hcons)
    f {} tw b0 b .init
  rwa [ExprK.mapC_id'] at this

end FQ

end Risch.TB.NL
