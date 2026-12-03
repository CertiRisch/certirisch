import Risch.S2b.IntegrateE
import Risch.S2b.Log

/-!
# ADR 0051 S2b-C2: C-S3, conservativity on log towers

**C-S3 `integrateE_conservative`** (the signed text, moved verbatim from the draft and proved):
where ADR 0044's checked producer gives a log tower, S2b's answer is ADR 0044's, for any run
parameters agreeing with `PD` on log towers (B-S4′ `rischK₀E_log`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

variable {k : ℕ}

/-- **C-S3 (goal; v2, H-1: agreement on log towers).** Where ADR 0044's checked producer gives a
log tower, S2b's answer is ADR 0044's, for any run parameters agreeing with `PD` on log towers. -/
theorem integrateE_conservative (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (hag : AgreeOnLog (P k) PD) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE P rel zr pp kummer B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) := by
  rw [← rischK₀E_log (P k) PD hag checkTowerS o.T ((logTowerB_iff o.T).mp hL) o.top]
  unfold integrateE
  split
  · next c' hc' =>
    rw [hb] at hc'
    cases hc'
    split
    · next o' h' =>
      have : o' = o := by rw [h] at h'; cases h'; rfl
      subst this
      rfl
    · next m h' => rw [h] at h'; cases h'
  · next hc' => rw [hb] at hc'; cases hc'

/-- An answer's kind (`none`: claims nothing). -/
def kindN {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → ℕ
  | .integral .. => 0 | .notElementary => 1 | .unknown => 2 | .invalidTower _ => 3

def ResultE.kind {rep : FQRep} {e₀ : ExprK (FQ k)} : ResultE rep e₀ → Option ℕ
  | .viaP _ _ _ r | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r | .ranAbsW _ _ _ _ _ _ r
  | .ranGenW _ _ _ _ r => some (kindN r)
  | _ => none

/-- The kind of a builder-route answer of `integrateC` (`ranAbs`/`ranGen`), else `none`: C-S3b's
premise, named (untrusted helper). -/
def kindC {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] {e₀ : ExprK (FQ k)}
    {R : RunC (FQ k) K} : ResultC e₀ R → Option ℕ
  | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)
  | _ => none

/-- **C-S3b (goal; v3, re-review N-7, checklist item 11). Conservativity over ADR 0055's builder
route:** where `integrateC` (over the instance builder) answers `ranAbs` or `ranGen` (S2's run with
`PD` on a log tower), S2b answers with the same kind, for any run parameters agreeing with `PD` on
log towers at every `FQ m`, any proposers and either `kummer` (the zero-log hook runs only where
`integrateC` answers `notFree`). **(S2b-C2, the lead 2026-12-03, option (B))** On the inputs where
ADR 0044's producer succeeds (`hlog`: its tower is then a log tower). Where it succeeds with an exp
step, `integrateE` answers `viaP` and `integrateC` goes on to the builder; the C-S3b spike found the
builder never answers `ranAbs`/`ranGen` there (326 such corpus inputs, 304 run: all `toS2b`), and a
permanent guard checks it, but the simulation lemma proving it (~1,000–1,500 lines) is known debt,
listed with ADR 0061 and C-S8 for the later strengthening milestone. -/
theorem integrateE_conservative_builder (P : (m : ℕ) → RunParamsE (FQ m))
    (hag : ∀ m, AgreeOnLog (P m) PD) (rel : RelProp) (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (rep : FQRep) (e₀ : ExprK (FQ k)) (n : ℕ)
    (hlog : ∀ (c : RepCertK) (o : RepOutK (FQ k)), buildS e₀ = some c → repOfS e₀ c = .ok o →
      logTowerB o.T = true) :
    (match integrateC (⟨cfFQ rep k (nEL e₀)⟩ : RunC (FQ k) (FQ (k + nEL e₀))) e₀ with
      | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)
      | _ => none) = some n →
    (integrateE P rel zr pp kummer (towerBuilderFQ k) rep e₀).kind = some n := by
  intro hC
  have hk : ∀ x : ResultC e₀ (⟨cfFQ rep k (nEL e₀)⟩ : RunC (FQ k) (FQ (k + nEL e₀))),
      (match x with
        | .ranAbs _ _ _ _ _ _ r | .ranGen _ _ _ _ r => some (kindN r)
        | _ => none) = kindC x := by
    intro x; cases x <;> rfl
  rw [hk] at hC
  -- `integrateC` answered from the builder: ADR 0044's run refused
  obtain ⟨w, hPw⟩ : ∃ w, integrateP buildS e₀ = .refused w := by
    revert hC
    unfold integrateC
    cases integrateP buildS e₀ with
    | ran c o h hL r => intro hC; cases hC
    | refused w => intro _; exact ⟨w, rfl⟩
  -- so `integrateE` does not answer `viaP` (`hlog`): it runs the builder
  have hfb : integrateE P rel zr pp kummer (towerBuilderFQ k) rep e₀ =
      integrateE.fromBuilder P rel zr pp kummer (towerBuilderFQ k) rep e₀ := by
    unfold integrateE
    split
    · next c hb =>
      split
      · next o h =>
        exfalso
        have hL := hlog c o hb h
        revert hPw
        unfold integrateP
        rw [hb]
        dsimp only
        split
        · next m h' => rw [h] at h'; cases h'
        · next o' h' =>
          have : o' = o := by rw [h] at h'; cases h'; rfl
          subst this
          rw [dite_eq_left hL]
          intro hw; cases hw
      · rfl
    · rfl
  rw [hfb]
  unfold integrateC at hC
  rw [hPw] at hC
  dsimp only at hC
  unfold integrateE.fromBuilder
  have hbd : (towerBuilderFQ k).build rep e₀ = buildC (cfFQ rep k (nEL e₀)) e₀ := rfl
  rw [hbd]
  revert hC
  cases buildC (cfFQ rep k (nEL e₀)) e₀ with
  | error w => intro hC; cases hC
  | ok c =>
    intro hC
    dsimp only at hC ⊢
    split at hC
    · cases hC
    · next o h =>
      have hN : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
          (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o := h
      split
      · next m h' => rw [hN] at h'; cases h'
      · next o' h' =>
        have : o' = o := by rw [hN] at h'; cases h'; rfl
        subst this
        cases hW : c.hasW with
        | true => simp [hW, kindC] at hC
        | false =>
          simp only [hW, Bool.false_eq_true, ↓reduceIte] at hC
          unfold integrateE.runCert
          simp only [hW, Bool.false_eq_true, ↓reduceIte]
          split at hC
          · next T₀ top₀ hd =>
            split at hC
            · next hL =>
              cases hC
              split
              · next T₀' top₀' hd' =>
                rw [hd] at hd'
                cases hd'
                show some (kindN (rischK₀E (P k) checkTowerS T₀ top₀)) = _
                rw [rischK₀E_log (P k) PD (hag k) checkTowerS T₀ ((logTowerB_iff T₀).mp hL) top₀]
              · next hd' => rw [hd] at hd'; cases hd'
            · cases hC
          · next hd =>
            split at hC
            · cases hC
            · next hfree =>
              have hfE : freeE rep pp k (nEL e₀) o'.ledger = true := by
                simp only [Bool.not_eq_true', Bool.not_eq_false] at hfree
                simp [freeE, hfree]
              split at hC
              · next hL =>
                cases hC
                split
                · next T₀' top₀' hd' => rw [hd] at hd'; cases hd'
                · next hd' =>
                  simp only [hfE, ↓reduceIte]
                  show some (kindN (rischK₀E (P (k + nEL e₀)) checkTowerS o'.T o'.top)) = _
                  rw [rischK₀E_log (P _) PD (hag _) checkTowerS o'.T ((logTowerB_iff o'.T).mp hL) o'.top]
              · cases hC

end Risch.S2b
