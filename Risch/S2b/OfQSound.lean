import Risch.S2b.OfQ
import Risch.S2b.Log
import Risch.Const.OfQSoundK
import Risch.P11b.Spec.Drvs
import Risch.P11b.Spec.RdeFromParam
import Risch.B1.Comb

/-!
# ADR 0051 (S2b), stage S2b-F: the concrete `ℚ` instance meets the obligations (B-S5a, B-S5b)
and answers today's kinds (B-S5)

`ofQ_agree`: today's limited integration is `limitedIntegrateX` on log towers. B-S5a/b: `ofQ` meets
`SoundE` and `TotalE` with `checkQ`. B-S5: on every `ℚ` tower `rischK₀E ofQ checkQ` answers the kind
today's `risch` answers, from both runs' soundness and totality (`risch_ne_unknown`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

/-- On log towers today's drivers' limited integration is P10's, with no cited question. -/
theorem drvs_li_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (lc w : Lvl n) :
    (Risch.P11b.drvs Risch.B1.combFam T).li lc w = some (limitedIntegrateX T lc w, []) := by
  cases T with
  | base => rfl
  | snoc T' s =>
    cases s with
    | log u hu =>
      have hT' : T'.IsLogTower := hT
      show (if Tower.isLogB T' then _ else _) = _
      rw [if_pos ((Tower.isLogB_iff T').mpr hT')]
    | exp b => exact absurd hT (by simp [TowerK.IsLogTower])

/-- **(v2, H-1/H-2)** today's limited integration is `limitedIntegrateX` on log towers. -/
theorem ofQ_agree : AgreeOnLog RunParamsE.ofQ RunParamsK.ofQ := by
  refine ⟨rfl, fun T hT => ⟨fun _ _ => rfl, fun lc w => ?_⟩⟩
  show (match (Risch.P11b.drvs Risch.B1.combFam T).li lc w with
    | some (a, []) => a
    | _ => .fail) = limitedIntegrateX T lc w
  rw [drvs_li_logTower T hT lc w]

universe u

section Transfer

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **A coefficient RDE's `no` in the model holds in every realization over `K₀`**
(`LI_no_transfer`'s argument for `Dy + fc·y = g`). -/
theorem rde_no_transfer {n : ℕ} {T : TowerK K₀ n} {C L : Type u} [Field C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (hreg : IsRegularTowerK T) (ρ : RealizationK T C L)
    (fc g : LvlK K₀ n)
    (hmodel : letI : Differential (MO C n) := ⟨MDK C ρ.κ T⟩;
      ¬ ∃ y : MO C n, y′ + embK C ρ.κ n fc * y = embK C ρ.κ n g) :
    ¬ ∃ y : L, y′ + ρ.ρ fc * y = ρ.ρ g := by
  let _ : Differential (MO C n) := ⟨MDK C ρ.κ T⟩
  rintro ⟨y, hy⟩
  set Φ := ρ.equivModel hreg
  have hΦ : ∀ y : L, (Φ.symm y)′ = Φ.symm y′ := fun y => by
    apply Φ.injective
    change Φ (MDK C ρ.κ T (Φ.symm y)) = _
    rw [ρ.equivModel_MD hreg, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hemb : ∀ a, embK C ρ.κ n a = Φ.symm (ρ.ρ a) := fun a => by
    apply Φ.injective
    rw [AlgEquiv.apply_symm_apply, ρ.equivModel_emb hreg]
  refine hmodel ⟨Φ.symm y, ?_⟩
  rw [hemb, hemb, hΦ, ← map_mul, ← map_add, hy]

end Transfer

/-- **B-S5a (v2, H-2). Today's `ℚ` instance meets the soundness obligations** on every regular
tower (from `logStage_no`, `drvs_li_spec`, `expLogStage_no`, `rdeFromParam_spec`, with
`combFam_correct`, transferred from the model to every realization). -/
theorem RunParamsE.ofQ_sound : RunParamsE.ofQ.SoundE.{u} checkQ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n T u hu f hreg hs C L _ _ _ _ _ _ ρ
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hreg' : IsRegularTower (T.snoc (.log u hu)) := (isRegularTowerK_rat_iff _).mp hreg
    have hls : logStage (T.D u / u) f = .no := by
      have hs' : (logStage (T.D u / u) f).toC = .no := hs
      revert hs'
      cases logStage (T.D u / u) f <;> intro hs' <;> first | rfl | exact nomatch hs'
    have hκ : ρ.κ = algebraMap ℚ C := RingHom.ext_rat _ _
    apply transfer_negativeK hreg ρ f
    rw [hκ, MDK_ofQ, embK_ofQ]
    let _ : Differential (MO C n) := ⟨MD C T⟩
    have : CharZero (MO C n) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
    exact logStage_no (emb C n) (emb_D C T) (T.D u / u) (MO_log_noNewConstants hreg' C)
      (constantsAlgClosed_MO hreg'.of_snoc C) (constantsAlgClosed_MO hreg' C) f hls
  · intro n T lc w hreg hl C L _ _ _ _ _ _ ρ
    have hreg' : IsRegularTower T := (isRegularTowerK_rat_iff _).mp hreg
    have hκ : ρ.κ = algebraMap ℚ C := RingHom.ext_rat _ _
    apply LI_no_transfer hreg ρ lc w
    rw [hκ, MDK_ofQ, embK_ofQ]
    have hsp := Risch.P11b.drvs_li_spec C Risch.B1.combFam Risch.B1.combFam_correct T hreg' lc w
    change (match (Risch.P11b.drvs Risch.B1.combFam T).li lc w with
      | some (a, []) => a
      | _ => .fail) = .no at hl
    revert hsp hl
    cases (Risch.P11b.drvs Risch.B1.combFam T).li lc w with
    | none => intro _ hl; exact nomatch hl
    | some aq =>
      obtain ⟨a, qs⟩ := aq
      cases qs with
      | cons q qs => intro _ hl; exact nomatch hl
      | nil =>
        intro hsp hl
        simp only at hl
        subst hl
        exact hsp (fun q hq => nomatch hq)
  · intro n T b f hreg hs C L _ _ _ _ _ _ ρ
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hreg' : IsRegularTower (T.snoc (.exp b)) := (isRegularTowerK_rat_iff _).mp hreg
    have hes : Risch.Exp.expLogStage (T.D b) (fun R => [R]) f = .no := by
      have hs' : (Risch.Exp.expLogStage (T.D b) (fun R => [R]) f).toC = .no := hs
      revert hs'
      cases Risch.Exp.expLogStage (T.D b) (fun R => [R]) f <;> intro hs' <;>
        first | rfl | exact nomatch hs'
    have hκ : ρ.κ = algebraMap ℚ C := RingHom.ext_rat _ _
    apply transfer_negativeK hreg ρ f
    rw [hκ, MDK_ofQ, embK_ofQ]
    exact Risch.Exp.expLogStage_no T hreg'.of_snoc b hreg' f C hes
  · intro n T b i g hi hreg hr C L _ _ _ _ _ _ ρ
    have hregT : IsRegularTower T := ((isRegularTowerK_rat_iff _).mp hreg).of_snoc
    have hκ : ρ.κ = algebraMap ℚ C := RingHom.ext_rat _ _
    apply rde_no_transfer hreg.of_snoc ρ
    rw [hκ, MDK_ofQ, embK_ofQ]
    have hP := (Risch.P11b.drvs_spec C Risch.B1.combFam Risch.B1.combFam_correct T hregT).1
    have hsp := Risch.P11b.rdeFromParam_spec T hregT C _ hP ((i : Lvl n) * T.D b) g
    change (match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param
      ((i : Lvl n) * T.D b) g with
      | .sol y => RdeAnsK.sol y
      | .no => RdeAnsK.no
      | _ => RdeAnsK.err) = RdeAnsK.no at hr
    revert hsp hr
    cases Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param ((i : Lvl n) * T.D b) g <;>
      intro hsp hr <;> first | (simp at hr; done) | exact hsp
  · intro n T w _ hreg
    obtain ⟨c, hc⟩ := hreg w.a w.deriv_eq
    exact w.not_const c hc
  · intro n T hc
    unfold checkQ at hc
    cases h : checkTower T with
    | regular => exact (isRegularTowerK_rat_iff T).mpr ((checkTower_regular_iff T).mp h)
    | relation w => rw [h] at hc; exact nomatch hc
    | failed => rw [h] at hc; exact nomatch hc

end Risch.S2b
