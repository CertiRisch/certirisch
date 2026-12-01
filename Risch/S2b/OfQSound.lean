import Risch.S2b.OfQ
import Risch.S2b.Log
import Risch.Const.OfQSoundK
import Risch.P11b.Spec.Drvs
import Risch.P11b.Spec.RdeFromParam
import Risch.B1.Comb
import Risch.S2b.Total
import Risch.Spec.Tower.P11bFields
import Risch.Run.LogStageTotal
import Risch.Const.OfQK
import Risch.Structure.Switch
import Risch.QLog.Headline
import Risch.S2b.Sound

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


section CheckOfQ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **(conservativity)** at `K₀ = ℚ`, the run's check of an exp stage's `ok` is today's: the root
sums pass `rootOkG`, and the remainder's Laurent entry. -/
theorem checkOkEK_ofQ (η₀ : K) (f v₀ : Frac K) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K))) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    checkOkEK (Rat.castHom K) η₀ f v₀ logs (roots.map RootSumC.ofQ) =
      if roots.all rootOkG then Risch.Exp.laurentEntryX (f - v₀′ -
        (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum - (roots.map contribG).sum)
      else none := by
  let _ : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  have hι : (Frac.C : K →+* Frac K).comp (Rat.castHom K) = Rat.castHom (Frac K) :=
    Subsingleton.elim _ _
  have hl : ∀ q : ℚ, (Frac.C : K →+* Frac K) (Rat.castHom K q) = (q : Frac K) := by
    intro q; rw [← RingHom.comp_apply, hι]; rfl
  unfold checkOkEK remEK
  simp only [List.all_map, Function.comp_def, hι, rootOkC_ofQ, List.map_map, contribK_ofQ, hl]

end CheckOfQ

/-- **B-S5b (v2, H-2). Today's `ℚ` instance meets the totality obligations** on every regular
tower: the stages never err and their `ok`s pass the run's checks (`logStage_ne_err_any`,
`expLogStage_ne_err_any`), limited integration cites nothing and never fails (`drvs_li_total`,
`drvs_li_nil`), its `sol`s pass the IPP check (`drvs_li_spec`), and the coefficient RDE at `i·Db`
answers `sol` or `no` (`rdeFromParam_qlog`: `i·Db` is a ℚ-log form) with checked `sol`s. -/
theorem RunParamsE.ofQ_total : RunParamsE.ofQ.TotalE checkQ := by
  -- today's `li` cites nothing on a regular tower
  have hli : ∀ {n} (T : Tower n), IsRegularTower T → ∀ lc w : Lvl n,
      ∃ r, (Risch.P11b.drvs Risch.B1.combFam T).li lc w = some (r, []) ∧ r ≠ .fail := by
    intro n T hreg lc w
    obtain ⟨r, qs, h, hr⟩ := Risch.P11b.drvs_li_total Risch.B1.combFam Risch.B1.combFam_correct T
      hreg lc w
    have hqs := Risch.S1.drvs_li_nil T hreg lc w r qs h
    subst hqs
    exact ⟨r, h, hr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n T u hu f hreg
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hreg' : IsRegularTower (T.snoc (.log u hu)) := (isRegularTowerK_rat_iff _).mp hreg
    have hst : RunParamsE.ofQ.stage T u f = (logStage (T.D u / u) f).toC := rfl
    cases h : logStage (T.D u / u) f with
    | no => left; rw [hst, h]; rfl
    | err => exact absurd h (logStage_ne_err_any T hreg'.of_snoc u hu hreg' f (fun R => [R]))
    | ok v₀ logs roots p =>
      right
      refine ⟨v₀, logs, roots.map RootSumC.ofQ, p, by rw [hst, h]; rfl, ?_,
        logStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ f h⟩
      let _ : Differential (Frac (Lvl n)) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
      obtain ⟨hr, hp⟩ := logStage_ok_cond (T.D u / u) f h
      have hk := checkOkK_ofQ (K := Lvl n) (T.D u / u) (show Frac (Lvl n) from f) v₀ logs roots
      have : roots.all rootOkG = true := List.all_eq_true.mpr hr
      simp only [this, ↓reduceIte] at hk
      show checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs (roots.map RootSumC.ofQ) = some p
      rw [cst_eq_castHom]
      exact hk.trans hp
  · exact ofQ_stage0_ok
  · intro n T u hu lc hreg
    have hregT : IsRegularTower T := ((isRegularTowerK_rat_iff _).mp hreg).of_snoc
    obtain ⟨r, h, hr⟩ := hli T hregT lc (T.D u / u)
    change (match (Risch.P11b.drvs Risch.B1.combFam T).li lc (T.D u / u) with
      | some (a, []) => a
      | _ => .fail) ≠ .fail
    rw [h]
    exact hr
  · intro n T u hu p b c hreg h
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hregT : IsRegularTower T := ((isRegularTowerK_rat_iff _).mp hreg).of_snoc
    obtain ⟨r, hl, -⟩ := hli T hregT p.leadingCoeff (T.D u / u)
    change (match (Risch.P11b.drvs Risch.B1.combFam T).li p.leadingCoeff (T.D u / u) with
      | some (a, []) => a
      | _ => .fail) = .sol b c at h
    rw [hl] at h
    simp only at h
    subst h
    have hsp := Risch.P11b.drvs_li_spec (AlgebraicClosure ℚ) Risch.B1.combFam
      Risch.B1.combFam_correct T hregT p.leadingCoeff (T.D u / u)
    rw [hl] at hsp
    obtain ⟨hc, he⟩ := hsp
    simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨he, hc⟩
  · intro n T b f hreg
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hreg' : IsRegularTower (T.snoc (.exp b)) := (isRegularTowerK_rat_iff _).mp hreg
    have hst : RunParamsE.ofQ.stageE T b f =
        (Risch.Exp.expLogStage (T.D b) (fun R => [R]) f).toC := rfl
    cases h : Risch.Exp.expLogStage (T.D b) (fun R => [R]) f with
    | no => left; rw [hst, h]; rfl
    | err => exact absurd h (Risch.Exp.expLogStage_ne_err_any T hreg'.of_snoc b hreg' f)
    | ok v₀ logs roots s a =>
      right
      obtain ⟨hlogs, -⟩ := Risch.Exp.expLogStage_ok_logs_ne_zero
        (fun x q hx => lvlToRat_sound n x q hx) _ _ _ h
      refine ⟨v₀, logs, roots.map RootSumC.ofQ, (s, a), by rw [hst, h]; rfl, ?_, hlogs⟩
      obtain ⟨lr, hlr⟩ := Risch.Exp.expLogStage_ok_tail (T.D b) (fun R => [R]) f h (by simp)
        (by simp)
      obtain ⟨logs', roots', s', a', he, -, hr, hL⟩ := Risch.Exp.expLogTail_some _ _ _ _ _ hlr
      simp only [Risch.Exp.LogResE.ok.injEq] at he
      obtain ⟨hv, hl', hr', hs', ha'⟩ := he
      subst hl' hr' hs' ha'
      let _ : Differential (Frac (Lvl n)) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X)⟩
      have hk := checkOkEK_ofQ (K := Lvl n) (T.D b) f v₀ logs roots
      have : roots.all rootOkG = true := List.all_eq_true.mpr hr
      rw [this, if_pos rfl] at hk
      show checkOkEK (LvlK.cst n) (T.D b) f v₀ logs (roots.map RootSumC.ofQ) = some (s, a)
      rw [cst_eq_castHom, hk]
      first | (rw [hv] at hL; exact hL) | (rw [← hv] at hL; exact hL)
  · intro n T b i g hi hreg
    let _ : Differential (Lvl n) := ⟨T.D⟩
    have hregT : IsRegularTower T := ((isRegularTowerK_rat_iff _).mp hreg).of_snoc
    have hq : Risch.QLog.IsQLogForm ((i : Lvl n) * T.D b) := by
      refine ⟨(i : Lvl n) * b, [], by simp, ?_⟩
      simp only [List.map_nil, List.sum_nil, add_zero]
      show _ = T.D ((i : Lvl n) * b)
      have h0 : T.D (i : Lvl n) = 0 := by
        rw [← eq_intCast (algebraMap ℤ (Lvl n)), Derivation.map_algebraMap]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h0, mul_zero, add_zero]
    have hsp := Risch.P11b.rdeFromParam_spec T hregT (AlgebraicClosure ℚ) _
      (Risch.P11b.drvs_spec (AlgebraicClosure ℚ) Risch.B1.combFam Risch.B1.combFam_correct T
        hregT).1 ((i : Lvl n) * T.D b) g
    rcases Risch.S1.rdeFromParam_qlog T hregT ((i : Lvl n) * T.D b) g hq with ⟨y, hy⟩ | hn
    · refine ⟨fun he => ?_, fun y' hy' => ?_⟩
      · change (match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param
          ((i : Lvl n) * T.D b) g with
          | .sol y => RdeAnsK.sol y
          | .no => RdeAnsK.no
          | _ => RdeAnsK.err) = RdeAnsK.err at he
        rw [hy] at he
        exact nomatch he
      · change (match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param
          ((i : Lvl n) * T.D b) g with
          | .sol y => RdeAnsK.sol y
          | .no => RdeAnsK.no
          | _ => RdeAnsK.err) = RdeAnsK.sol y' at hy'
        rw [hy] at hy' hsp
        simp only [RdeAnsK.sol.injEq] at hy'
        subst hy'
        simp only [rdeCheckK, decide_eq_true_eq]
        exact hsp
    · refine ⟨fun he => ?_, fun y' hy' => ?_⟩
      · change (match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param
          ((i : Lvl n) * T.D b) g with
          | .sol y => RdeAnsK.sol y
          | .no => RdeAnsK.no
          | _ => RdeAnsK.err) = RdeAnsK.err at he
        rw [hn] at he
        exact nomatch he
      · change (match Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.combFam T).param
          ((i : Lvl n) * T.D b) g with
          | .sol y => RdeAnsK.sol y
          | .no => RdeAnsK.no
          | _ => RdeAnsK.err) = RdeAnsK.sol y' at hy'
        rw [hn] at hy'
        exact nomatch hy'
  · exact fun T => checkQ_ne_failed T


/-- **B-S5 (v2, H-2; decision 5). Conservativity at `ℚ` by answer kind, for the concrete
`RunParamsE.ofQ`** (no hypothesis): on every `ℚ` tower `rischK₀E` answers the kind today's `risch`
answers. On an irregular tower both answer `invalidTower` (the same check). On a regular one both
are total (B-S3 with B-S5b; `risch_ne_unknown`) and sound (B-S2 with B-S5a; `risch_sound`) in a
realization that exists (`exists_realization`), so an `integral` and a `notElementary` cannot
meet. -/
theorem rischK₀E_ofQ {n : ℕ} (T : Tower n) (f : Lvl n) :
    kindK (rischK₀E RunParamsE.ofQ checkQ T f) = kindQ (Risch.risch T f) := by
  cases hc : checkTower T with
  | failed => exact absurd hc (checkTower_ne_failed T)
  | relation w =>
    have h1 : rischK₀E RunParamsE.ofQ checkQ T f = .invalidTower w.toK := by
      unfold rischK₀E checkQ
      beta_reduce
      rw [hc]
      rfl
    have h2 : Risch.risch T f = .invalidTower w := by
      show B1.rischW T f = _
      unfold B1.rischW
      rw [hc]
    rw [h1, h2]
    rfl
  | regular =>
    have hreg : IsRegularTower T := (checkTower_regular_iff T).mp hc
    have hregK : IsRegularTowerK T := (isRegularTowerK_rat_iff T).mpr hreg
    obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization T hreg (AlgebraicClosure ℚ)
    have hK := rischK₀E_sound RunParamsE.ofQ checkQ RunParamsE.ofQ_sound.{0} T f ρ.toK
    have hQ := risch_sound T f ρ
    have hKt := rischK₀E_total RunParamsE.ofQ checkQ RunParamsE.ofQ_total
      (fun T h => RunParamsE.ofQ_sound.{0}.check_regular T h) T f
    have hQt := Risch.QLog.risch_ne_unknown T f
    revert hK hQ hKt hQt
    generalize rischK₀E RunParamsE.ofQ checkQ T f = rK
    generalize Risch.risch T f = rQ
    intro hK hQ hKt hQt
    cases rK with
    | unknown => exact absurd rfl hKt
    | invalidTower w => exact absurd hregK hK
    | integral c h =>
      cases rQ with
      | integral => rfl
      | notElementary => exact absurd hK.anyConstants hQ
      | unknown r => exact absurd rfl (hQt r)
      | invalidTower w => exact absurd hreg hQ
    | notElementary =>
      cases rQ with
      | integral c h => exact absurd hQ.anyConstants hK
      | notElementary => rfl
      | unknown r => exact absurd rfl (hQt r)
      | invalidTower w => exact absurd hreg hQ

end Risch.S2b
