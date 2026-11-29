import Risch.TB.Const2b
import Risch.TB.Real3

/-!
# ADR 0055 stage 2b-ii-b: the walk after the first witness generator

The walk's invariant `WInv` over the exponential `C` (in class `cexpAn r`, all germs analytic at `r`)
is kept by a witness generator's visit, whose generator reads the chosen logarithm `lwC C (evW u)`
of its piece's value (`W_pushW`).
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.R3
open Risch.Build (ExpLog zcomb zprod)
open scoped Differential

universe u

set_option linter.unusedSectionVars false

section AfterW

open LocalSpecF

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {L : Type u} [Field L] [Differential L]
variable {cf : BCfg K₀ K} {κ'' : K₀ →+* L} {S : ExpLog L} {C : CExp L} {evW : LW K → L} {X : L}
  {e₀ : ExprK K₀} {s : List L}

/-- The chosen logarithm is one, when there is one. -/
theorem lwC_spec {y : L} (h : ∃ l ∈ C.A, C.E l = y) : lwC C y ∈ C.A ∧ C.E (lwC C y) = y := by
  unfold lwC
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- **A witness generator's visit keeps the invariant** (shift `0`): the new generator reads the
chosen logarithm of its piece's value `evW u`, its radical `evW u`. -/
theorem W_pushW {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b) {sub : List (ExprK K)} {p : ℕ}
    {u : LW K} {s' : StC K} (hv : visitC cf.σ b.L sub b.s p (.genW u 0) = .ok s')
    (hu : LW.eval b.s.n u ∈ W.P.A) (hev : F W.P (LW.eval b.s.n u) = evW u)
    (hlog : ∃ l ∈ C.A, C.E l = evW u) (b' : BSt K₀ K) (hbs : b'.s = s')
    (hanns : b'.anns = b.anns ++ [(p, .genW u 0)]) (hL : b'.L = b.L) (hep : b'.epos = b.epos) :
    Nonempty (WInv cf κ'' S C evW X e₀ s b') := by
  obtain ⟨h0, rfl⟩ := visitC_genW_step hv
  obtain ⟨hlA, hlE⟩ := lwC_spec hlog
  have hF : F W.P (LW.eval b.s.n u) ≠ 0 := by rw [hev, ← hlE]; exact C.E_ne _ hlA
  have hτ : (lwC C (evW u))′ = F W.P (b.s.T.D (LW.eval b.s.n u)) / F W.P (LW.eval b.s.n u) := by
    have h := C.deriv_E _ hlA
    rw [hlE] at h
    rw [F_deriv hu, hev, h, mul_div_cancel_right₀ _ (by rw [← hlE]; exact C.E_ne _ hlA)]
  obtain ⟨Q, hup, ht, htv⟩ := extend_log W.P h0 hu hF _ hτ
  obtain ⟨bs, anns, Lb, epos, isE, gp, evs, m0, base⟩ := b'
  simp only at hbs hanns hL hep ⊢
  subst hbs hanns hL hep
  have hsh : shadow κ'' S C evW X e₀ s b.epos (b.anns ++ [(p, .genW u 0)]) =
      ⟨(shadow κ'' S C evW X e₀ s b.epos b.anns).th ++ [lwC C (evW u)],
        (shadow κ'' S C evW X e₀ s b.epos b.anns).rd ++ [evW u],
        (shadow κ'' S C evW X e₀ s b.epos b.anns).ent⟩ := by
    rw [shadow_snoc]; rfl
  have hthl := W.hlen.1
  have hrdl := W.hlen.2.1
  have hcar : ∀ c, LvlK.cst b.s.n c ∈ W.P.A →
      LvlK.cst (b.s.n + 1) c ∈ Q.A ∧ F Q (LvlK.cst (b.s.n + 1) c) = F W.P (LvlK.cst b.s.n c) :=
    fun c hc => hup _ hc
  refine ⟨⟨Q, ?_, fun c₀ => ?_, fun i => ?_, ?_, fun j => ?_, ?_, fun j => ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := W.hx
    obtain ⟨g1, g2⟩ := hup _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := W.hconst c₀
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · obtain ⟨h1, h2⟩ := W.hsym i
    obtain ⟨g1, g2⟩ := hcar _ h1
    exact ⟨g1, g2.trans h2⟩
  · intro pv hpv
    change pv ∈ b.s.val.map (fun pv => (pv.1, LvlK.up pv.2)) at hpv
    obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
    obtain ⟨h1, h2⟩ := W.hval pv0 hpv0
    obtain ⟨g1, g2⟩ := hup _ h1
    exact ⟨g1, g2.trans h2⟩
  · change Fin (b.s.n + 1) at j
    rw [hsh]
    simp only [StC.pushW]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.theta, TowerK.rad, Fin.lastCases_last]
      obtain ⟨hu', huv⟩ := hup _ hu
      refine ⟨ht, hu', ?_, ?_, ?_, ?_⟩
      · exact htv.trans (by
          rw [Fin.val_last, List.getD_append_right _ _ _ _ (le_of_eq hthl), hthl, Nat.sub_self]; rfl)
      · exact huv.trans (hev.trans (by
          rw [Fin.val_last, List.getD_append_right _ _ _ _ (le_of_eq hrdl), hrdl, Nat.sub_self]; rfl))
      · exact htv.symm ▸ hlA
      · exact (congrArg C.E htv).trans (hlE.trans (hev.symm.trans huv.symm))
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hθ i
      obtain ⟨g1, g2⟩ := hup _ h1
      obtain ⟨g3, g4⟩ := hup _ h2
      rw [thetaK_castSucc, radK_castSucc]
      refine ⟨g1, g3, ?_, ?_, g2.symm ▸ h5, (congrArg C.E g2).trans (h6.trans g4.symm)⟩
      · exact g2.trans (h3.trans (by
          rw [Fin.val_castSucc, List.getD_append _ _ _ _ (by rw [hthl]; exact i.isLt)]))
      · exact g4.trans (h4.trans (by
          rw [Fin.val_castSucc, List.getD_append _ _ _ _ (by rw [hrdl]; exact i.isLt)]))
  · intro i hi
    rw [hsh]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := W.hled i hi
    obtain ⟨g1, g2⟩ := hcar _ h1
    obtain ⟨g3, g4⟩ := hcar _ h2
    exact ⟨g1, g3, g2.trans h3, g4.trans h4, g2.symm ▸ h5, (congrArg C.E g2).trans (h6.trans g4.symm)⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact StC.shF_pushW_last b.s W.hshl _ 0
    · rw [StC.shF_pushW_castSucc b.s W.hshl _ 0 i]; exact W.hsh i
  · show (b.s.sh ++ [0]).length = b.s.n + 1
    rw [List.length_append, W.hshl]; rfl
  · rw [hsh]
    refine ⟨?_, ?_, W.hlen.2.2⟩
    · rw [List.length_append, hthl]; rfl
    · rw [List.length_append, hrdl]; rfl

/-- **The witness pushes keep the invariant** (no shifts): every pushed piece's value is in the
specialization's domain and reads `evW u`, with a logarithm in `C`. The pushes only add witness
annotations at `p`. -/
theorem push_fold_W {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ} {rn : BRun K}
    (hshift : rn.shift = []) :
    ∀ (ws : List (LW K)) (b0 bb : BSt K₀ K), WInv cf κ'' S C evW X e₀ s b0 →
      (∀ u ∈ ws, ((∀ b (W : WInv cf κ'' S C evW X e₀ s b), LW.eval b.s.n u ∈ W.P.A ∧
        F W.P (LW.eval b.s.n u) = evW u) ∧ ∃ l ∈ C.A, C.E l = evW u) ∨ CovX b0.s.T u) →
      ws.foldl (pushF cf sub sub0 p rn) (.go b0) = .go bb →
      Nonempty (WInv cf κ'' S C evW X e₀ s bb) ∧ bb.L = b0.L ∧ bb.epos = b0.epos ∧
        ∃ R, bb.anns = b0.anns ++ R ∧ ∀ pa ∈ R, pa.1 = p ∧ ∃ u h, pa.2 = .genW u h
  | [], b0, bb, W, _, h => by
    cases h; exact ⟨⟨W⟩, rfl, rfl, [], (List.append_nil _).symm, by simp⟩
  | u :: ws, b0, bb, W, hU, h => by
    rw [List.foldl_cons] at h
    have hlk : lookD rn.shift p 0 = 0 := by rw [hshift]; rfl
    cases hp : pushF cf sub sub0 p rn (.go b0) u with
    | go b1 =>
      have hp0 := hp
      have hU' : ∀ u' ∈ ws, ((∀ b (W : WInv cf κ'' S C evW X e₀ s b), LW.eval b.s.n u' ∈ W.P.A ∧
          F W.P (LW.eval b.s.n u') = evW u') ∧ ∃ l ∈ C.A, C.E l = evW u') ∨ CovX b1.s.T u' :=
        fun u' hu' => (hU u' (List.mem_cons_of_mem _ hu')).imp id (CovX.mono hp0)
      rw [hp] at h
      unfold pushF at hp
      dsimp only at hp
      split_ifs at hp with h0
      · cases hp; exact push_fold_W hshift ws b0 bb W hU' h
      split at hp
      · cases hp; exact push_fold_W hshift ws b0 bb W hU' h
      rename_i hsp
      split at hp
      · rename_i s' hv
        rw [hlk] at hv
        injection hp with hb1
        rcases hU u List.mem_cons_self with ⟨hU0, hlog0⟩ | ⟨j, a, rfl, ha, hj⟩
        swap
        · exfalso
          have hin := cov_X b0.s.T hj a ha
          rw [← InSp_iff] at hin
          change (spanQS b0.s.T.w (b0.s.T.D (pv b0.s.n ⟨j + 1, a⟩) / pv b0.s.n ⟨j + 1, a⟩)).isSome at hin
          unfold pv at hin
          rw [hsp] at hin
          cases hin
        obtain ⟨hu, hev⟩ := hU0 b0 W
        obtain ⟨W1⟩ := W_pushW W hv hu hev hlog0 b1 (by rw [← hb1])
          (by rw [← hb1, hlk]) (by rw [← hb1]) (by rw [← hb1])
        obtain ⟨W2, h1, h2, R, hR, hRp⟩ := push_fold_W hshift ws b1 bb W1 hU' h
        refine ⟨W2, h1.trans (by rw [← hb1]), h2.trans (by rw [← hb1]), (p, .genW u 0) :: R,
          by rw [hR, ← hb1, hlk]; simp, ?_⟩
        intro pa hpa
        rcases List.mem_cons.mp hpa with rfl | hpa
        · exact ⟨rfl, u, 0, rfl⟩
        · exact hRp pa hpa
      · cases hp
    | _ =>
      rw [hp, SF.pushF_fold_nongo cf sub sub0 p rn ws _ (fun _ h' => by cases h')] at h
      cases h

end AfterW

end Risch.TB.W0
