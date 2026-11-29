import Risch.TB.Const2b
import Risch.TB.Real3
import Risch.TB.ArgI

/-!
# ADR 0055 stage 2b-ii-b: the walk after the first witness generator

The walk's invariant `WInv` over the exponential `C` (in class `cexpAn r`, all germs analytic at `r`)
is kept by a witness generator's visit, whose generator reads the chosen logarithm `lwC C (evW u)`
of its piece's value (`W_pushW`).
-/

namespace Risch.TB.W0

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I Risch.TB.R3 Risch.TB.AI CompPoly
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

/-- **The walk's value of a lifted `K₀`-polynomial** (a level-0 piece over `K₀`): in the
specialization's domain, read as the polynomial at `X` with coefficients by `κ''`. -/
theorem pieceVal (φ : K₀ →+* K) (hφ : ⇑φ = cf.ι) {b : BSt K₀ K} (W : WInv cf κ'' S C evW X e₀ s b)
    (a₀ : Poly K₀) :
    LW.eval b.s.n (pieceLW 0 (polyMapF φ a₀)) ∈ W.P.A ∧
      F W.P (LW.eval b.s.n (pieceLW 0 (polyMapF φ a₀))) = (CPolynomial.toPoly a₀).eval₂ κ'' X := by
  have he : LW.eval b.s.n (pieceLW 0 (polyMapF φ a₀)) =
      (CPolynomial.toPoly a₀).eval₂ ((upZ b.s.n).comp (Frac.C.comp φ)) (upZ b.s.n Frac.X) := by
    change pv b.s.n ⟨0, polyMapF φ a₀⟩ = _
    rw [pv_zero_upZ, Frac.ofP_eval₂, polyMapF_toPoly, Polynomial.eval₂_map]
    exact Polynomial.hom_eval₂ (CPolynomial.toPoly a₀) (Frac.C.comp φ) (upZ b.s.n) Frac.X
  rw [he]
  induction CPolynomial.toPoly a₀ using Polynomial.induction_on with
  | C c =>
    have hc : ((upZ b.s.n).comp (Frac.C.comp φ)) c = LvlK.cst b.s.n (cf.ι c) := by
      rw [← hφ, cst_eq_upZ]; rfl
    rw [Polynomial.eval₂_C, hc, Polynomial.eval₂_C]
    exact W.hconst c
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact ⟨W.P.A.add_mem hp.1 hq.1, by rw [F_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial k c ih =>
    have hx : upZ b.s.n (Frac.X : LvlK K 0) = LvlK.x b.s.n := by rw [x_eq_upZ]; rfl
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, pow_succ,
      ← mul_assoc, Polynomial.eval₂_X] at ih ⊢
    rw [hx] at ih ⊢
    obtain ⟨hxA, hxv⟩ := W.hx
    exact ⟨W.P.A.mul_mem ih.1 hxA, (F_mul ih.1 hxA).trans (by rw [ih.2, hxv])⟩

end AfterW

section ClassW

open Risch.Analytic LocalSpecF

/-- **An analytic logarithm** of a germ analytic and nonzero at the point (L-4, by `log(f/f(z₀))`). -/
theorem exists_logAn {z₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ ≠ 0) :
    ∃ l ∈ anSub z₀, expAn z₀ l = mk z₀ f hf.meromorphicAt := by
  have hq : AnalyticAt ℂ (fun z => f z / f z₀) z₀ := hf.div analyticAt_const h0
  have hl : AnalyticAt ℂ (fun z => Complex.log (f z / f z₀) + Complex.log (f z₀)) z₀ :=
    (hq.clog (by simp only [div_self h0]; exact Complex.one_mem_slitPlane)).add analyticAt_const
  refine ⟨mk z₀ _ hl.meromorphicAt, ⟨_, hl, rfl⟩, ?_⟩
  rw [expAn_mk hl, mk_eq_mk]
  have hev : ∀ᶠ z in nhds z₀, f z ≠ 0 := hf.continuousAt.eventually_ne h0
  filter_upwards [nhdsWithin_le_nhds hev] with z hz
  simp only [Function.comp, Complex.exp_add, Complex.exp_log (div_ne_zero hz h0), Complex.exp_log h0]
  field_simp

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- (2b-ii-b) **A witness piece's value in class**: a level-0 piece over `K₀`, read at `X` with
coefficients by `κ''` (chosen preimage; `0` off that shape). -/
noncomputable def evC {L : Type u} [Field L] (φ : K₀ →+* K) (κ'' : K₀ →+* L) (X : L) (u : LW K) : L := by
  classical exact if h : ∃ a₀ : Poly K₀, u = pieceLW 0 (polyMapF φ a₀) then
    (CPolynomial.toPoly h.choose).eval₂ κ'' X else 0

/-- **The class facts for a pushed level-0 piece** at a real point (`NV`): its value is in every
invariant state's domain and reads `evC`, with an analytic logarithm. -/
theorem nv_facts {cf : BCfg K₀ K} (φ : K₀ →+* K) (hφ : ⇑φ = cf.ι) (κ : K₀ →+* ℂ) (r : ℝ)
    {S : ExpLog (M (r : ℂ))} {e₀ : ExprK K₀} {s : List (M (r : ℂ))} {a : Poly K}
    (ha : NV φ κ (r : ℂ) a) :
    ∀ b (W : WInv cf ((algebraMap ℂ (M (r : ℂ))).comp κ) S (Real.cexpAn (r : ℂ))
      (evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ))) (X (r : ℂ)) e₀ s b),
      LW.eval b.s.n (pieceLW 0 a) ∈ W.P.A ∧
      F W.P (LW.eval b.s.n (pieceLW 0 a)) = evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ))
        (pieceLW 0 a) ∧
      ∃ l ∈ (Real.cexpAn (r : ℂ)).A, (Real.cexpAn (r : ℂ)).E l =
        evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ)) (pieceLW 0 a) := by
  obtain ⟨a₀, rfl, h0⟩ := ha
  intro b W
  have hex : ∃ a₀' : Poly K₀, pieceLW 0 (polyMapF φ a₀) = pieceLW 0 (polyMapF φ a₀') := ⟨a₀, rfl⟩
  have hev : evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ)) (pieceLW 0 (polyMapF φ a₀)) =
      F W.P (LW.eval b.s.n (pieceLW 0 (polyMapF φ a₀))) := by
    have hd : evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ)) (pieceLW 0 (polyMapF φ a₀)) =
        (CPolynomial.toPoly hex.choose).eval₂ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ)) := by
      unfold evC; exact dif_pos hex
    rw [hd, ← (pieceVal φ hφ W hex.choose).2, ← hex.choose_spec]
  obtain ⟨h1, h2⟩ := pieceVal φ hφ W a₀
  refine ⟨h1, hev.symm, ?_⟩
  rw [hev, h2, ← Polynomial.eval₂_map, eval₂_X_germ]
  exact exists_logAn (analyticAt_eval _ _) h0

end ClassW

end Risch.TB.W0
