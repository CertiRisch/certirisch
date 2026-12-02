import Risch.S2b.K1.ExpParamTotal

/-!
# E1b-T2: the drivers over `K₀` never fail on a regular tower (the port of `Risch.P11b`'s
`DrvsTotal`, with the structural check of `RunWAll`'s `drvs_param_check`)

Generic in the readers (`ops0`, `ops`), the log test and the log-tower LimitedIntegrate (assumed
never `.fail` where the drivers use it); the oracle is correct, the `ToRat` readers lawful. Each
level is its own model (`φ = id`, no new constants by regularity). Of the weak normalizer only
`q ≠ 0` is used (`weakNormWitGK_fst_ne_zero`): no N4, no completeness of `ops.posIntRoots`.
-/

namespace Risch.S2b.K1

open Polynomial Risch.Rde Risch.Run Risch.Exp Risch.P11b
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- `liFromParamK` answers, never with `.fail`, when the parametric answer exists. -/
theorem liFromParamK_total {K : Type} [Field K] [DecidableEq K] [CharZero K] (rd : K → Option ℚ)
    {Q : Type} (ans : Option (ParamRdeAns K 2 × List Q)) (h : ans ≠ none) :
    ∃ r qs, liFromParamK rd ans = some (r, qs) ∧ r ≠ .fail := by
  rcases ans with _ | ⟨a, qs⟩
  · exact absurd rfl h
  unfold liFromParamK
  dsimp only
  split
  · exact ⟨_, _, rfl, fun h => by cases h⟩
  · exact ⟨_, _, rfl, fun h => by cases h⟩

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

section Gen
variable (ops0 : Risch.S2b.ExpOps K₀ K₀) (ops : ∀ n, Risch.S2b.ExpOps K₀ (LvlK K₀ n))
  (isLog : ∀ {n : ℕ}, TowerK K₀ n → Bool)
  (liLog : ∀ {n : ℕ}, TowerK K₀ n → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
  (orc : ElemOracleFamK K₀)

set_option maxHeartbeats 4000000 in
/-- **Every parametric answer of `drvsK` is checked** (no hypotheses; the port of
`drvs_param_check`). -/
theorem drvsK_param_check :
    ∀ {n : ℕ} (T : TowerK K₀ n) (f : LvlK K₀ n) (M : ℕ) (g : Fin M → LvlK K₀ n) a qs,
      (drvsK ops0 ops isLog liLog orc T).param f M g = some (a, qs) →
      letI : Differential (LvlK K₀ n) := ⟨T.D⟩
      ansCheckX f g a = true
  | 0, .base, f, M, g, a, qs, h => by
    let _ : Differential K₀ := ⟨0⟩
    obtain ⟨a', ha', he⟩ := Option.map_eq_some_iff.mp h
    have hae : a' = a := congrArg Prod.fst he
    subst hae
    have hW : baseParamWK ops0 f g = some a' := ha'
    unfold baseParamWK at hW
    obtain ⟨⟨a'', qs''⟩, hv, he'⟩ := Option.map_eq_some_iff.mp hW
    have hae' : a'' = a' := he'
    subst hae'
    exact viaWeak_check (Q := Unit) _ _ _ (fun f' m g' a qs h => by
      obtain ⟨a₀, ha₀, he₀⟩ := Option.map_eq_some_iff.mp h
      have : a₀ = a := congrArg Prod.fst he₀
      subst this
      have hb := ha₀
      unfold baseParamXK at hb
      dsimp only at hb
      split_ifs at hb with hh hE hchk
      cases hb
      exact hchk) f g a'' qs'' hv
  | _, .snoc T' (.log u hu), f, M, g, a, qs, h => by
    rename_i n
    let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
    have h' : ((paramPrimXK (ops _) (T'.D u / u) (drvsK ops0 ops isLog liLog orc T').li
        (logDeriv3K orc T') (drvsK ops0 ops isLog liLog orc T').param (ofLK f)
        (fun i => ofLK (g i))).map (fun r => (r.1, r.2.map (PLDQ.liftK (.log u hu))))) =
          some (a, qs) := h
    obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
    have hra : ra = a := congrArg Prod.fst hfr
    subst hra
    unfold paramPrimXK at hr
    exact viaWeak_check _ _ _ (fun f' m g' a' qs' h'' =>
      paramPrimX0_ansCheckG _ _ _ _ f' g' a' qs' h'') _ _ _ _ hr
  | _, .snoc T' (.exp b0), f, M, g, a, qs, h => by
    rename_i n
    let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
    have h' : paramExpXK orc (ops _) T' b0 (drvsK ops0 ops isLog liLog orc T').param f g =
        some (a, qs) := h
    unfold paramExpXK at h'
    exact viaWeak_check _ _ _ (fun f' m g' a' qs' h'' =>
      paramExpX0K_ansCheck T' b0 orc _ _ _ a' qs' h'') _ _ _ _ h'

/-- An answering parametric driver answers with checked answers. -/
theorem drvsK_param_checked {n : ℕ} (T : TowerK K₀ n)
    (h : ∀ f M g, (drvsK ops0 ops isLog liLog orc T).param f M g ≠ none) :
    letI : Differential (LvlK K₀ n) := ⟨T.D⟩
    ∀ b' M rhs, ∃ a qs, (drvsK ops0 ops isLog liLog orc T).param b' M rhs = some (a, qs) ∧
      ansCheckX b' rhs a = true := by
  intro b' M rhs
  obtain ⟨⟨a, qs⟩, ha⟩ := Option.ne_none_iff_exists'.mp (h b' M rhs)
  exact ⟨a, qs, ha, drvsK_param_check ops0 ops isLog liLog orc T b' M rhs a qs ha⟩

set_option maxHeartbeats 4000000 in
/-- **The drivers over `K₀` never fail on a regular tower** (S2 and S6b over `K₀`; the port of
`drvs_total`): the parametric driver answers, and LimitedIntegrate answers without `.fail`. -/
theorem drvsK_total_gen (hc : Risch.S2b.E1b.OracleCorrectAllK orc)
    (hL0 : OracleSpec.ToRatLawful K₀) (hL : ∀ n, OracleSpec.ToRatLawful (LvlK K₀ n))
    (hliB : ∀ f w, liLog (TowerK.base : TowerK K₀ 0) f w ≠ .fail)
    (hliL : ∀ {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0), isLog T' = true →
      IsRegularTowerK (T'.snoc (.log u hu)) → ∀ f w, liLog (T'.snoc (.log u hu)) f w ≠ .fail) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T →
      (∀ f M g, (drvsK ops0 ops isLog liLog orc T).param f M g ≠ none) ∧
        ∀ f w, ∃ r qs, (drvsK ops0 ops isLog liLog orc T).li f w = some (r, qs) ∧ r ≠ .fail
  | 0, .base, _ => by
    refine ⟨fun f M g => ?_, fun f w => ⟨_, [], rfl, hliB f w⟩⟩
    obtain ⟨a, ha, -⟩ := baseParamWK_isSome ops0 f g
    show (baseParamWK ops0 f g).map (fun a => (a, [])) ≠ none
    rw [ha]
    simp
  | _, .snoc T' (.log u hu), hreg => by
    rename_i n
    have hreg' := hreg.of_snoc
    obtain ⟨ih1, ih2⟩ := drvsK_total_gen hc hL0 hL hliB hliL T' hreg'
    have hb := drvsK_param_checked ops0 ops isLog liLog orc T' ih1
    let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
    have hparam : ∀ f M g, (drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param f M g ≠
        none := by
      intro f M g
      let φ := RingHom.id (LvlK K₀ n)
      have hD : ∀ x, φ x′ = (φ x)′ := fun _ => rfl
      have hnc : ModelNoNewConstants (pm φ (Kind.prim.tp (T'.D u / u))) := by
        rw [pm_id_eqK]
        exact hnc_of_regularK T' (.log u hu) hreg _ (fun _ => rfl)
      obtain ⟨a, qs, ha, -⟩ := paramPrimXK_isSome φ (ops _) hD (T'.D u / u) hnc
        (drvsK ops0 ops isLog liLog orc T').li ih2 (logDeriv3K orc T')
        (logDeriv3K_ne_none orc hc hL0 hL T' hreg') (fun α z qs h => logDeriv3K_yes orc T' α z qs h)
        (drvsK ops0 ops isLog liLog orc T').param hb (ofLK f) (fun i => ofLK (g i))
      show (paramPrimXK (ops _) (T'.D u / u) (drvsK ops0 ops isLog liLog orc T').li
        (logDeriv3K orc T') (drvsK ops0 ops isLog liLog orc T').param
        (ofLK f) (fun i => ofLK (g i))).map (fun r => (r.1, r.2.map (PLDQ.liftK (.log u hu)))) ≠
          none
      rw [ha]
      simp
    refine ⟨hparam, fun f w => ?_⟩
    by_cases hLg : isLog T' = true
    · refine ⟨_, [], ?_, hliL T' u hu hLg hreg f w⟩
      show (if isLog T' then _ else _) = _
      simp only [hLg, ↓reduceIte]
    · have e : (drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).li f w =
          liFromParamK ToRat.toRat?
            ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) := by
        have hLg' : isLog T' = false := Bool.eq_false_iff.mpr hLg
        show (if isLog T' then _ else _) = _
        simp only [hLg', Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [e]
      exact liFromParamK_total _ _ (hparam 0 2 _)
  | _, .snoc T' (.exp b0), hreg => by
    rename_i n
    obtain ⟨ih1, -⟩ := drvsK_total_gen hc hL0 hL hliB hliL T' hreg.of_snoc
    have hb := drvsK_param_checked ops0 ops isLog liLog orc T' ih1
    let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
    refine ⟨fun f M g => ?_, fun f w => ?_⟩
    · obtain ⟨a, qs, ha, -⟩ := paramExpXK_isSome T' b0 orc hc (ops _) hreg
        (drvsK ops0 ops isLog liLog orc T').param hb f g
      show paramExpXK orc (ops _) T' b0 (drvsK ops0 ops isLog liLog orc T').param f g ≠ none
      rw [ha]
      simp
    · have e : (drvsK ops0 ops isLog liLog orc (T'.snoc (.exp b0))).li f w =
          liFromParamK (K := LvlK K₀ (n + 1)) ToRat.toRat?
            ((paramExpLI (T'.D b0) (drvsK ops0 ops isLog liLog orc T').param (m := 2)
              ![ofLK f, -ofLK w]).map fun r => (r.1, r.2.map (PLDQ.liftK (.exp b0)))) := by
        simp only [drvsK]
      rw [e]
      apply liFromParamK_total (K := LvlK K₀ (n + 1))
      obtain ⟨r, hr⟩ := paramExpLIK_isSome T' b0 hreg (drvsK ops0 ops isLog liLog orc T').param hb
        (m := 2) ![ofLK f, -ofLK w]
      rw [hr]
      simp

end Gen

end Risch.S2b.K1
