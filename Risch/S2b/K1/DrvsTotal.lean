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

/-! ## Structural: the `sol` answers of `liFromParamK` and `rdeFromParamK` solve -/

section Sol

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

open Risch.Linear in
/-- **`liFromParamK`'s `sol` solves** (`c′ = 0`, `f = b′ + c·w`), for a checked parametric answer
(the `sol` half of `liFromParam_spec`, without its model; any reader). -/
theorem liFromParamK_sol (rd : K → Option ℚ) {Q : Type} (ans : Option (ParamRdeAns K 2 × List Q))
    (f w : K) (hck : ∀ a qs, ans = some (a, qs) → ansCheckX 0 ![f, -w] a = true) (b c : K)
    (qs : List Q) (h : liFromParamK rd ans = some (.sol b c, qs)) : c′ = 0 ∧ f = b′ + c * w := by
  unfold liFromParamK at h
  rcases ans with _ | ⟨ans, qs'⟩
  · cases h
  dsimp only at h
  have hcheck : ans.Check 0 ![f, -w] := (ansCheckX_iff _ _ _).mp (hck ans qs' rfl)
  cases hs : solveSel (Rat.castHom K) rd ans.s (1 + ans.r)
      (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)) with
  | inr y => rw [hs] at h; cases h
  | inl x =>
    rw [hs] at h
    dsimp only at h
    have hconst : ∀ j, (Arr.toVec (1 + ans.r) x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom K) rd ans.s (1 + ans.r) _ _
        (fun i j => by rw [Arr.toMatrix_ofMatrix]; exact hcheck.1 _ _)
        (fun i => by
          rw [Arr.toVec_ofFn]
          show (-ans.A i 0)′ = 0
          rw [Derivation.map_neg, hcheck.1 i 0, neg_zero])
        x hs
    have hsol := (solveSel_eq (Rat.castHom K) rd ans.s (1 + ans.r)
      (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans))).trans
      (solveArr_eq ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans)) (Array.ofFn (liRhs ans)))
    rw [hs, Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
    have hspec := solve_spec ans.s (1 + ans.r) (liMat ans) (liRhs ans)
    rw [← hsol] at hspec
    try simp only [Sum.map_inl] at hspec
    set xv := Arr.toVec (1 + ans.r) x with hxv
    set c' := xv (Fin.castAdd ans.r 0)
    let d : Fin ans.r → K := fun j => xv (Fin.natAdd 1 j)
    have happ : Fin.append ![c'] d = xv := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left, Subsingleton.elim i 0]; rfl
      · rw [Fin.append_right]
    have hA : ∀ l, ∑ j, ans.A l j * Fin.append ![1, c'] d j = 0 := by
      intro l
      rw [li_row_expand, happ]
      have hl := congrFun hspec l
      simp only [Matrix.mulVec, dotProduct, liMat, liRhs] at hl
      rw [hl, add_neg_cancel]
    have hc : IsConstVec (![1, c'] : Fin 2 → K) := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Derivation.map_one_eq_zero _
      · rw [Subsingleton.elim i 0]; exact hconst _
    have hd : IsConstVec d := fun j => hconst _
    have hsound := ParamRdeAns.sound 0 ![f, -w] ans hcheck ![1, c'] d hc hd hA
    simp only [zero_mul, add_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, mul_neg] at hsound
    injection h with h1
    injection h1 with hb _
    injection hb with hb1 hc1
    subst hb1 hc1
    refine ⟨hconst _, ?_⟩
    have e : (∑ j : Fin ans.r, xv (Fin.natAdd 1 j) * ans.f j) = ∑ j, d j * ans.f j := rfl
    rw [e, hsound]
    ring

open Risch.Linear in
/-- **`rdeFromParamK`'s `sol` solves**, for any driver whose answers are checked (the port of
`rdeFromParam_sol` to any field and reader). -/
theorem rdeFromParamK_sol (rd : K → Option ℚ) {Q : Type}
    (P : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hck : ∀ f M g a qs, P f M g = some (a, qs) → ansCheckX f g a = true)
    (f g y : K) (h : rdeFromParamK rd P f g = .sol y) : y′ + f * y = g := by
  unfold rdeFromParamK at h
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs⟩
  · rw [hans] at h; cases h
  rw [hans] at h
  dsimp only at h
  have hcheck : ans.Check f ![g] := (ansCheckX_iff _ _ _).mp (hck f 1 ![g] ans qs hans)
  set Am : Matrix (Fin ans.s) (Fin ans.r) K := fun l j => ans.A l (Fin.natAdd 1 j)
  set u : Fin ans.s → K := fun l => -ans.A l 0
  have hsol := (solveSel_eq (Rat.castHom K) rd ans.s ans.r
    (Arr.ofMatrix Am) (Array.ofFn u)).trans (solveArr_eq ans.s ans.r (Arr.ofMatrix Am) (Array.ofFn u))
  rw [Arr.toMatrix_ofMatrix, Arr.toVec_ofFn] at hsol
  have hspec := solve_spec ans.s ans.r Am u
  cases hs : solveSel (Rat.castHom K) rd ans.s ans.r (Arr.ofMatrix Am) (Array.ofFn u) with
  | inr y' => rw [hs] at h; dsimp only at h; split_ifs at h
  | inl x =>
    rw [hs] at h
    dsimp only at h
    cases h
    have hconst : ∀ j, (Arr.toVec ans.r x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom K) rd ans.s ans.r _ _
        (fun i j => by rw [Arr.toMatrix_ofMatrix]; exact hcheck.1 _ _)
        (fun i => by
          rw [Arr.toVec_ofFn]
          show (-ans.A i 0)′ = 0
          rw [Derivation.map_neg, hcheck.1 i 0, neg_zero])
        x hs
    rw [hs] at hsol
    rw [← hsol] at hspec
    try simp only [Sum.map_inl] at hspec
    set d := Arr.toVec ans.r x with hd
    have hA : ∀ l, ∑ j, ans.A l j * Fin.append ![1] d j = 0 := by
      intro l
      rw [rde_row_expand]
      have hl := congrFun hspec l
      simp only [Matrix.mulVec, dotProduct, Am, u] at hl
      rw [hl, add_neg_cancel]
    have hc : IsConstVec (![1] : Fin 1 → K) := by
      intro i
      rw [Subsingleton.elim i 0]
      exact Derivation.map_one_eq_zero _
    have hsound := ParamRdeAns.sound f ![g] ans hcheck ![1] d hc (fun j => hconst j) hA
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hsound
    exact hsound

/-- `rdeFromParamK` fails only when the driver does. -/
theorem rdeFromParamK_ne_err (rd : K → Option ℚ) {Q : Type}
    (P : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (f g : K)
    (h : P f 1 ![g] ≠ none) : rdeFromParamK rd P f g ≠ .err := by
  unfold rdeFromParamK
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs⟩
  · exact absurd hans h
  dsimp only
  split
  · exact fun h => by cases h
  · split_ifs <;> exact fun h => by cases h

/-- `rdeFromParamK` is not `undecided` on an answer that cites nothing. -/
theorem rdeFromParamK_ne_undecided (rd : K → Option ℚ) {Q : Type}
    (P : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (f g : K)
    (a : ParamRdeAns K 1) (h : P f 1 ![g] = some (a, [])) (qs : List Q) :
    rdeFromParamK rd P f g ≠ .undecided qs := by
  unfold rdeFromParamK
  rw [h]
  dsimp only
  split
  · exact fun h => by cases h
  · simp

end Sol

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

set_option maxHeartbeats 4000000 in
/-- **LimitedIntegrate's `sol` solves** on a regular tower (structural off log towers: the
parametric answers are checked), given that the log-tower LimitedIntegrate's does. -/
theorem drvsK_li_sol
    (hliB : ∀ f w b c, liLog (TowerK.base : TowerK K₀ 0) f w = .sol b c →
      (letI : Differential (LvlK K₀ 0) := ⟨(TowerK.base : TowerK K₀ 0).D⟩; c′ = 0 ∧ f = b′ + c * w))
    (hliL : ∀ {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0), isLog T' = true →
      IsRegularTowerK (T'.snoc (.log u hu)) → ∀ f w b c, liLog (T'.snoc (.log u hu)) f w = .sol b c →
      (letI : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.log u hu)).D⟩;
        c′ = 0 ∧ f = b′ + c * w)) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → ∀ f w b c qs,
      (drvsK ops0 ops isLog liLog orc T).li f w = some (.sol b c, qs) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; c′ = 0 ∧ f = b′ + c * w)
  | 0, .base, _, f, w, b, c, qs, h => by
    have h' : some (liLog TowerK.base f w, []) = some (LIAnswer.sol b c, qs) := h
    injection h' with h1
    injection h1 with h2 _
    exact hliB f w b c h2
  | _, .snoc T' (.log u hu), hreg, f, w, b, c, qs, h => by
    rename_i n
    by_cases hLg : isLog T' = true
    · have h' : (if isLog T' then some (liLog (T'.snoc (.log u hu)) f w, [])
          else liFromParamK ToRat.toRat?
            ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
            some (.sol b c, qs) := h
      simp only [hLg, ↓reduceIte] at h'
      injection h' with h1
      injection h1 with h2 _
      exact hliL T' u hu hLg hreg f w b c h2
    · have hLg' : isLog T' = false := Bool.eq_false_iff.mpr hLg
      have h' : liFromParamK ToRat.toRat?
          ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) =
            some (.sol b c, qs) := by
        have h'' : (if isLog T' then some (liLog (T'.snoc (.log u hu)) f w, [])
            else liFromParamK ToRat.toRat?
              ((drvsK ops0 ops isLog liLog orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
              some (.sol b c, qs) := h
        simpa only [hLg', Bool.false_eq_true, ↓reduceIte] using h''
      let _ : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.log u hu)).D⟩
      exact liFromParamK_sol _ _ f w (fun a qs ha =>
        drvsK_param_check ops0 ops isLog liLog orc (T'.snoc (.log u hu)) 0 2 ![f, -w] a qs ha)
        b c qs h'
  | _, .snoc T' (.exp b0), hreg, f, w, b, c, qs, h => by
    rename_i n
    let _ : Differential (LvlK K₀ n) := ⟨T'.D⟩
    have e : (drvsK ops0 ops isLog liLog orc (T'.snoc (.exp b0))).li f w =
        liFromParamK (K := LvlK K₀ (n + 1)) ToRat.toRat?
          ((paramExpLI (T'.D b0) (drvsK ops0 ops isLog liLog orc T').param (m := 2)
            ![ofLK f, -ofLK w]).map fun r => (r.1, r.2.map (PLDQ.liftK (.exp b0)))) := by
      simp only [drvsK]
    rw [e] at h
    let _ : Differential (LvlK K₀ (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩
    refine liFromParamK_sol _ _ f w (fun a qs ha => ?_) b c qs h
    obtain ⟨⟨a', qs'⟩, hx, he⟩ := Option.map_eq_some_iff.mp ha
    have ha' : a' = a := congrArg Prod.fst he
    subst ha'
    exact coreG_ansCheck Kind.exp (T'.D b0) _ _ 0 _ a' qs' hx

end Gen


end Risch.S2b.K1
