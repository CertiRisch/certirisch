import Risch.P11b.Spec.RdeFromParam
import Risch.P11b.Spec.RunWExp

/-!
# P11b: the run on every tower (`runUW_*`, statements v4)

Structural facts (no hypotheses): every parametric answer passes `ansCheckX` (each producer checks
its answer at run time), so `rdeFromParam`'s `sol` solves; `runUW` never answers
`undecided []`; every cited question was left undecided by the oracle; an `int` answer passes
S14′.
-/

universe u

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run Risch.Exp
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- `viaWeak`'s answers are checked when the inner driver's are. -/
theorem viaWeak_check {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hs : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      ∀ (f' : Frac K) (m : ℕ) (g' : Fin m → Frac K) a qs, solve f' g' = some (a, qs) →
        ansCheckX f' g' a = true)
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ansCheckX f g a = true := by
  obtain ⟨-, ⟨-, h1⟩ | ⟨-, a₀, -, -, hchk⟩⟩ := viaWeak_some tp q solve f g a qs h
  · exact hs _ _ _ _ _ h1
  · exact hchk

set_option maxHeartbeats 4000000 in
/-- **Every parametric answer is checked** (no hypotheses). -/
theorem drvs_param_check (orc : ElemOracleFam) :
    ∀ {n : ℕ} (T : Tower n) (f : Lvl n) (M : ℕ) (g : Fin M → Lvl n) a qs,
      (drvs orc T).param f M g = some (a, qs) →
      letI : Differential (Lvl n) := ⟨T.D⟩
      ansCheckX f g a = true
  | 0, .base, f, M, g, a, qs, h => by
    let _ : Differential ℚ := ⟨0⟩
    obtain ⟨a', ha', he⟩ := Option.map_eq_some_iff.mp h
    have hae : a' = a := congrArg Prod.fst he
    subst hae
    have hW : baseParamW f g = some a' := ha'
    unfold baseParamW at hW
    obtain ⟨⟨a'', qs''⟩, hv, he'⟩ := Option.map_eq_some_iff.mp hW
    have hae' : a'' = a' := he'
    subst hae'
    exact viaWeak_check (Q := Unit) _ _ _ (fun f' m g' a qs h => by
      obtain ⟨a₀, ha₀, he₀⟩ := Option.map_eq_some_iff.mp h
      have : a₀ = a := congrArg Prod.fst he₀
      subst this
      have hb := ha₀
      unfold baseParamX at hb
      dsimp only at hb
      split_ifs at hb with hh hE hchk
      cases hb
      exact hchk) f g a'' qs'' hv
  | _, .snoc T' (.log u hu), f, M, g, a, qs, h => by
    rename_i n
    let _ : Differential (Lvl n) := ⟨T'.D⟩
    have h' : ((paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
        (ofL f) (fun i => ofL (g i))).map (fun r => (r.1, r.2.map (PLDQ.lift (.log u hu))))) =
          some (a, qs) := h
    obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
    have hra : ra = a := congrArg Prod.fst hfr
    subst hra
    have e : paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
        (ofL f) (fun i => ofL (g i)) = viaWeak (CPolynomial.C (T'.D u / u))
          (weakNormWitG (CPolynomial.C (T'.D u / u)) (splitWit (CPolynomial.C (T'.D u / u)))
            (ofL f)).1
          (fun f' _ g' => paramPrimX0 (T'.D u / u) (drvs orc T').li (logDeriv3 orc T')
            (drvs orc T').param f' g') (ofL f) (fun i => ofL (g i)) := rfl
    rw [e] at hr
    exact viaWeak_check _ _ _ (fun f' m g' a' qs' h'' =>
      paramPrimX0_ansCheckG _ _ _ _ f' g' a' qs' h'') _ _ _ _ hr
  | _, .snoc T' (.exp b0), f, M, g, a, qs, h => by
    rename_i n
    let _ : Differential (Lvl n) := ⟨T'.D⟩
    have h' : paramExpX orc T' b0 (drvs orc T').param f g = some (a, qs) := h
    rw [paramExpX_eq] at h'
    exact viaWeak_check _ _ _ (fun f' m g' a' qs' h'' =>
      paramExpX0_ansCheck T' b0 orc _ _ _ a' qs' h'') _ _ _ _ h'

/-- **`rdeFromParam`'s `sol` solves**, for any driver whose answers are checked (no hypotheses on
the tower). -/
theorem rdeFromParam_sol {n : ℕ} {T : Tower n} (P : BelowP T)
    (hck : letI : Differential (Lvl n) := ⟨T.D⟩
      ∀ f M g a qs, P f M g = some (a, qs) → ansCheckX f g a = true)
    (f g y : Lvl n) (h : rdeFromParam P f g = .sol y) : T.D y + f * y = g := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  unfold rdeFromParam rdeFromParamK at h
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs⟩
  · rw [hans] at h; cases h
  rw [hans] at h
  dsimp only at h
  have hcheck : ans.Check f ![g] := (ansCheckX_iff _ _ _).mp (hck f 1 ![g] ans qs hans)
  set Am : Matrix (Fin ans.s) (Fin ans.r) (Lvl n) := fun l j => ans.A l (Fin.natAdd 1 j)
  set u : Fin ans.s → Lvl n := fun l => -ans.A l 0
  have hsol := (Risch.Linear.solveSel_eq (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r
    (Risch.Linear.Arr.ofMatrix Am) (Array.ofFn u)).trans
      (Risch.Linear.solveArr_eq ans.s ans.r (Risch.Linear.Arr.ofMatrix Am) (Array.ofFn u))
  rw [Risch.Linear.Arr.toMatrix_ofMatrix, Risch.Linear.Arr.toVec_ofFn] at hsol
  have hspec := Risch.Linear.solve_spec ans.s ans.r Am u
  cases hs : Risch.Linear.solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r
      (Risch.Linear.Arr.ofMatrix Am) (Array.ofFn u) with
  | inr y' => rw [hs] at h; dsimp only at h; split_ifs at h
  | inl x =>
    rw [hs] at h
    dsimp only at h
    cases h
    have hconst : ∀ j, (Risch.Linear.Arr.toVec ans.r x j)′ = 0 :=
      solveSel_const_vec (Rat.castHom (Lvl n)) ToRat.toRat? ans.s ans.r _ _
        (fun i j => by rw [Risch.Linear.Arr.toMatrix_ofMatrix]; exact hcheck.1 _ _)
        (fun i => by
          rw [Risch.Linear.Arr.toVec_ofFn]
          show (-ans.A i 0)′ = 0
          rw [Derivation.map_neg, hcheck.1 i 0, neg_zero])
        x hs
    rw [hs] at hsol
    rw [← hsol] at hspec
    try simp only [Sum.map_inl] at hspec
    set d := Risch.Linear.Arr.toVec ans.r x with hd
    have hA : ∀ l, ∑ j, ans.A l j * Fin.append ![1] d j = 0 := by
      intro l
      rw [rde_row_expand]
      have hl := congrFun hspec l
      simp only [Matrix.mulVec, dotProduct, Am, u] at hl
      rw [hl, add_neg_cancel]
    have hc : IsConstVec (![1] : Fin 1 → Lvl n) := by
      intro i
      rw [Subsingleton.elim i 0]
      exact Derivation.map_one_eq_zero _
    have hsound := ParamRdeAns.sound f ![g] ans hcheck ![1] d hc (fun j => hconst j) hA
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hsound
    exact hsound

/-- `rdeFromParam`'s questions are the driver's. -/
theorem rdeFromParam_qs {n : ℕ} {T : Tower n} (P : BelowP T) (f g : Lvl n) (qs : List (PLDQ T))
    (h : rdeFromParam P f g = .undecided qs) : qs ≠ [] ∧ ∃ a, P f 1 ![g] = some (a, qs) := by
  unfold rdeFromParam rdeFromParamK at h
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs'⟩
  · rw [hans] at h; cases h
  rw [hans] at h
  dsimp only at h
  split at h
  · cases h
  · split_ifs at h with hq
    cases h
    exact ⟨hq, ans, rfl⟩

/-- `rdeFromParam` fails only when the driver does. -/
theorem rdeFromParam_ne_err {n : ℕ} {T : Tower n} (P : BelowP T) (f g : Lvl n)
    (h : P f 1 ![g] ≠ none) : rdeFromParam P f g ≠ .err := by
  unfold rdeFromParam rdeFromParamK
  rcases hans : P f 1 ![g] with _ | ⟨ans, qs⟩
  · exact absurd hans h
  dsimp only
  split
  · exact fun h => by cases h
  · split_ifs <;> exact fun h => by cases h

/-- The 3-valued IPP's questions are LimitedIntegrate's. -/
theorem ippLoop3_qs {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] {Q : Type}
    (η₀ : K) (LI : K → Option (LIAnswer K × List Q)) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (qs : List Q),
      ippLoop3 η₀ LI fuel p acc = .undecided qs → ∃ lc, LI lc = some (.no, qs)
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, acc, qs, h => by
    unfold ippLoop3 at h
    split_ifs at h
    split at h
    · split_ifs at h
      exact ippLoop3_qs η₀ LI fuel _ _ qs h
    · cases h
    · rename_i qs' hli
      cases h
      exact ⟨_, hli⟩
    · cases h
    · cases h

set_option maxHeartbeats 4000000 in
/-- **Every question `runUW` cites was left undecided by the oracle** (statements v4
`runUW_cited`). -/
theorem runUW_cited (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)), runUW orc T f = .undecided qs → ∀ q ∈ qs, CitedBy orc q
  | 0, .base, f, qs, h => absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.log u hu), f, qs, h => by
    have h' : (if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
        else stepLogW T' u hu (drvs orc T').li (runUW orc T') f) = .undecided qs := h
    split_ifs at h' with hL
    · exact absurd h' (ofRunResG_NU _ _)
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    obtain ⟨v₀, logs, roots, p, -, qs₀, rfl, hip⟩ :=
      stepLogW_undec_cases T' u hu (drvs orc T').li (runUW orc T') f qs h'
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [citedBy_lift]
    rcases hip with hip | ⟨a₀, acc, -, hd⟩
    · obtain ⟨lc, hlc⟩ := ippLoop3_qs _ _ _ _ _ qs₀ hip
      exact (drvs_allCited orc T').2.1 _ _ _ _ hlc q₀ hq₀
    · exact runUW_cited orc T' a₀ qs₀ hd q₀ hq₀
  | _, .snoc T' (.exp b0), f, qs, h => by
    have h' : (if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
        else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f) =
          .undecided qs := h
    split_ifs at h' with hL
    · exact runUcoreWith_cited orc _ f qs h'
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    have hrc : ∀ (g g' : Lvl _), RdeCited orc (rdeFromParam (drvs orc T').param g g') := by
      intro g g' qsi hqsi
      obtain ⟨-, a, ha⟩ := rdeFromParam_qs _ g g' qsi hqsi
      exact (drvs_allCited orc T').1 _ _ _ _ _ ha
    unfold stepExpR at h'
    simp only at h'
    split at h'
    · cases h'
    · cases h'
    rename_i v₀ logs roots s a _
    have hrs : ∀ r ∈ (s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeFromParam (drvs orc T').param (((i : ℤ) : Lvl _) * T'.D b0) (a i))),
        RdeCited orc r.2 := by
      intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      exact hrc _ _
    split at h'
    · cases h'
    cases hd : runUW orc T' (a 0) with
    | internalError => rw [hd] at h'; cases h'
    | notYetImplemented => rw [hd] at h'; cases h'
    | no => rw [hd] at h'; cases h'
    | undecided qd =>
      rw [hd] at h'
      simp only at h'
      split_ifs at h'
      cases h'
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact mem_flat_cited orc b0 _ hrs q hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact (citedBy_lift orc _ q₀).mpr (runUW_cited orc T' (a 0) qd hd q₀ hq₀)
    | int v' logs' roots' =>
      rw [hd] at h'
      simp only at h'
      split_ifs at h'
      cases h'
      exact mem_flat_cited orc b0 _ hrs

section Sound

variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

set_option maxHeartbeats 4000000 in
/-- **The run's `no` and `undecided` are sound**, by induction on the tower. -/
theorem runUW_sound (orc : ElemOracleFam) (hc : OracleCorrectAll orc) :
    ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ f : Lvl n,
      (runUW orc T f = .no → letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) ∧
      (∀ qs, runUW orc T f = .undecided qs → qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        letI : Differential (MO C n) := ⟨MD C T⟩
        ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)))
  | 0, .base, hreg, f => by
    refine ⟨fun h => ?_, fun qs h => absurd h (ofRunResG_NU _ _)⟩
    change ofRunResG (runX .base f) = _ at h
    cases hr : runX .base f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;> try cases h
    exact runX_no .base trivial hreg f hr C
  | _, .snoc T' (.log u hu), hreg, f => by
    rename_i n
    have hreg' := IsRegularTower.of_snoc hreg
    by_cases hL : T'.isLogB = true
    · have hT : (T'.snoc (.log u hu)).IsLogTower := (Tower.isLogB_iff T').mp hL
      have e : runUW orc (T'.snoc (.log u hu)) f = ofRunResG (runX (T'.snoc (.log u hu)) f) := by
        show (if T'.isLogB then _ else _) = _
        rw [if_pos hL]
      rw [e]
      refine ⟨fun h => ?_, fun qs h => absurd h (ofRunResG_NU _ _)⟩
      cases hr : runX (T'.snoc (.log u hu)) f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;>
        try cases h
      exact runX_no _ hT hreg f hr C
    · have e : runUW orc (T'.snoc (.log u hu)) f =
          stepLogW T' u hu (drvs orc T').li (runUW orc T') f := by
        show (if T'.isLogB then _ else _) = _
        rw [if_neg hL]
      rw [e]
      have hLI : ∀ α qs, (drvs orc T').li α (T'.D u / u) = some (.no, qs) →
          (∀ q ∈ qs, ¬ q.Holds) →
          letI : Differential (MO C n) := ⟨MD C T'⟩
          ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n (T'.D u / u) := by
        intro α qs h
        have := drvs_li_spec C orc hc T' hreg' α (T'.D u / u)
        rw [h] at this
        exact this
      exact stepLogW_sound T' u hu C hreg (drvs orc T').li hLI (runUW orc T')
        (fun a h => (runUW_sound orc hc T' hreg' a).1 h)
        (fun a qs h => (runUW_sound orc hc T' hreg' a).2 qs h) f
  | _, .snoc T' (.exp b0), hreg, f => by
    rename_i n
    have hreg' := IsRegularTower.of_snoc hreg
    by_cases hL : (T'.snoc (.exp b0)).isLogBelowExpB = true
    · have hT := (isLogBelowExpB_iff _).mp hL
      have e : runUW orc (T'.snoc (.exp b0)) f = runUcoreWith orc (T'.snoc (.exp b0)) f := by
        show (if (T'.snoc (.exp b0)).isLogBelowExpB then _ else _) = _
        rw [if_pos hL]
      rw [e]
      refine ⟨fun h => runUcoreWith_no orc hc.toOracleCorrect C _ hT hreg f h, fun qs h => ?_⟩
      obtain ⟨hne, hcond⟩ := runUcoreWith_undecided orc hc.toOracleCorrect C _ hT hreg f qs h
      exact ⟨hne, fun hq => hcond fun q hq' hg => hq q hq' (PLDQ.holds_of_good hg)⟩
    · have e : runUW orc (T'.snoc (.exp b0)) f =
          stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f := by
        show (if (T'.snoc (.exp b0)).isLogBelowExpB then _ else _) = _
        rw [if_neg hL]
      rw [e]
      have hP := (drvs_spec C orc hc T' hreg').1
      have hrno : ∀ g g', rdeFromParam (drvs orc T').param g g' = .no →
          letI : Differential (MO C n) := ⟨MD C T'⟩
          ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g' := by
        intro g g' h
        have := rdeFromParam_spec T' hreg' C _ hP g g'
        rw [h] at this
        exact this
      have hrund : ∀ g g' qs, rdeFromParam (drvs orc T').param g g' = .undecided qs →
          qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → letI : Differential (MO C n) := ⟨MD C T'⟩
            ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g') := by
        intro g g' qs h
        have := rdeFromParam_spec T' hreg' C _ hP g g'
        rw [h] at this
        exact this
      exact stepExpR_sound T' b0 C hreg _ hrno hrund (runUW orc T')
        (fun a h => (runUW_sound orc hc T' hreg' a).1 h)
        (fun a qs h => (runUW_sound orc hc T' hreg' a).2 qs h) f

/-- **The run's `no` is sound** (statements v4 `runUW_no`). -/
theorem runUW_no (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (h : runUW orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) :=
  (runUW_sound C orc hc T hreg f).1 h

/-- **The run's `undecided` is sound** (statements v4 `runUW_undecided`). -/
theorem runUW_undecided (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T))
    (h : runUW orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) :=
  (runUW_sound C orc hc T hreg f).2 qs h

end Sound

section Total

/-- **The 3-valued IPP never fails** when LimitedIntegrate answers (never `.fail`) and its `sol`
is a solution. -/
theorem ippLoop3_ne_err {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    {Q : Type} (η₀ : K) (LI : K → Option (LIAnswer K × List Q))
    (hLI : ∀ a, ∃ r qs, LI a = some (r, qs) ∧ r ≠ .fail)
    (hsol : ∀ a b c qs, LI a = some (.sol b c, qs) → c′ = 0 ∧ a = b′ + c * η₀) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K), p.natDegree < fuel → ippLoop3 η₀ LI fuel p acc ≠ .err
  | 0, p, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, p, acc, h => by
    unfold ippLoop3
    split_ifs with h0
    · exact fun e => by cases e
    · obtain ⟨r, qs, hl, hf⟩ := hLI p.leadingCoeff
      rw [hl]
      rcases r with ⟨b, c⟩ | _ | _
      · obtain ⟨hc, hb⟩ := hsol _ _ _ _ hl
        have hchk : ippCheckX η₀ p b c = true := by
          simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb, hc⟩
        dsimp only
        simp only [hchk, ite_true]
        refine ippLoop3_ne_err η₀ LI hLI hsol fuel _ _ ?_
        have := ippNextX_natDegree_lt η₀ p b c (Nat.pos_of_ne_zero h0) hc hb
        omega
      · rcases qs with _ | ⟨q, qs⟩ <;> exact fun e => by cases e
      · exact absurd rfl hf

set_option maxHeartbeats 4000000 in
/-- `stepLogW` never fails when its stages, its IPP and `down` do not. -/
theorem stepLogW_total {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (down : Lvl n → RunResU T') (f : Lvl (n + 1))
    (hs : letI : Differential (Lvl n) := ⟨T'.D⟩; logStage (T'.D u / u) (ofL f) ≠ .err)
    (hip : letI : Differential (Lvl n) := ⟨T'.D⟩
      ∀ p : Poly (Lvl n), ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 ≠ .err)
    (ih : ∀ g, down g ≠ .internalError ∧ down g ≠ .notYetImplemented) :
    stepLogW T' u hu LI down f ≠ .internalError ∧ stepLogW T' u hu LI down f ≠ .notYetImplemented := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  cases hls : logStage (T'.D u / u) (ofL f) with
  | no => unfold stepLogW; simp only [hls]; exact ⟨nofun, nofun⟩
  | err => exact absurd hls hs
  | ok v₀ logs roots p =>
    unfold stepLogW
    simp only [hls]
    have hi := hip p
    cases hl : ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 with
    | err => exact absurd hl hi
    | no => simp only [hl]; exact ⟨nofun, nofun⟩
    | undecided qs => simp only [hl]; exact ⟨nofun, nofun⟩
    | done a₀ acc =>
      simp only [hl]
      have hd := ih a₀
      cases hd' : down a₀ with
      | internalError => exact absurd hd' hd.1
      | notYetImplemented => exact absurd hd' hd.2
      | _ => simp only [hd']; exact ⟨nofun, nofun⟩

set_option maxHeartbeats 4000000 in
/-- `stepExpR` never fails when its stages, its RDE and `down` do not. -/
theorem stepExpR_total {n : ℕ} (T' : Tower n) (b0 : Lvl n) (rde : Lvl n → Lvl n → RdeOutX T')
    (hrde : ∀ g g', rde g g' ≠ .err) (down : Lvl n → RunResU T') (f : Lvl (n + 1))
    (he : letI : Differential (Lvl n) := ⟨T'.D⟩
      expLogStage (T'.D b0) (fun R => [R]) (ofL f) ≠ .err)
    (ih : ∀ g, down g ≠ .internalError ∧ down g ≠ .notYetImplemented) :
    stepExpR T' b0 rde down f ≠ .internalError ∧ stepExpR T' b0 rde down f ≠ .notYetImplemented := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  cases hs : expLogStage (T'.D b0) (fun R => [R]) (ofL f) with
  | no => unfold stepExpR; simp only [hs]; exact ⟨nofun, nofun⟩
  | err => exact absurd hs he
  | ok v₀ logs roots s a =>
    unfold stepExpR
    simp only [hs]
    have hd := ih (a 0)
    split_ifs with h1
    all_goals first
      | exact absurd h1 (any_err_false _ (fun (i : ℤ) => rde ((i : Lvl n) * T'.D b0) (a i))
          (fun i _ => hrde _ _))
      | (split <;> first | exact absurd ‹_› hd.1 | exact absurd ‹_› hd.2 | exact ⟨nofun, nofun⟩)

set_option maxHeartbeats 4000000 in
/-- **S9: the run never fails on a regular tower** (statements v4 `runUW_total`). -/
theorem runUW_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) :
    ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ f : Lvl n,
      runUW orc T f ≠ .internalError ∧ runUW orc T f ≠ .notYetImplemented
  | 0, .base, hreg, f => ofRunResG_total _ (runX_total .base trivial hreg f)
  | _, .snoc T' (.log u hu), hreg, f => by
    rename_i n
    have hreg' := IsRegularTower.of_snoc hreg
    by_cases hL : T'.isLogB = true
    · have hT : (T'.snoc (.log u hu)).IsLogTower := (Tower.isLogB_iff T').mp hL
      have e : runUW orc (T'.snoc (.log u hu)) f = ofRunResG (runX (T'.snoc (.log u hu)) f) := by
        show (if T'.isLogB then _ else _) = _
        rw [if_pos hL]
      rw [e]
      exact ofRunResG_total _ (runX_total _ hT hreg f)
    · have e : runUW orc (T'.snoc (.log u hu)) f =
          stepLogW T' u hu (drvs orc T').li (runUW orc T') f := by
        show (if T'.isLogB then _ else _) = _
        rw [if_neg hL]
      rw [e]
      let _ : Differential (Lvl n) := ⟨T'.D⟩
      refine stepLogW_total T' u hu _ _ f
        (logStage_ne_err_any T' hreg' u hu hreg f (fun R => [R])) (fun p => ?_)
        (runUW_total orc hc T' hreg')
      refine ippLoop3_ne_err _ _ (fun a => drvs_li_total orc hc T' hreg' a _) (fun a b c qs h => ?_)
        _ p 0 (Nat.lt_succ_self _)
      have := drvs_li_spec (AlgebraicClosure ℚ) orc hc T' hreg' a (T'.D u / u)
      rw [h] at this
      exact this
  | _, .snoc T' (.exp b0), hreg, f => by
    rename_i n
    have hreg' := IsRegularTower.of_snoc hreg
    by_cases hL : (T'.snoc (.exp b0)).isLogBelowExpB = true
    · have hT := (isLogBelowExpB_iff _).mp hL
      have e : runUW orc (T'.snoc (.exp b0)) f = runUcoreWith orc (T'.snoc (.exp b0)) f := by
        show (if (T'.snoc (.exp b0)).isLogBelowExpB then _ else _) = _
        rw [if_pos hL]
      rw [e]
      exact runUcoreWith_total orc hc.toOracleCorrect _ hT hreg f
    · have e : runUW orc (T'.snoc (.exp b0)) f =
          stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f := by
        show (if (T'.snoc (.exp b0)).isLogBelowExpB then _ else _) = _
        rw [if_neg hL]
      rw [e]
      exact stepExpR_total T' b0 _
        (fun g g' => rdeFromParam_ne_err _ g g' (drvs_param_ne_none orc hc T' hreg' g ![g']))
        (runUW orc T') f (expLogStage_ne_err_any T' hreg' b0 hreg f) (runUW_total orc hc T' hreg')

end Total

section IntCheck

/-- The 3-valued IPP's `done` identity: `p + D acc = D acc' + a₀`. -/
theorem ippLoop3_done_eq {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    {Q : Type} (η₀ : K) (LI : K → Option (LIAnswer K × List Q)) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (a₀ : K) (acc' : Frac K),
      ippLoop3 η₀ LI fuel p acc = .done a₀ acc' →
      Frac.mk (RatFn.ofPoly p) + Frac.derivation (CompPoly.CPolynomial.C η₀) acc =
        Frac.derivation (CompPoly.CPolynomial.C η₀) acc' + Frac.C a₀
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, acc, a₀, acc', h => by
    unfold ippLoop3 at h
    split_ifs at h with h0
    · cases h
      rw [mk_ofPoly_of_natDegree_zero p h0, add_comm]
    · split at h
      · split_ifs at h
        have ih := ippLoop3_done_eq η₀ LI fuel _ _ a₀ acc' h
        rw [← ih, mk_ofPoly_ippNextX, map_add]
        ring
      all_goals cases h

set_option maxHeartbeats 4000000 in
/-- The decomposition of `stepLogW`'s `int` answer. -/
theorem stepLogW_int_cases {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (down : Lvl n → RunResU T') (f : Lvl (n + 1)) {V : Lvl (n + 1)}
    {L : List (ℚ × Lvl (n + 1))} {R : List (RootSumX (n + 1))}
    (h : stepLogW T' u hu LI down f = .int V L R) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∃ v₀ logs₀ roots₀ p a₀ acc v' logs' roots',
      logStage (T'.D u / u) (ofL f) = .ok v₀ logs₀ roots₀ p ∧
      ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 =
        .done a₀ acc ∧
      down a₀ = .int v' logs' roots' ∧ V = toL (v₀ + acc + Frac.C v') ∧
      L = logs₀ ++ logs'.map (fun cu => (cu.1, Frac.C cu.2)) ∧
      R = roots₀ ++ roots'.map (RootSumG.map Frac.C) := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  cases hs : logStage (T'.D u / u) (ofL f) with
  | no => unfold stepLogW at h; simp only [hs] at h; cases h
  | err => unfold stepLogW at h; simp only [hs] at h; cases h
  | ok v₀ logs₀ roots₀ p =>
    unfold stepLogW at h
    simp only [hs] at h
    cases hl : ippLoop3 (T'.D u / u) (fun lc => LI lc (T'.D u / u)) (p.natDegree + 1) p 0 with
    | no => simp only [hl] at h; cases h
    | err => simp only [hl] at h; cases h
    | undecided qs => simp only [hl] at h; cases h
    | done a₀ acc =>
      simp only [hl] at h
      cases hd : down a₀ with
      | int v' logs' roots' =>
        simp only [hd] at h
        injection h with hV hL hR
        exact ⟨_, _, _, _, _, _, _, _, _, rfl, hl, hd, hV.symm, hL.symm, hR.symm⟩
      | _ => simp only [hd] at h; cases h

set_option maxHeartbeats 4000000 in
/-- **`stepLogW`'s `int` passes S14′**, given that `down`'s do. -/
theorem stepLogW_int_check {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (LI : Lvl n → Lvl n → Option (LIAnswer (Lvl n) × List (PLDQ T')))
    (down : Lvl n → RunResU T')
    (hdown : ∀ g v' l' r', down g = .int v' l' r' → checkTowerIntegral T' g (certOf v' l' r') = true)
    (f : Lvl (n + 1)) (V : Lvl (n + 1)) (L : List (ℚ × Lvl (n + 1))) (R : List (RootSumX (n + 1)))
    (h : stepLogW T' u hu LI down f = .int V L R) :
    checkTowerIntegral (T'.snoc (.log u hu)) f (certOf V L R) = true := by
  let _ : Differential (Lvl n) := ⟨T'.D⟩
  let _ : Differential (Frac (Lvl n)) := ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩
  obtain ⟨v₀, logs₀, roots₀, p, a₀, acc, v', logs', roots', hs, hl, hd, rfl, rfl, rfl⟩ :=
    stepLogW_int_cases T' u hu LI down f h
  have hc := checkTowerIntegral_up (.log u hu) _ (hdown _ _ _ _ hd)
  have hc' := hc
  unfold checkTowerIntegral TowerIntegralCert.up certOf at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hl', hr'⟩, e3⟩ := hc
  have hlogs := logStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ (ofL f) hs
  have hroots := (logStage_ok_cond _ (ofL f) hs).1
  have e1 := logStage_ok_eq _ (ofL f) hs
  have e2 := ippLoop3_done_eq _ _ _ p 0 a₀ acc hl
  rw [map_zero, add_zero] at e2
  have e2' : Frac.mk (RatFn.ofPoly p) = acc′ + Frac.C a₀ := e2
  unfold checkTowerIntegral certOf
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨List.all_eq_true.mpr fun cu hcu => ?_, List.all_eq_true.mpr fun rs hrs => ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases List.mem_append.mp hcu with hcu | hcu
    · exact hlogs cu hcu
    · exact hl' cu hcu
  · rcases List.mem_append.mp hrs with hrs | hrs
    · exact hroots rs hrs
    · exact hr' rs hrs
  · have e3' : (Frac.C a₀ : Frac (Lvl n)) = (Frac.C v')′ +
        ((logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (Lvl n)))).map
          fun cu => (cu.1 : Frac (Lvl n)) * (cu.2′ / cu.2)).sum +
        ((roots'.map (RootSumG.map Frac.C)).map contribG).sum := e3
    show (ofL f : Frac (Lvl n)) = (v₀ + acc + Frac.C v')′ +
        ((logs₀ ++ logs'.map fun cu => (cu.1, (Frac.C cu.2 : Frac (Lvl n)))).map
          fun cu => (cu.1 : Frac (Lvl n)) * (cu.2′ / cu.2)).sum +
        ((roots₀ ++ roots'.map (RootSumG.map Frac.C)).map contribG).sum
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_add, map_add]
    conv_lhs => rw [e1, e2', e3']
    ring

set_option maxHeartbeats 4000000 in
/-- **The run's own `int` answer passes S14′** (statements v4 `runUW_int_check`; no
hypotheses). -/
theorem runUW_int_check (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n)),
    runUW orc T f = .int v logs roots → checkTowerIntegral T f (certOf v logs roots) = true
  | 0, .base, f, v, logs, roots, h => by
    change ofRunResG (runX .base f) = _ at h
    cases hr : runX .base f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;> try cases h
    exact runX_int_check _ _ _ _ _ hr
  | _, .snoc T' (.log u hu), f, v, logs, roots, h => by
    have h' : (if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
        else stepLogW T' u hu (drvs orc T').li (runUW orc T') f) = .int v logs roots := h
    split_ifs at h' with hL
    · cases hr : runX (T'.snoc (.log u hu)) f <;> rw [hr] at h' <;> simp only [ofRunResG] at h' <;>
        try cases h'
      exact runX_int_check _ _ _ _ _ hr
    · exact stepLogW_int_check T' u hu _ _ (runUW_int_check orc T') f v logs roots h'
  | _, .snoc T' (.exp b0), f, v, logs, roots, h => by
    have h' : (if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
        else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f) =
          .int v logs roots := h
    split_ifs at h' with hL
    · exact runUcoreWith_int_check orc _ f v logs roots h'
    · exact stepExpR_int_check T' b0 _ (fun g g' qs hq => (rdeFromParam_qs _ g g' qs hq).1)
        (fun g g' y hy => rdeFromParam_sol _ (drvs_param_check orc T') g g' y hy)
        (runUW orc T') (runUW_int_check orc T') f v logs roots h'

end IntCheck

section Decided

/-- The 3-valued IPP never answers `undecided []`. -/
theorem ippLoop3_NE {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] {Q : Type}
    (η₀ : K) (LI : K → Option (LIAnswer K × List Q)) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (qs : List Q),
      ippLoop3 η₀ LI fuel p acc = .undecided qs → qs ≠ []
  | 0, _, _, _, h => by cases h
  | fuel + 1, p, acc, qs, h => by
    unfold ippLoop3 at h
    split_ifs at h
    rcases hli : LI p.leadingCoeff with _ | ⟨⟨b, c⟩ | _ | _, qs'⟩
    · rw [hli] at h; cases h
    · rw [hli] at h
      dsimp only at h
      split_ifs at h
      exact ippLoop3_NE η₀ LI fuel _ _ qs h
    · rw [hli] at h
      rcases qs' with _ | ⟨q, qs'⟩
      · cases h
      · cases h; exact List.cons_ne_nil _ _
    · rw [hli] at h; cases h

/-- Under a decisive oracle nothing is cited. -/
theorem not_citedBy_of_decisive (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ}
    {T : Tower n} (q : PLDQ T) : ¬ CitedBy orc q := hd _ _ _

set_option maxHeartbeats 4000000 in
/-- **A decisive oracle's run never answers `undecided`** (statements v4 `runUW_decided`). -/
theorem runUW_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) :
    ∀ {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T)), runUW orc T f ≠ .undecided qs
  | 0, .base, f, qs => ofRunResG_NU _ _
  | _, .snoc T' (.log u hu), f, qs => by
    intro h
    have h' : (if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
        else stepLogW T' u hu (drvs orc T').li (runUW orc T') f) = .undecided qs := h
    split_ifs at h' with hL
    · exact ofRunResG_NU _ _ h'
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    obtain ⟨v₀, logs, roots, p, -, qs₀, rfl, hip⟩ :=
      stepLogW_undec_cases T' u hu (drvs orc T').li (runUW orc T') f qs h'
    rcases hip with hip | ⟨a₀, acc, -, hdn⟩
    · obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ (ippLoop3_NE _ _ _ _ _ qs₀ hip)
      obtain ⟨lc, hlc⟩ := ippLoop3_qs _ _ _ _ _ qs₀ hip
      exact not_citedBy_of_decisive orc hd q₀ ((drvs_allCited orc T').2.1 _ _ _ _ hlc q₀ hq₀)
    · exact runUW_decided orc hd T' a₀ qs₀ hdn
  | _, .snoc T' (.exp b0), f, qs => by
    intro h
    have h' : (if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
        else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f) =
          .undecided qs := h
    split_ifs at h' with hL
    · exact runUcoreWith_NU orc hd _ f qs h'
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    obtain ⟨v₀, logs, roots, s, a, -, hcase⟩ :=
      stepExpR_undec_cases T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f qs h'
    rcases hcase with ⟨qd, hdn, -, -⟩ | ⟨i, -, qsi, hF, hqsi, -⟩
    · exact runUW_decided orc hd T' (a 0) qd hdn
    · obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ hqsi
      obtain ⟨-, a', ha'⟩ := rdeFromParam_qs _ _ _ qsi hF
      exact not_citedBy_of_decisive orc hd q₀ ((drvs_allCited orc T').1 _ _ _ _ _ ha' q₀ hq₀)

/-- **The run on P11a towers is P11a's** (statements v4 `runUW_of_logBelowExp`). -/
theorem runUW_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (f : Lvl n) : runUW orc T f = runUWith orc T f := by
  have hb : T.isLogBelowExpB = true := (isLogBelowExpB_iff T).mpr hT
  unfold runUWith
  rw [if_pos hb]
  match n, T, hT with
  | 0, .base, _ => rfl
  | _, .snoc T' (.log u hu), hT =>
    have hT' : T'.IsLogTower := hT
    have hL : T'.isLogB = true := (Tower.isLogB_iff T').mpr hT'
    show (if T'.isLogB then _ else _) = (if T'.isLogB then _ else _)
    rw [if_pos hL, if_pos hL]
  | _, .snoc T' (.exp b0), hT =>
    show (if (T'.snoc (.exp b0)).isLogBelowExpB then _ else _) = _
    rw [if_pos hb]

end Decided

section Steps

variable (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]

/-- **A log step over a non-log level** (statements v4 `stepLogW_spec`; Thm 5.8.1 with the
3-valued IPP). -/
theorem stepLogW_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.log u hu))⟩
    match stepLogW T' u hu (drvs orc T').li (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := by
  have hreg' := IsRegularTower.of_snoc hreg
  have hLI : ∀ α qs, (drvs orc T').li α (T'.D u / u) = some (.no, qs) →
      (∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n α = b′ + c * emb C n (T'.D u / u) := by
    intro α qs h
    have := drvs_li_spec C orc hc T' hreg' α (T'.D u / u)
    rw [h] at this
    exact this
  obtain ⟨h1, h2⟩ := stepLogW_sound T' u hu C hreg (drvs orc T').li hLI (runUW orc T')
    (fun a h => runUW_no C orc hc T' hreg' a h)
    (fun a qs h => runUW_undecided C orc hc T' hreg' a qs h) f
  cases hs : stepLogW T' u hu (drvs orc T').li (runUW orc T') f with
  | no => exact h1 hs
  | undecided qs => exact h2 qs hs
  | _ => trivial

/-- **An exp step over a non-P11a level** (statements v4 `stepExpR_spec`; Thm 5.9.1). -/
theorem stepExpR_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    match stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := by
  have hreg' := IsRegularTower.of_snoc hreg
  have hP := (drvs_spec C orc hc T' hreg').1
  have hrno : ∀ g g', rdeFromParam (drvs orc T').param g g' = .no →
      letI : Differential (MO C n) := ⟨MD C T'⟩
      ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g' := by
    intro g g' h
    have := rdeFromParam_spec T' hreg' C _ hP g g'
    rw [h] at this
    exact this
  have hrund : ∀ g g' qs, rdeFromParam (drvs orc T').param g g' = .undecided qs →
      qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → letI : Differential (MO C n) := ⟨MD C T'⟩
        ¬ ∃ y : MO C n, y′ + emb C n g * y = emb C n g') := by
    intro g g' qs h
    have := rdeFromParam_spec T' hreg' C _ hP g g'
    rw [h] at this
    exact this
  obtain ⟨h1, h2⟩ := stepExpR_sound T' b0 C hreg _ hrno hrund (runUW orc T')
    (fun a h => runUW_no C orc hc T' hreg' a h)
    (fun a qs h => runUW_undecided C orc hc T' hreg' a qs h) f
  cases hs : stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f with
  | no => exact h1 hs
  | undecided qs => exact h2 qs hs
  | _ => trivial

end Steps

end Risch.P11b
