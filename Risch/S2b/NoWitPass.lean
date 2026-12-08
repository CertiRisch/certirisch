import Risch.S2b.NoWitStep
import Risch.TB.S6Root

/-!
# ADR 0051 S2b-P2: a pass on the headline's scope never asks for a split

Along a pass in class (TB-S8's `walk_all`, invariant `PInv`) the level-`0` invariant holds too
(`walk_L0`). At the exp node where the pass stops, a split request (`rescaleS`) needs a
fractional coefficient on a generator not marked exp, that is (`SIc`) on a log step; the span
relation's log coefficients are `0` there (`log_coeffs_zero_of_span`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.R3
  Risch.TB.L5 Risch.TB.Sat Risch.TB.AI Risch.Analytic CompPoly
open scoped Differential

/-- A step not at an exp level is a log step. -/
theorem isLogStep_of_not_isExpAt {F : Type} [Field F] [DecidableEq F] [CharZero F] :
    ∀ {n : ℕ} (T : TowerK F n) (j : Fin n), ¬ IsExpAt T j → isLogStep T j = true
  | 0, .base, j, _ => j.elim0
  | n + 1, .snoc T (.log u hu), j, h => by
    refine Fin.lastCases (by simp [isLogStep]) (fun i hi => ?_) j h
    simp only [isLogStep, Fin.lastCases_castSucc]
    exact isLogStep_of_not_isExpAt T i fun h' => hi (by simpa using isExpAt_snoc _ h')
  | n + 1, .snoc T (.exp b), j, h => by
    refine Fin.lastCases (fun h' => (h' (by simp [IsExpAt])).elim) (fun i hi => ?_) j h
    simp only [isLogStep, Fin.lastCases_castSucc]
    exact isLogStep_of_not_isExpAt T i fun h' => hi (by simpa using isExpAt_snoc _ h')


section Walk

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- **The level-`0` invariant along a pass in class** (beside TB-S8's `walk_all`). -/
theorem walk_L0 (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) :
    ∀ (k a : ℕ) (b : BSt K₀ K), PInv φ κ'' S e₀ κ rn a b → L0Inv (e₀.mapC φ).subterms b.s →
      L0Inv (e₀.mapC φ).subterms
        (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b).s
  | 0, a, b, _, hL => by simpa [List.range', W0.lastGo] using hL
  | k + 1, a, b, ⟨⟨I⟩, hS, hB, hT, hQ, ⟨cls, hSI⟩, hpos⟩, hL => by
    have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
    have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
      intro y hy
      rw [subterms_mapC hι] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      rw [sfShape_mapC]; exact hsf y₀ hy₀
    rw [List.range'_succ]
    simp only [W0.lastGo]
    cases h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b a with
    | go b' =>
      dsimp only
      obtain ⟨I'⟩ := bstep_go_ri hι hκ' hdef hsf hcst hscale hlc I hS hB hT
        (fun c v hn hg h0 hsp u hu =>
          ((split_arg hι κ hκ hSP hdef hsf I hS hQ.1 hQ.2.1 hn hg h0 hsp).2.1 u hu).imp
            (fun ⟨a, ha, hnv⟩ => ha ▸ witOK_of_NV κ hκ hnv) id) h
      obtain ⟨hS', hB'⟩ := Risch.TB.SF.bstep_go_sinv (φ := φ) rfl hsf' hcst hS hB h
      obtain ⟨cls', hSI'⟩ := bstep_SI hι hκ hSP hdef hsf I hS hQ hSI h
      have hL' := bstep_go_L0 hlc rfl hsf' hnl hcst hS hB hL h
      exact walk_L0 hι κ hκ hSP hdef hsf hcst hnl hscale hlc k (a + 1) b'
        ⟨⟨I'⟩, hS', hB', bstep_go_rinv hT h, bstep_QA hι hκ hSP hdef hsf hcst I hS hQ h, ⟨cls', hSI'⟩,
          by rw [bstep_go_fst h, hpos, List.range_succ]⟩ hL'
    | _ => exact hL



/-- Not a split request. -/
def notS : BR K₀ K → Prop
  | .rescaleS .. => False
  | _ => True

theorem apply_notS {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {a : AnnC K} {L : List (LedgerE K)} {a0 : Option (AnnC K₀ × List (LedgerE K₀))}
    {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)} {epos : List ℕ} {base : List (Piece K × Bool)}
    {r : BR K₀ K} (h : b.apply cf sub sub0 p a L a0 gen ev epos base = r) : notS r := by
  subst h; unfold BSt.apply; split <;> simp [notS]

theorem pushF_notS {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {p : ℕ}
    {rn : BRun K} : ∀ (l : List (LW K)) (acc : BR K₀ K), notS acc →
      notS (l.foldl (pushF cf sub sub0 p rn) acc)
  | [], _, h => h
  | u :: l, acc, h => by
    rw [List.foldl_cons]
    refine pushF_notS l _ ?_
    cases acc with
    | go bb =>
      unfold pushF; dsimp only
      split_ifs
      · trivial
      · split
        · trivial
        · split <;> simp [notS]
    | _ => exact h

theorem foldl_notS {α : Type} (f : BR K₀ K → α → BR K₀ K)
    (hf : ∀ acc u, notS acc → notS (f acc u)) : ∀ (l : List α) (acc : BR K₀ K), notS acc →
      notS (l.foldl f acc)
  | [], _, h => h
  | u :: l, acc, h => by rw [List.foldl_cons]; exact foldl_notS f hf l _ (hf acc u h)

theorem foldl_ne_S {α : Type} (f : BR K₀ K → α → BR K₀ K)
    (hf : ∀ acc u, notS acc → notS (f acc u)) (l : List α) (acc : BR K₀ K) (hacc : notS acc)
    {ps : List ℕ} {b : BSt K₀ K} (h : l.foldl f acc = .rescaleS ps b) : False := by
  have := foldl_notS f hf l acc hacc
  rw [h] at this
  exact this

theorem logRw_notS {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b : BSt K₀ K}
    {p : ℕ} {c : ExprK K} {r : BR K₀ K} (h : bstep.logRw cf sub sub0 b p c = r) : notS r := by
  subst h
  unfold bstep.logRw; dsimp only
  repeat' split
  all_goals first | exact apply_notS rfl | trivial

/-- The child of an exp node in scope has no `x`-dependent exp or log. -/
theorem noXEL_exp_arg {sub : List (ExprK K)} (hsf : ∀ y ∈ sub, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ sub → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    {c : ExprK K} (hm : ExprK.exp c ∈ sub) : noXEL c = true := by
  by_cases hx : xFreeE (ExprK.exp c) = true
  · exact noXEL_of_xFree c hx
  simp only [Bool.not_eq_true] at hx
  exact noXEL_of_shape c ((shape_exp hx).2 (hsf _ hm)) (hnl c hm hx)

/-- **At the exp node where a pass in class stops, no split is requested.** -/
theorem bstep_ne_rescaleS (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ (e₀.mapC φ).subterms → xFreeE (ExprK.exp b) = false →
      hasLogS b = false)
    {cf : BCfg K₀ K} {rn : BRun K} {m : ℕ} {F : BSt K₀ K} (hP : PInv φ κ'' S e₀ κ rn m F)
    (hL : L0Inv (e₀.mapC φ).subterms F.s) (ps : List ℕ) (b'' : BSt K₀ K) :
    bstep cf rn (e₀.mapC φ).subterms e₀.subterms F m ≠ .rescaleS ps b'' := by
  obtain ⟨-, -, -, hT, -, ⟨cls, hSI⟩, -⟩ := hP
  have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
    intro y hy
    rw [subterms_mapC hι] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [sfShape_mapC]; exact hsf y₀ hy₀
  intro h
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact apply_notS h
    | exact logRw_notS h
    | exact foldl_ne_S _ (by
        intro acc u hacc
        cases acc with
        | go bb =>
          dsimp only
          split_ifs
          · trivial
          · split
            · trivial
            · split <;> simp [notS]
        | _ => exact hacc) _ _ (by exact trivial) h
    | skip
  -- the split request: every bad coordinate is on an exp step
  all_goals
    have hn := ‹(ExprK.mapC (⇑φ) e₀).subterms[m]? = some (ExprK.exp _)›
    have hg := ‹F.s.get (posOf (ExprK.mapC (⇑φ) e₀).subterms _) = some _›
    have hr := ‹spanQS F.s.T.w (F.s.T.D _) = some _›
    have hne := ‹¬ _ = []›
    apply hne
    have hmexp := List.mem_of_getElem? hn
    have hmem := ExprK.child_mem_subterms hmexp (List.mem_singleton_self _)
    have hv := hL.get hg (by rw [getD_posOf hmem]; exact noXEL_exp_arg hsf' hnl hmexp)
    have hspec := (spanQS_spec _ _).1 _ hr
    have hzero : ∀ j : Fin F.s.n, F.isExp.getD j false = false → (‹Fin F.s.n → ℚ› j) = 0 :=
      fun j hj => log_coeffs_zero_of_span F.s.T hT hL.1 hv _ hspec j
        (isLogStep_of_not_isExpAt _ j (fun he => by rw [(hSI.exp j).2 he] at hj; cases hj))
    rw [List.filter_eq_nil_iff]
    intro g hgm
    exfalso
    obtain ⟨j, hj, -⟩ := List.mem_map.1 hgm
    obtain ⟨hjb, hje⟩ := List.mem_filter.1 hj
    have hden := (List.mem_filter.1 hjb).2
    have hex : F.isExp.getD j false = false := by simpa using hje
    rw [hzero j hex] at hden
    simp at hden

end Walk

end Risch.S2b
