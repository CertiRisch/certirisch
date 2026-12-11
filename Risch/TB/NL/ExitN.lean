import Risch.TB.NL.L5N
import Risch.TB.Pass

/-!
# ADR 0063 step 2: the pass's stop in an empty-ledger witness-free run

Both invariants with the visited positions (`XInv`) hold along the pass up to where it stops
(`walk_all_nl`); there no `rootOverLog` refusal and no tower rescale happens (`exit_nl`), by L5
(`no_bad_nl`).
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
  Risch.TB.L5
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {κ : K₀ →+* ℂ} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : ExpLog (M z₀)} {e₀ : ExprK K₀}
  {K₁ : Type} [Field K₁] [DecidableEq K₁] [CharZero K₁] [ConstSpan K₁] {sub0 : List (ExprK K₁)}

/-- Both invariants at a pass state with positions `[0, m)` visited. -/
def XInv (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (κ'' : K₀ →+* M z₀) (S : ExpLog (M z₀)) (e₀ : ExprK K₀)
    (rn : BRun K) (m : ℕ) (b : BSt K₁ K) : Prop :=
  Nonempty (RX φ κ'' S e₀ b.s) ∧ (∃ cls, SIn φ κ rn b.s.T b.isExp b.gpos b.base cls) ∧
    (∀ h ∈ b.s.sh, h = 0) ∧ IsRegularTowerK b.s.T ∧ b.s.val.map Prod.fst = List.range m

/-- **The invariants to where the pass stops.** -/
theorem walk_all_nl (hι : Function.Injective φ) (hdef : e₀.Defined κ'' S (X z₀))
    {cf : BCfg K₁ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = [])
    (hshift : rn.shift = []) :
    ∀ (k a : ℕ) (b : BSt K₁ K), XInv φ κ κ'' S e₀ rn a b →
      (stOf (bpass.go cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b)).L = [] →
      hasW (stOf (bpass.go cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b)) = false →
      ∃ m, XInv φ κ κ'' S e₀ rn m (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b) ∧
        (bpass.go cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b =
          .go (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b) ∨
         bpass.go cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b =
          bstep cf rn (e₀.mapC φ).subterms sub0
            (W0.lastGo cf rn (e₀.mapC φ).subterms sub0 (List.range' a k) b) m)
  | 0, a, b, h, _, _ => ⟨a, h, Or.inl (by simp [List.range', bpass.go, W0.lastGo])⟩
  | k + 1, a, b, ⟨⟨I⟩, ⟨cls, hS⟩, hsh, hT, hpos⟩, hL, hW => by
    rw [List.range'_succ] at hL hW ⊢
    simp only [W0.lastGo, bpass.go] at hL hW ⊢
    cases h : bstep cf rn (e₀.mapC φ).subterms sub0 b a with
    | go b' =>
      rw [h] at hL hW
      dsimp only at hL hW ⊢
      have hE := pass_mono (cf := cf) (rn := rn) (sub := (e₀.mapC φ).subterms) (sub0 := sub0)
        (List.range' (a + 1) k) b'
      have hW' := hE.noW hW
      obtain ⟨⟨I'⟩, hsh'⟩ := bstep_go_rx hι hdef hscale hlc hshift I hsh hT h (hE.L_nil hL) hW'
      obtain ⟨cls', hS'⟩ := bstep_SIn hι I hS h hW'
      exact walk_all_nl hι hdef hscale hlc hshift k (a + 1) b'
        ⟨⟨I'⟩, ⟨cls', hS'⟩, hsh', bstep_go_rinv hT h, by rw [bstep_go_fst h, hpos, List.range_succ]⟩
        hL hW
    | _ => exact ⟨a, ⟨⟨I⟩, ⟨cls, hS⟩, hsh, hT, hpos⟩, Or.inr (by rw [h])⟩

/-- **L5 at the pass's exp node, in the builder's terms**: with no unsplit bad coordinate, no bad
coordinate. -/
theorem no_bad_nl (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {rn : BRun K}
    {m : ℕ} {F : BSt K₁ K} (hP : XInv φ κ κ'' S e₀ rn m F) {c : ExprK K}
    (hn : (e₀.mapC φ).subterms[m]? = some (.exp c))
    {v : LvlK K F.s.n} (hg : F.s.get (posOf (e₀.mapC φ).subterms c) = some v) {r : Fin F.s.n → ℚ}
    (hr : spanQS F.s.T.w (F.s.T.D v) = some r)
    (hu : ((((List.finRange F.s.n).filter fun j => (r j).den ≠ 1).filter
        fun j => !(F.isExp.getD j.1 false)).map fun l => F.gpos.getD l.1 0).filter
          (fun g => !(rn.splitAt.contains g)) = []) :
    ((List.finRange F.s.n).filter fun j => (r j).den ≠ 1) = [] := by
  obtain ⟨⟨I⟩, ⟨cls, hS⟩, -, hT, hpos⟩ := hP
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hdA := (defined_of_mem hdef (List.mem_of_getElem? hn₀)).2
  have hvis : ∀ q, q < m ↔ ∃ pv ∈ F.s.val, pv.1 = q := by
    intro q
    rw [← List.mem_range, ← hpos, List.mem_map]
  have hall := l5_nl hι hκ I hT hS hn₀ hg hr hdA hvis hch (fun j hj he' => by
    by_contra hns
    have : F.gpos.getD j 0 ∈ ((((List.finRange F.s.n).filter fun j => (r j).den ≠ 1).filter
        fun j => !(F.isExp.getD j.1 false)).map fun l => F.gpos.getD l.1 0).filter
          (fun g => !(rn.splitAt.contains g)) := by
      simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨⟨j, ⟨hj, by rw [he']; rfl⟩, rfl⟩, by simpa using hns⟩
    rw [hu] at this; cases this)
  exact List.filter_eq_nil_iff.mpr fun j _ => by simp [hall j]

/-- **No `rootOverLog` and no tower rescale** at the pass's stopping state. -/
theorem exit_nl (hι : Function.Injective φ) (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {cf : BCfg K₁ K}
    {rn : BRun K} {m : ℕ} {F : BSt K₁ K} (hP : XInv φ κ κ'' S e₀ rn m F) {b' : BSt K₁ K} :
    bstep cf rn (e₀.mapC φ).subterms sub0 F m ≠ .fail .rootOverLog b' ∧
      ∀ upd p, bstep cf rn (e₀.mapC φ).subterms sub0 F m ≠ .rescale upd p b' := by
  have key : ∀ (r' : BR K₁ K), bstep cf rn (e₀.mapC φ).subterms sub0 F m = r' → ¬ isNR r' →
      False := by
    intro r' h hr'
    unfold bstep at h
    dsimp only at h
    repeat' (split at h)
    all_goals first
      | (subst h; exact hr' (isNR_go _))
      | (subst h; exact hr' (isNR_internal _ _))
      | (subst h; exact hr' (isNR_undef _))
      | (subst h; exact hr' (isNR_oos _ _))
      | (subst h; exact hr' trivial)
      | exact hr' (apply_isNR h)
      | exact hr' (logRw_isNR h)
      | skip
    all_goals first
      | exact hr' (h ▸ pushF_isNR _ _ (isNR_go _))
      | (cases h; exact hr' (apply_isNR ‹_›))
      | skip
    all_goals
      have hb := no_bad_nl hι hκ hdef hch hP ‹(ExprK.mapC _ e₀).subterms[m]? = some (.exp _)›
        ‹F.s.get (posOf _ _) = some _› ‹spanQS _ (F.s.T.D _) = some _›
        (not_not.mp ‹¬((_ : List ℕ) ≠ [])›)
      simp only [hb, List.filter_nil, ne_eq, not_true_eq_false] at *
  exact ⟨fun h => key _ h (fun h' => h' rfl), fun upd p h => key _ h (fun h' => h')⟩

end Risch.TB.NL
