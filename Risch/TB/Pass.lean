import Risch.TB.L5b

/-!
# ADR 0055 stage 2b-ii-a′: a pass in class

The walk along a pass carries the realization (L3), TB-S8a's invariant, argument (i)'s predicate,
(Sat) and the visited positions to the state where the pass stops (`walk_all`). At an exp node, a
`rootOverLog` or tower-`rescale` exit there would have a fractional coordinate with every unsplit
coordinate integral, which L5 excludes (`exit_l5`).
-/

namespace Risch.TB.L5

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.Sat Risch.TB.SF CompPoly
open Risch.M2I Risch.PF Risch.Run Risch.FF Risch.Analytic
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀}
  {S : Risch.Build.ExpLog (M z₀)} {e₀ : ExprK K₀}

/-- The walk's invariant at a pass state (positions `[0, m)` visited). -/
def PInv (φ : K₀ →+* K) (κ'' : K₀ →+* M z₀) (S : Risch.Build.ExpLog (M z₀)) (e₀ : ExprK K₀)
    (κ : K₀ →+* ℂ) (rn : BRun K) (m : ℕ) (b : BSt K₀ K) : Prop :=
  Nonempty (RI φ κ'' S e₀ b.s) ∧ SInv φ (e₀.mapC φ).subterms b.s ∧ BL φ b ∧ IsRegularTowerK b.s.T ∧
    QA φ κ z₀ e₀ b ∧ (∃ cls, SIc φ κ rn b.s.T b.isExp b.gpos b.base cls) ∧
    b.s.val.map Prod.fst = List.range m

/-- **The walk to where the pass stops.** -/
theorem walk_all (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c)) (hSP : ∀ y ∈ S.P, ANZ y)
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hcst : ∀ c, ExprK.cst c ∈ (e₀.mapC φ).subterms → ∃ c₀, c = φ c₀)
    {cf : BCfg K₀ K} {rn : BRun K} (hscale : rn.scale = []) (hlc : rn.lc = []) :
    ∀ (k a : ℕ) (b : BSt K₀ K), PInv φ κ'' S e₀ κ rn a b →
      ∃ m, PInv φ κ'' S e₀ κ rn m (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b) ∧
        (bpass.go cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b =
          .go (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b) ∨
         bpass.go cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b =
          bstep cf rn (e₀.mapC φ).subterms e₀.subterms
            (W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' a k) b) m)
  | 0, a, b, h => ⟨a, h, Or.inl (by simp [List.range', bpass.go, W0.lastGo])⟩
  | k + 1, a, b, ⟨⟨I⟩, hS, hB, hT, hQ, ⟨cls, hSI⟩, hpos⟩ => by
    have hκ' : ∀ c, (κ'' c)′ = 0 := fun c => by rw [hκ]; exact const_deriv z₀ _
    have hsf' : ∀ y ∈ (e₀.mapC φ).subterms, (sfShape y).2 = true := by
      intro y hy
      rw [subterms_mapC hι] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      rw [sfShape_mapC]; exact hsf y₀ hy₀
    rw [List.range'_succ]
    simp only [W0.lastGo, bpass.go]
    cases h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b a with
    | go b' =>
      dsimp only
      obtain ⟨I'⟩ := bstep_go_ri hι hκ' hdef hsf hcst hscale hlc I hS hB hT
        (fun c v hn hg h0 hsp u hu =>
          ((split_arg hι κ hκ hSP hdef hsf I hS hQ.1 hQ.2.1 hn hg h0 hsp).2.1 u hu).imp
            (fun ⟨a, ha, hnv⟩ => ha ▸ witOK_of_NV κ hκ hnv) id) h
      obtain ⟨hS', hB'⟩ := Risch.TB.SF.bstep_go_sinv (φ := φ) rfl hsf' hcst hS hB h
      obtain ⟨cls', hSI'⟩ := bstep_SI hι hκ hSP hdef hsf I hS hQ hSI h
      exact walk_all hι κ hκ hSP hdef hsf hcst hscale hlc k (a + 1) b'
        ⟨⟨I'⟩, hS', hB', bstep_go_rinv hT h, bstep_QA hι hκ hSP hdef hsf hcst I hS hQ h, ⟨cls', hSI'⟩,
          by rw [bstep_go_fst h, hpos, List.range_succ]⟩
    | _ => exact ⟨a, ⟨⟨I⟩, hS, hB, hT, hQ, ⟨cls, hSI⟩, hpos⟩, Or.inr (by rw [h])⟩

/-- **L5 at the pass's exp node, in the builder's terms**: with no unsplit bad coordinate, no bad
coordinate. -/
theorem no_bad (hι : Function.Injective φ) (κ : K₀ →+* ℂ)
    (hκ : ∀ c, κ'' c = algebraMap ℂ (M z₀) (κ c))
    (hdef : e₀.Defined κ'' S (X z₀)) (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true)
    (hch : ChainTrans (C := ℂ) κ'' S (X z₀) e₀) {rn : BRun K} {m : ℕ} {F : BSt K₀ K}
    (hP : PInv φ κ'' S e₀ κ rn m F) {c : ExprK K} (hn : (e₀.mapC φ).subterms[m]? = some (.exp c))
    {v : LvlK K F.s.n} (hg : F.s.get (posOf (e₀.mapC φ).subterms c) = some v) {r : Fin F.s.n → ℚ}
    (hr : spanQS F.s.T.w (F.s.T.D v) = some r)
    (hu : ((((List.finRange F.s.n).filter fun j => (r j).den ≠ 1).filter
        fun j => !(F.isExp.getD j.1 false)).map fun l => F.gpos.getD l.1 0).filter
          (fun g => !(rn.splitAt.contains g)) = []) :
    ((List.finRange F.s.n).filter fun j => (r j).den ≠ 1) = [] := by
  obtain ⟨⟨I⟩, -, -, hT, hQ, ⟨cls, hSI⟩, hpos⟩ := hP
  obtain ⟨node₀, hn₀, he⟩ := getElem?_subterms_mapC hι hn
  cases node₀ <;> simp [ExprK.mapC] at he
  rename_i b₀
  subst he
  have hsh : (sfShape b₀).1 = .P ∨ (sfShape b₀).1 = .S ∨ (sfShape b₀).1 = .C := by
    by_cases hx : xFreeE (ExprK.exp b₀) = true
    · have hx' : xFreeE b₀ = true := hx
      rw [sfShape_xfree hx']; split_ifs <;> simp
    · simp only [Bool.not_eq_true] at hx
      exact (shape_exp hx).2 (hsf _ (List.mem_of_getElem? hn₀))
  have hdA := (defined_of_mem hdef (List.mem_of_getElem? hn₀)).2
  have hvis : ∀ q, q < m ↔ ∃ pv ∈ F.s.val, pv.1 = q := by
    intro q
    rw [← List.mem_range, ← hpos, List.mem_map]
  have hall := l5 hι κ hκ I hT hQ hSI hn₀ hsh hg hr hdA hvis hch (fun j hj he' => by
    by_contra hns
    have : F.gpos.getD j 0 ∈ ((((List.finRange F.s.n).filter fun j => (r j).den ≠ 1).filter
        fun j => !(F.isExp.getD j.1 false)).map fun l => F.gpos.getD l.1 0).filter
          (fun g => !(rn.splitAt.contains g)) := by
      simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨⟨j, ⟨hj, by rw [he']; rfl⟩, rfl⟩, by simpa using hns⟩
    rw [hu] at this; cases this)
  exact List.filter_eq_nil_iff.mpr fun j _ => by simp [hall j]

end Risch.TB.L5
