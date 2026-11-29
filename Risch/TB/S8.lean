import Risch.TB.S6Root
import Risch.TB.WalkW

/-!
# ADR 0055 stage 2b-ii-b: the after-witness specialization in class, and TB-S8

In class, the walk's invariant at `cexpAn r` (the exponential on all germs analytic at `r`) holds
along a whole pass, witness generators included: the class invariant `InvC` (2b-ii-a′'s `PInv` at the
walked positions) gives every split's pushed pieces their values and logarithms (`foldOK_cls`).
-/

namespace Risch.TB.L5

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.Sat Risch.TB.SF Risch.TB.W0 CompPoly
open Risch.M2I Risch.PF Risch.Run Risch.FF Risch.Analytic
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {e₀ : ExprK K₀}

/-- **The class walk's invariant**: `PInv` at the walked positions, the rest consecutive. -/
def InvC (φ : K₀ →+* K) (κ : K₀ →+* ℂ) (r : ℝ) (e₀ : ExprK K₀) (rn : BRun K) (ps : List ℕ)
    (b : BSt K₀ K) : Prop :=
  ∃ m k, ps = List.range' m k ∧ PInv φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn m b

theorem invC_step (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true) {cf : BCfg K₀ K} {rn : BRun K}
    (hscale : rn.scale = []) (hlc : rn.lc = []) {p : ℕ} {ps : List ℕ} {b b' : BSt K₀ K}
    (hI : InvC φ κ r e₀ rn (p :: ps) b)
    (h : bstep cf rn (e₀.mapC φ).subterms e₀.subterms b p = .go b') : InvC φ κ r e₀ rn ps b' := by
  obtain ⟨m, k, hps, hP⟩ := hI
  cases k with
  | zero => simp at hps
  | succ k =>
    rw [List.range'_succ] at hps
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps
    obtain ⟨m', hP', -⟩ := walk_all hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf
      (fun c hc => cst_mem_mapC hι hc) (cf := cf) hscale hlc 1 p b hP
    have hl : W0.lastGo cf rn (e₀.mapC φ).subterms e₀.subterms (List.range' p 1) b = b' := by
      simp [List.range', W0.lastGo, h]
    rw [hl] at hP'
    have hm : m' = p + 1 := by
      have h2 := bstep_go_fst h
      rw [hP.2.2.2.2.2.2, ← List.range_succ, hP'.2.2.2.2.2.2] at h2
      simpa using congrArg List.length h2
    exact ⟨m', k, by rw [hm], hP'⟩

/-- **In class, the split's pushes keep the walk's invariant** at `cexpAn r`: argument (i) makes every
pushed piece a level-0 piece over `K₀` nonzero at `r` (its value read by `evC`, with an analytic
logarithm) or a covered `X` (skipped). -/
theorem foldOK_cls (hι : Function.Injective φ) (κ : K₀ →+* ℂ) (r : ℝ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hsf : ∀ y ∈ e₀.subterms, (sfShape y).2 = true) {cf : BCfg K₀ K} (hφ : ⇑φ = cf.ι) {rn : BRun K}
    (hshift : rn.shift = []) {m : ℕ} {b : BSt K₀ K}
    (hP : PInv φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) e₀ κ rn m b) (s : List (M (r : ℂ)))
    (p : ℕ) :
    FoldOK cf ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (Real.cexpAn (r : ℂ))
      (evC φ ((algebraMap ℂ (M (r : ℂ))).comp κ) (X (r : ℂ))) (X (r : ℂ)) e₀ s rn b p := by
  intro W c v hn hg hv0 hsp bb hfold
  obtain ⟨⟨I⟩, hS, -, -, hQ, -, -⟩ := hP
  have hn' : (e₀.mapC φ).subterms[p]? = some (.log c) := by rw [hφ]; exact hn
  have hg' : b.s.get (posOf (e₀.mapC φ).subterms c) = some v := by rw [hφ]; exact hg
  have hsp' := (split_arg hι κ (fun _ => rfl) (fun y hy => ANZ.of_Pc hy) hdef hsf I hS hQ.1 hQ.2.1
    hn' hg' hv0 hsp).2.1
  refine push_fold_W (cf := cf) hshift (splitIn b.base (decompLv b.s.n v).1).2
    ⟨b.s, b.anns, b.L, b.epos, b.isExp, b.gpos, b.ev, b.m0, (splitIn b.base (decompLv b.s.n v).1).1⟩ bb
    (W.congr rfl rfl rfl rfl) (fun u hu => ?_) hfold
  rcases hsp' u hu with ⟨a, rfl, ha⟩ | hcov
  · exact .inl ⟨fun b₁ W₁ => ⟨(nv_facts φ hφ κ r ha b₁ W₁).1, (nv_facts φ hφ κ r ha b₁ W₁).2.1⟩,
      (nv_facts φ hφ κ r ha _ W).2.2⟩
  · exact .inr hcov

end Risch.TB.L5
