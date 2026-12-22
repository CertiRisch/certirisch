
/-! # Scratch: QI-RB v2 (`rebase_germ`), part 1: the folds -/

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.M2I Risch.Analytic
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `Σ n·a` over a list, as `combW`/`linW` write it. -/
def cf (l : List (ExprK K × ℤ)) : ExprK K := l.foldr (fun an acc => .add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0)
/-- `∏ exp(b)^k` over a list, as `monoW` writes it. -/
def mf (l : List (ExprK K × ℤ)) : ExprK K := l.foldr (fun bk acc => .mul (.zpow (.exp bk.1) bk.2) acc) (.cst 1)

theorem combW_eq (w : RebaseW K) (n : List ℤ) : combW w n = cf ((w.coords.map (·.1)).zip n) := rfl
theorem linW_eq (w : RebaseW K) (m : List ℤ) : linW w m = cf ((basW w).zip m) := rfl
theorem monoW_eq (w : RebaseW K) (m : List ℤ) : monoW w m = mf ((basW w).zip m) := rfl

variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

/-- The values, in the domain's structure. -/
def evQ (t : ExprK K) : M z₀ := t.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)

theorem evQ_intCst (k : ℤ) : evQ κ z₀ D (.cst (k : K)) = (k : M z₀) := by
  simp [evQ, ExprK.eval]

theorem evQ_cf (l : List (ExprK K × ℤ)) :
    evQ κ z₀ D (cf l) = (l.map fun an => (an.2 : M z₀) * evQ κ z₀ D an.1).sum := by
  induction l with
  | nil => simp [cf, evQ, ExprK.eval]
  | cons an l ih =>
    simp only [cf, List.foldr_cons] at ih ⊢
    rw [show evQ κ z₀ D (.add (.mul (.cst (an.2 : K)) an.1) (l.foldr _ (.cst 0))) =
      evQ κ z₀ D (.cst (an.2 : K)) * evQ κ z₀ D an.1 + evQ κ z₀ D (l.foldr (fun an acc =>
        ExprK.add (.mul (.cst (an.2 : K)) an.1) acc) (.cst 0)) from rfl, ih, evQ_intCst]
    simp

theorem evQ_cf_mem (l : List (ExprK K × ℤ)) (h : ∀ an ∈ l, evQ κ z₀ D an.1 ∈ D.A) :
    evQ κ z₀ D (cf l) ∈ D.A := by
  rw [evQ_cf]
  refine D.A.list_sum_mem fun x hx => ?_
  obtain ⟨an, han, rfl⟩ := List.mem_map.1 hx
  rw [← zsmul_eq_mul]
  exact D.A.zsmul_mem (h an han) _

theorem expAn_zsmul {a : M z₀} (ha : a ∈ AnG z₀) (k : ℤ) : expAn z₀ ((k : M z₀) * a) = expAn z₀ a ^ k := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hk : AnalyticAt ℂ (fun z => (k : ℂ) * f z) z₀ := analyticAt_const.mul hf
  have e1 : (k : M z₀) * mk z₀ f hf.meromorphicAt = mk z₀ (fun z => (k : ℂ) * f z) hk.meromorphicAt := by
    rw [show (k : M z₀) = algebraMap ℂ (M z₀) (k : ℂ) by simp]
    exact mk_mul z₀ (MeromorphicAt.const _ _) hf.meromorphicAt
  rw [e1, expAn_mk hk, expAn_mk hf]
  obtain ⟨hFk, ek⟩ := mk_zpowC hf.cexp k (.inr (Complex.exp_ne_zero _))
  rw [ek, mk_eq_mk]
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp]
  rw [← Complex.exp_int_mul]

theorem expAn_zeroQ : expAn z₀ (0 : M z₀) = 1 := by
  have h : (0 : M z₀) = mk z₀ (fun _ => (0 : ℂ)) (analyticAt_const (v := (0 : ℂ))).meromorphicAt := rfl
  rw [h, expAn_mk analyticAt_const, mk_one, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp

theorem evQ_mf (l : List (ExprK K × ℤ)) (h : ∀ bk ∈ l, evQ κ z₀ D bk.1 ∈ D.A) :
    evQ κ z₀ D (mf l) = expAn z₀ (evQ κ z₀ D (cf l)) := by
  induction l with
  | nil =>
    simp only [mf, cf, List.foldr_nil]
    show (algebraMap ℂ (M z₀)) (κ 1) = expAn z₀ ((algebraMap ℂ (M z₀)) (κ 0))
    rw [map_one, map_one, map_zero, map_zero, expAn_zeroQ]
  | cons bk l ih =>
    have hb := h bk (List.mem_cons_self ..)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hcf : evQ κ z₀ D (cf l) ∈ AnG z₀ := D.an _ (evQ_cf_mem κ z₀ D l fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hkb : (bk.2 : M z₀) * evQ κ z₀ D bk.1 ∈ AnG z₀ := by
      rw [← zsmul_eq_mul]; exact (anSub z₀).zsmul_mem (D.an _ hb) _
    show expAn z₀ (evQ κ z₀ D bk.1) ^ bk.2 * evQ κ z₀ D (mf l) =
      expAn z₀ (evQ κ z₀ D (.cst (bk.2 : K)) * evQ κ z₀ D bk.1 + evQ κ z₀ D (cf l))
    rw [evQ_intCst, expAn_add hkb hcf, expAn_zsmul z₀ (D.an _ hb)]
    rw [hl]

end

end Risch.Analytic.QI
