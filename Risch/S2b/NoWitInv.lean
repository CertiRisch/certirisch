import Risch.S2b.NoWit
import Risch.S2b.NoWitAlg
import Risch.TB.SF

/-!
# ADR 0051 S2b-P2: the level-`0` invariant of the builder's walk

`L0Inv sub s`: every exp step's argument lies in level `0` (`ExpArgsL0`), and every visited value
whose node has no `x`-dependent exp or log lies in level `0`. One checker visit keeps it, given the
input's shapes (an `x`-dependent exp's argument has `sfShape` class `P`, `S` or `C` and mentions no
log), the builder's annotations at `x`-free positions (`AnnXF`), and genE annotations without a log
combination (`c = 0`: the builder's `rn.lc` is empty).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]

/-- **The level-`0` invariant.** -/
def L0Inv (sub : List (ExprK K)) (s : StC K) : Prop :=
  ExpArgsL0 s.T ∧ ∀ pv ∈ s.val, noXEL (sub.getD pv.1 .x) = true → InL0 pv.2

theorem L0Inv.get {sub : List (ExprK K)} {s : StC K} (h : L0Inv sub s) {q : ℕ} {v : LvlK K s.n}
    (hg : s.get q = some v) (hq : noXEL (sub.getD q .x) = true) : InL0 v := by
  unfold StC.get at hg
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hm := List.mem_of_find?_eq_some hpv
  have hq' : pv.1 = q := by simpa using List.find?_some hpv
  exact h.2 pv hm (by rw [hq']; exact hq)

theorem L0Inv.set {sub : List (ExprK K)} {s : StC K} (h : L0Inv sub s) {p : ℕ} {v : LvlK K s.n}
    (hv : noXEL (sub.getD p .x) = true → InL0 v) : L0Inv sub (s.set p v) := by
  refine ⟨h.1, fun pv hpv => ?_⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2 pv hpv
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem L0Inv.push {sub : List (ExprK K)} {s : StC K} (h : L0Inv sub s) {st : StepK K s.n} {p : ℕ}
    {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hT : ExpArgsL0 (s.T.snoc st))
    (hv : noXEL (sub.getD p .x) = true → InL0 (f (LvlK.t s.n))) :
    L0Inv sub (s.push st p hh f) := by
  refine ⟨hT, fun pv hpv => ?_⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact fun hq => (h.2 pv' hpv' hq).up
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem L0Inv.pushLog {sub : List (ExprK K)} {s : StC K} (h : L0Inv sub s) {v : LvlK K s.n}
    {hv : v ≠ 0} {hh : K} : L0Inv sub (s.pushW (.log v hv) hh) := by
  refine ⟨h.1, fun pv hpv => ?_⟩
  obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
  exact fun hq => (h.2 pv' hpv' hq).up

theorem visitC_genW_log {σ : List K} {L : List (LedgerE K)} {sub : List (ExprK K)} {s s' : StC K}
    {p : ℕ} {u : LW K} {hh : K} (h : visitC σ L sub s p (.genW u hh) = .ok s') :
    ∃ v hv, s' = s.pushW (.log v hv) hh := by
  simp only [visitC] at h
  by_cases h0 : LW.eval s.n u = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [h0, pure, Except.pure] at h; exact ⟨_, _, h.symm⟩

/-- A child of a node without an `x`-dependent exp or log has none either. -/
theorem noXEL_child {node c : ExprK K} (h : noXEL node = true) (hc : c ∈ node.children) :
    noXEL c = true := by
  cases node <;> simp_all [ExprK.children, noXEL]
  all_goals first
    | (rcases hc with rfl | rfl <;> simp_all)
    | (subst hc; simp_all [xFreeE, noXEL_of_xFree])

/-- **One checker visit keeps the level-`0` invariant.** -/
theorem visit_L0Inv {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hsf : ∀ y ∈ sub, (sfShape y).2 = true)
    (hnl : ∀ b, ExprK.exp b ∈ sub → xFreeE (ExprK.exp b) = false → hasLogS b = false)
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : L0Inv sub s) (hv : visitC σ L sub s p a = .ok s')
    (hxf : ∀ node, sub[p]? = some node → xFreeE node = true → AnnXF a)
    (hc0 : ∀ d c q m, a = .genE d c q m → vecOf c s.n = 0) :
    L0Inv sub s' := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨v, hv0, rfl⟩ := visitC_genW_log hv
    exact h.pushLog
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  have hchild : ∀ {node c : ExprK K} {v : LvlK K s.n}, sub[p]? = some node →
      c ∈ node.children → s.get (posOf sub c) = some v → noXEL node = true → InL0 v := by
    intro node c v hn hc hg hnode
    have hmem : c ∈ sub := by
      subst hsub
      exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc
    exact h.get hg (by rw [getD_posOf hmem]; exact noXEL_child hnode hc)
  cases hV with
  | x hn => exact h.set fun _ => inL0_x s.n
  | cst c hn => exact h.set fun _ => inL0_cst s.n c
  | add b c vb vc hn hb hc =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact (hchild hn (by simp [ExprK.children]) hb hq).add
      (hchild hn (by simp [ExprK.children]) hc hq)
  | mul b c vb vc hn hb hc =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact (hchild hn (by simp [ExprK.children]) hb hq).mul
      (hchild hn (by simp [ExprK.children]) hc hq)
  | neg b vb hn hb =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact (hchild hn (by simp [ExprK.children]) hb hq).neg
  | inv b vb hn hb _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact (hchild hn (by simp [ExprK.children]) hb hq).inv
  | zpow b z vb hn hb _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact (hchild hn (by simp [ExprK.children]) hb hq).zpow z
  | genL b vb hv0 hh hn hb =>
    by_cases hx : xFreeE (ExprK.log b) = true
    · exact (hxf _ hn hx).elim
    refine h.push h.1 fun hq => ?_
    rw [getD_of_get hn] at hq
    simp [noXEL, hx] at hq
  | genE b vb d c q m hn hb hd _ _ =>
    by_cases hx : xFreeE (ExprK.exp b) = true
    · exact (hxf _ hn hx).elim
    simp only [Bool.not_eq_true] at hx
    have hmem := List.mem_of_getElem? hn
    have hcb := (shape_exp hx).2 (hsf _ hmem)
    have hb0 : noXEL b = true := noXEL_of_shape b hcb (hnl b hmem hx)
    have hvb : InL0 vb := by
      have hbm : b ∈ sub := by
        subst hsub
        exact ExprK.child_mem_subterms hmem (by simp [ExprK.children])
      exact h.get hb (by rw [getD_posOf hbm]; exact hb0)
    refine h.push ⟨h.1, ?_⟩ fun hq => ?_
    · rw [hc0 d c q m rfl]
      have hz : combZ (0 : Fin s.n → ℤ) s.T.theta = 0 := by simp [combZ, combQK]
      rw [hz, add_zero]
      exact (hvb.sub (inL0_cst _ q)).div (inL0_natCast _ d)
    · rw [getD_of_get hn] at hq
      simp [noXEL, hx] at hq
  | rwE b vb k m q hn hb _ _ _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    have hx : xFreeE (ExprK.exp b) = true := by simpa [noXEL] using hq
    have hk := hxf _ hn hx
    simp only [AnnXF] at hk
    rw [vecOf_zero hk]
    simp only [radProdK, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
    exact inL0_cst _ _
  | rwL b vb N k m hn hb _ _ _ _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    have hx : xFreeE (ExprK.log b) = true := by simpa [noXEL] using hq
    have hk := hxf _ hn hx
    simp only [AnnXF] at hk
    rw [vecOf_zero hk]
    have : combQK (fun j => (((0 : Fin s.n → ℤ) j : ℚ)) / N) s.T.theta = 0 := by simp [combQK]
    rw [this, zero_add]
    exact inL0_cst _ _

end Risch.S2b
