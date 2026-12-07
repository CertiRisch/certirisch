import Risch.S2b.FreeLedger
import Risch.S2b.RelFreeC
import Risch.S2b.RanRel

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's exp half, F1

F1: on the headline's scope no exp constant has a fractional coefficient on a log entry, so the
builder's fallback (a) is never taken. Its algebraic part (this section): `ι`'s image avoids every
log symbol's variable (`lift_mem_otherSub`), so a `ℚ`-relation that writes an element of the image
through the ledger's exponents puts coefficient `0` on each log entry (`coeff_zero_of_notMem`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.W0

section Alg

open MvPolynomial

/-- **`ι`'s image avoids the variables above `k`.** -/
theorem lift_mem_otherSub {k J v : ℕ} (hv : k + 1 ≤ v) (x : FQ k) :
    liftHom k J x ∈ FQ.otherSub (k + J) v := by
  have key : ∀ a : MvPolynomial (Fin (k + 1)) ℤ, liftHom k J (evF k a) ∈ FQ.otherSub (k + J) v := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C z =>
      rw [show evF k (C z) = (z : FQ k) by simp [evF], map_intCast]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp (Subfield.subset_closure ⟨⟨i, by omega⟩, ?_, ?_⟩)
      · simp only [ne_eq]; have := i.isLt; omega
      · rw [show evF k (X i) = FQ.fvar k i by simp [evF]]
        exact liftFn_fvar k J i
  induction x using Quotient.inductionOn with
  | h r =>
    change liftHom k J (FQ.mk r) ∈ _
    rw [mk_eq_evF, map_div₀]
    exact div_mem (key _) (key _)

/-- A log symbol's variable is outside the subfield of the other variables. -/
theorem fvar_notMem_otherSub {m v : ℕ} (hv : v < m + 1) : FQ.fvar m ⟨v, hv⟩ ∉ FQ.otherSub m v :=
  fun h => fvar_not_mem_freeSub hv (otherSub_le_freeSub m v h)

/-- A `ℚ`-combination through the constant embedding. -/
theorem combQK_cst {K : Type} [Field K] [DecidableEq K] [CharZero K] {m : ℕ} (r : Fin m → ℚ)
    (as : Fin m → K) :
    combQK r (fun j => LvlK.cst 0 (as j)) = LvlK.cst 0 (∑ j, (r j : K) * as j) := by
  simp [combQK, map_sum, map_mul, map_ratCast]

/-- **A coefficient on an element outside a subfield is `0`** when the target and every other
term lie in the subfield. -/
theorem coeff_zero_of_notMem {K : Type} [Field K] [CharZero K] (F : Subfield K) {m : ℕ}
    (r : Fin m → ℚ) (as : Fin m → K) (Q : K) (hQ : Q ∈ F) (hsum : ∑ j, (r j : K) * as j = Q)
    (j0 : Fin m) (hj0 : as j0 ∉ F) (hrest : ∀ j, j ≠ j0 → as j ∈ F) : r j0 = 0 := by
  by_contra hne
  apply hj0
  have hsplit : ∑ j, (r j : K) * as j = (r j0 : K) * as j0 + ∑ j ∈ Finset.univ.erase j0, (r j : K) * as j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have hrest' : ∑ j ∈ Finset.univ.erase j0, (r j : K) * as j ∈ F :=
    sum_mem fun j hj => mul_mem (SubfieldClass.ratCast_mem F _) (hrest j (Finset.ne_of_mem_erase hj))
  have hr0 : (r j0 : K) ≠ 0 := by exact_mod_cast hne
  have : as j0 = (r j0 : K)⁻¹ * (Q - ∑ j ∈ Finset.univ.erase j0, (r j : K) * as j) := by
    rw [← hsum, hsplit]; field_simp; ring
  rw [this]
  exact mul_mem (inv_mem (SubfieldClass.ratCast_mem F _)) (sub_mem hQ hrest')

end Alg


section Inv

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] (φ : K₀ →+* K)

/-- An element in the image of `φ`'s level map. -/
def InI {n : ℕ} (v : LvlK K n) : Prop := v ∈ (LvlK.mapRH φ n).fieldRange

variable {φ}

theorem mapRH_up (n : ℕ) (w : LvlK K₀ n) :
    LvlK.mapRH φ (n + 1) (LvlK.up w) = LvlK.up (LvlK.mapRH φ n w) := by
  rw [LvlK.mapRH_coe, LvlK.mapRH_coe, LvlK.mapF_up]

theorem InI.up {n : ℕ} {v : LvlK K n} (h : InI φ v) : InI φ (LvlK.up v) := by
  obtain ⟨w, rfl⟩ := h; exact ⟨LvlK.up w, mapRH_up n w⟩

theorem inI_t (n : ℕ) : InI φ (LvlK.t (K := K) n) :=
  ⟨LvlK.t n, by rw [LvlK.mapRH_coe, LvlK.mapF_t]⟩

theorem inI_cst (n : ℕ) (c₀ : K₀) : InI φ (LvlK.cst n (φ c₀)) := ⟨_, LvlK.mapRH_cst φ n c₀⟩

theorem inI_x (n : ℕ) : InI φ (LvlK.x (K := K) n) := by
  induction n with
  | zero => exact ⟨LvlK.x 0, by rw [LvlK.mapRH_coe]; exact Frac.mapF_X _⟩
  | succ n ih => exact ih.up

/-- No exp or log occurs (structurally). -/
def noEL : ExprK K → Bool
  | .x | .cst _ => true
  | .add a b | .mul a b => noEL a && noEL b
  | .neg a | .inv a | .zpow a _ => noEL a
  | .exp _ | .log _ => false

/-- Every exp step's argument is in the image. -/
def ExpArgsI : {n : ℕ} → TowerK K n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => ExpArgsI T
  | _, .snoc T (.exp b) => ExpArgsI T ∧ InI φ b

/-- Every generator's `θ` is in the image (a log step's is its generator). -/
theorem theta_inI : ∀ {n : ℕ} (T : TowerK K n), ExpArgsI (φ := φ) T → ∀ j, InI φ (T.theta j)
  | 0, .base, _, j => j.elim0
  | _, .snoc T (.log _ _), h, j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.theta, Fin.lastCases_last]; exact inI_t _
    · simp only [TowerK.theta, Fin.lastCases_castSucc]; exact (theta_inI T h i).up
  | _, .snoc T (.exp b), h, j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [TowerK.theta, Fin.lastCases_last]; exact h.2.up
    · simp only [TowerK.theta, Fin.lastCases_castSucc]; exact (theta_inI T h.1 i).up

/-- The shifts: one per step, `0` on every exp step. -/
def ShOK (s : StC K) : Prop :=
  s.sh.length = s.n ∧ ∀ j : Fin s.n, isLogStep s.T j = false → s.sh.getD j 0 = 0

theorem ShOK.snoc {s : StC K} (h : ShOK s) (st : StepK K s.n) (hh : K)
    (h0 : isLogStep (s.T.snoc st) (Fin.last s.n) = false → hh = 0) :
    (s.sh ++ [hh]).length = s.n + 1 ∧ ∀ j : Fin (s.n + 1), isLogStep (s.T.snoc st) j = false →
      (s.sh ++ [hh]).getD j 0 = 0 := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  refine Fin.lastCases ?_ (fun i hi => ?_) j hj
  · intro hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [h.1])]
    simp [h.1, h0 hl]
  · have hi' : isLogStep s.T i = false := by
      cases st <;> simpa [isLogStep, Fin.lastCases_castSucc] using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [h.1]),
      ← List.getD_eq_getElem?_getD]
    exact h.2 i hi'

/-- **The image invariant.** -/
def IInv (sub : List (ExprK K)) (s : StC K) : Prop :=
  ExpArgsI (φ := φ) s.T ∧ (∀ pv ∈ s.val, noEL (sub.getD pv.1 .x) = true → InI φ pv.2) ∧ ShOK s

theorem IInv.get {sub : List (ExprK K)} {s : StC K} (h : IInv (φ := φ) sub s) {q : ℕ}
    {v : LvlK K s.n} (hg : s.get q = some v) (hq : noEL (sub.getD q .x) = true) : InI φ v := by
  unfold StC.get at hg
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hm := List.mem_of_find?_eq_some hpv
  have hq' : pv.1 = q := by simpa using List.find?_some hpv
  exact h.2.1 pv hm (by rw [hq']; exact hq)

theorem IInv.set {sub : List (ExprK K)} {s : StC K} (h : IInv (φ := φ) sub s) {p : ℕ}
    {v : LvlK K s.n} (hv : noEL (sub.getD p .x) = true → InI φ v) : IInv (φ := φ) sub (s.set p v) := by
  refine ⟨h.1, fun pv hpv => ?_, h.2.2⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2.1 pv hpv
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem IInv.push {sub : List (ExprK K)} {s : StC K} (h : IInv (φ := φ) sub s) {st : StepK K s.n}
    {p : ℕ} {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hT : ExpArgsI (φ := φ) (s.T.snoc st))
    (hv : noEL (sub.getD p .x) = true → InI φ (f (LvlK.t s.n)))
    (h0 : isLogStep (s.T.snoc st) (Fin.last s.n) = false → hh = 0) :
    IInv (φ := φ) sub (s.push st p hh f) := by
  refine ⟨hT, fun pv hpv => ?_, h.2.2.snoc st hh h0⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact fun hq => (h.2.1 pv' hpv' hq).up
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem IInv.pushLog {sub : List (ExprK K)} {s : StC K} (h : IInv (φ := φ) sub s) {v : LvlK K s.n}
    {hv : v ≠ 0} {hh : K} : IInv (φ := φ) sub (s.pushW (.log v hv) hh) := by
  refine ⟨h.1, fun pv hpv => ?_, h.2.2.snoc _ hh (by simp [isLogStep])⟩
  obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
  exact fun hq => (h.2.1 pv' hpv' hq).up

theorem noEL_child {node c : ExprK K} (h : noEL node = true) (hc : c ∈ node.children) :
    noEL c = true := by
  cases node <;> simp_all [ExprK.children, noEL]
  all_goals (rcases hc with rfl | rfl <;> simp_all)

end Inv


section Visit

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- **One checker visit keeps the image invariant**, when exp arguments have no exp or log,
constants come from `K₀`, and a genE annotation has no log combination and its constant from `K₀`. -/
theorem visit_IInv {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : IInv (φ := φ) sub s) (hv : visitC σ L sub s p a = .ok s')
    (hgE : ∀ d c q m, a = .genE d c q m → vecOf c s.n = 0 ∧ ∃ q₀, q = φ q₀) :
    IInv (φ := φ) sub s' := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨v, hv0, rfl⟩ := visitC_genW_log hv
    exact h.pushLog
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  have hchild : ∀ {node c : ExprK K} {v : LvlK K s.n}, sub[p]? = some node →
      c ∈ node.children → s.get (posOf sub c) = some v → noEL node = true → InI φ v := by
    intro node c v hn hc hg hnode
    have hmem : c ∈ sub := by
      subst hsub
      exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc
    exact h.get hg (by rw [getD_posOf hmem]; exact noEL_child hnode hc)
  cases hV with
  | x hn => exact h.set fun _ => inI_x s.n
  | cst c hn =>
    refine h.set fun _ => ?_
    obtain ⟨c₀, rfl⟩ := hcst c (List.mem_of_getElem? hn)
    exact inI_cst s.n c₀
  | add b c vb vc hn hb hc =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact add_mem (hchild hn (by simp [ExprK.children]) hb hq) (hchild hn (by simp [ExprK.children]) hc hq)
  | mul b c vb vc hn hb hc =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact mul_mem (hchild hn (by simp [ExprK.children]) hb hq) (hchild hn (by simp [ExprK.children]) hc hq)
  | neg b vb hn hb =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact neg_mem (hchild hn (by simp [ExprK.children]) hb hq)
  | inv b vb hn hb _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact inv_mem (hchild hn (by simp [ExprK.children]) hb hq)
  | zpow b z vb hn hb _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    exact zpow_mem (hchild hn (by simp [ExprK.children]) hb hq) z
  | genL b vb hv0 hh hn hb =>
    refine h.push h.1 (fun hq => ?_) (by simp [isLogStep])
    rw [getD_of_get hn] at hq
    simp [noEL] at hq
  | genE b vb d c q m hn hb hd _ _ =>
    have hmem := List.mem_of_getElem? hn
    have hvb : InI φ vb := by
      have hbm : b ∈ sub := by
        subst hsub
        exact ExprK.child_mem_subterms hmem (by simp [ExprK.children])
      exact h.get hb (by rw [getD_posOf hbm]; exact hexp b hmem)
    obtain ⟨hc0, q₀, rfl⟩ := hgE d c q m rfl
    refine h.push ⟨h.1, ?_⟩ (fun hq => ?_) (fun _ => rfl)
    · rw [hc0]
      have hz : combZ (0 : Fin s.n → ℤ) s.T.theta = 0 := by simp [combZ, combQK]
      rw [hz, add_zero]
      exact div_mem (sub_mem hvb (inI_cst _ q₀)) (natCast_mem _ d)
    · rw [getD_of_get hn] at hq
      simp [noEL] at hq
  | rwE b vb k m q hn hb _ _ _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    simp [noEL] at hq
  | rwL b vb N k m hn hb _ _ _ _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    simp [noEL] at hq

end Visit


section Step

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- A constant in the image comes from `K₀`. -/
theorem const_of_inI {n : ℕ} {v : LvlK K n} {q : K} (hv : InI φ v) (h : constOfK v = some q) :
    ∃ q₀, q = φ q₀ := by
  have hc := constOfK_spec h
  rw [← hc] at hv
  obtain ⟨q₀, hq₀⟩ := cst_mem_range_mapRH φ n q hv
  exact ⟨q₀, hq₀.symm⟩

/-- The genE constant `q` the builder proposes (from the mirror) comes from `K₀`. -/
theorem genE_q_mem {cf : BCfg K₀ K} (hι : cf.ι = ⇑φ) {n : ℕ} {v : LvlK K n} (hv : InI φ v)
    (o : Option (LvlK K₀ n)) :
    ∃ q₀, (o.bind fun v0 => constOfK (v - LvlK.mapF cf.ι n v0)).getD 0 = φ q₀ := by
  cases o with
  | none => exact ⟨0, by simp⟩
  | some v0 =>
    cases hc : constOfK (v - LvlK.mapF cf.ι n v0) with
    | none => exact ⟨0, by simp [hc]⟩
    | some q =>
      simp only [Option.bind_some, hc, Option.getD_some]
      have hm : InI φ (v - LvlK.mapF cf.ι n v0) := by
        refine sub_mem hv ⟨v0, ?_⟩
        rw [hι, LvlK.mapRH_coe]
      obtain ⟨q₀, rfl⟩ := const_of_inI hm hc
      exact ⟨q₀, rfl⟩

theorem apply_IInv {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hI : IInv (φ := φ) sub b.s)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b')
    (hgE : ∀ d c q m, a = .genE d c q m → vecOf c b.s.n = 0 ∧ ∃ q₀, q = φ q₀) :
    IInv (φ := φ) sub b'.s :=
  visit_IInv hsub hexp hcst hI (apply_fields h).1 hgE

theorem logRw_IInv {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {c : ExprK K}
    (hI : IInv (φ := φ) sub b.s) (h : bstep.logRw cf sub sub0 b p c = .go b') :
    IInv (φ := φ) sub b'.s := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    exact apply_IInv hsub hexp hcst hI h (fun d c' q m ha => by
      obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
      rw [hrw] at ha
      cases ha)

/-- **Every builder step keeps the image invariant** (no log combination, no split position). -/
theorem bstep_go_IInv {cf : BCfg K₀ K} (hι : cf.ι = ⇑φ) {rn : BRun K} (hlc : rn.lc = [])
    (hsp : rn.splitAt = []) {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ}
    (hI : IInv (φ := φ) sub b.s) (h : bstep cf rn sub sub0 b p = .go b') : IInv (φ := φ) sub b'.s := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  case h_1 =>
    rename_i c hn _ v hg _ _ _ _ _ _ _ _
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have htry := ‹(_ <|> _) = some _›
    have hmem := List.mem_of_getElem? hn
    have hcm : c ∈ sub := by
      subst hsub
      exact ExprK.child_mem_subterms hmem (by simp [ExprK.children])
    have hv : InI φ v := hI.get hg (by rw [getD_posOf hcm]; exact hexp c hmem)
    have key := apply_IInv hsub hexp hcst hI hap ?g
    case g =>
      intro d c' q m ha
      rcases try_genE htry with ⟨m', hm⟩ | ⟨m', hm⟩ <;> (rw [hm] at ha; cases ha)
      · exact ⟨vecOf_cv_zero hlc _ _ _ _, genE_q_mem hι hv _⟩
      · exact ⟨vecOf_cv_zero hlc _ _ _ _, 0, by simp⟩
    exact key
  all_goals first
    | (refine apply_IInv hsub hexp hcst hI h ?_; intro _ _ _ _ ha; cases ha; done)
    | exact logRw_IInv hsub hexp hcst hI h
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)

end Step


section Const

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem foldr_zip_zero : ∀ (k : List ℤ) (sh : List K), (∀ i, k.getD i 0 = 0 ∨ sh.getD i 0 = 0) →
    (k.zip sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0 = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: k, h :: sh, hz => by
    simp only [List.zip_cons_cons, List.foldr_cons]
    rw [foldr_zip_zero k sh (fun i => by simpa using hz (i + 1))]
    rcases hz 0 with h0 | h0
    · simp at h0; simp [h0]
    · simp at h0; simp [h0]

/-- **The exp constant of an exp argument in the image is in `φ`'s image** (regular tower; log
coefficients vanish, shifts vanish on exp steps). -/
theorem expConst_mem {sub : List (ExprK K)} {s : StC K} (hI : IInv (φ := φ) sub s)
    (hreg : IsRegularTowerK s.T) (hL0 : ExpArgsL0 s.T) {v : LvlK K s.n} (hv : InI φ v)
    (hv0 : InL0 v) {r : Fin s.n → ℚ} (hr : spanQS s.T.w (s.T.D v) = some r) {q : K}
    (hq : constOfK (v - combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta) = some q) :
    ∃ Q₀, q + s.shK ((List.finRange s.n).map fun j => (r j).num) = φ Q₀ := by
  have hlog := log_coeffs_zero_of_span s.T hreg hL0 hv0 r ((spanQS_spec _ _).1 _ hr)
  have hcomb : InI φ (combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta) := by
    unfold combZ combQK
    exact sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem _ _) (theta_inI s.T hI.1 j)
  obtain ⟨q₀, rfl⟩ := const_of_inI (sub_mem hv hcomb) hq
  have hsh : s.shK ((List.finRange s.n).map fun j => (r j).num) = 0 := by
    unfold StC.shK
    refine foldr_zip_zero _ _ fun i => ?_
    by_cases hi : i < s.n
    · by_cases hl : isLogStep s.T ⟨i, hi⟩ = true
      · left
        have hfr : (List.finRange s.n)[i]? = some ⟨i, hi⟩ := by simp [hi]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hfr]
        simp [hlog ⟨i, hi⟩ hl]
      · right
        exact hI.2.2.2 ⟨i, hi⟩ (by simpa using hl)
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl
  exact ⟨q₀, by rw [hsh, add_zero]⟩

end Const

end Risch.S2b
