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
    have hn := ‹sub[p]? = some (ExprK.exp _)›
    have hg := ‹b.s.get (posOf sub _) = some _›
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have htry := ‹(_ <|> _) = some _›
    have hmem := List.mem_of_getElem? hn
    have hcm := ExprK.child_mem_subterms (hsub ▸ hmem) (by simp only [ExprK.children, List.mem_singleton]; rfl)
    rw [← hsub] at hcm
    have hv := hI.get hg (by rw [getD_posOf hcm]; exact hexp _ hmem)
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


section Ledger

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

theorem noXEL_of_noEL : ∀ a : ExprK K, noEL a = true → noXEL a = true
  | .x, _ | .cst _, _ => rfl
  | .add b c, h | .mul b c, h => by
    simp only [noEL, Bool.and_eq_true] at h
    simp [noXEL, noXEL_of_noEL b h.1, noXEL_of_noEL c h.2]
  | .neg b, h | .inv b, h | .zpow b _, h => by
    simp only [noEL] at h; simp [noXEL, noXEL_of_noEL b h]
  | .exp _, h | .log _, h => by simp [noEL] at h

variable (φ) in
/-- **The ledger invariant:** exp entries' constants come from `K₀`; log entries' coefficient is `1`. -/
def LedI (L : List (LedgerE K)) : Prop :=
  ∀ e ∈ L, (∀ i a, e = .expK i a → ∃ a₀, a = φ a₀) ∧ (∀ i c bb ab, e = .logK i c bb ab → c = 1)

theorem logRw_LedI {cf : BCfg K₀ K} {sub : List (ExprK K)} {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K}
    {p : ℕ} {c : ExprK K} (hD : LedI φ b.L) (hv : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (h : bstep.logRw cf sub sub0 b p c = .go b') : LedI φ b'.L := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨-, -, hL⟩ := apply_fields h
    have hκ := kappa_ne_zero (hv _ ‹b.s.get (posOf sub c) = some _›) ‹constOfK _ = some _›
    rcases logConstAnn_ledger hκ ‹logConstAnn _ _ _ _ _ = Except.ok _› with hs | ⟨-, κ0, -, hL', -⟩
    · rw [hL, hs]; exact hD
    · rw [hL, hL']
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hD e he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨fun _ _ h' => (by cases h'), fun _ _ _ _ h' => (by cases h'; rfl)⟩

/-- An exp argument's value is in the image and in level `0`. -/
theorem exp_child_inv {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true) {s : StC K} (hI : IInv (φ := φ) sub s)
    (hL0 : L0Inv sub s) {p : ℕ} {c : ExprK K} {v : LvlK K s.n} (hn : sub[p]? = some (.exp c))
    (hg : s.get (posOf sub c) = some v) : InI φ v ∧ InL0 v := by
  have hmexp := List.mem_of_getElem? hn
  have hcm : c ∈ sub := by
    subst hsub
    exact ExprK.child_mem_subterms hmexp (List.mem_singleton_self _)
  have hnel := hexp c hmexp
  exact ⟨hI.get hg (by rw [getD_posOf hcm]; exact hnel),
    hL0.get hg (by rw [getD_posOf hcm]; exact noXEL_of_noEL _ hnel)⟩

/-- **Every builder step keeps the ledger invariant** (no log combination, no split position;
exp arguments without exp or log; a regular tower). -/
theorem bstep_go_LedI {cf : BCfg K₀ K} {rn : BRun K} (hsp : rn.splitAt = []) {e : ExprK K}
    {sub : List (ExprK K)} (hsub : sub = e.subterms) (hexp : ∀ b, ExprK.exp b ∈ sub → noEL b = true)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} (hI : IInv (φ := φ) sub b.s)
    (hL0 : L0Inv sub b.s) (hreg : IsRegularTowerK b.s.T) (hD : LedI φ b.L)
    (h : bstep cf rn sub sub0 b p = .go b') : LedI φ b'.L := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (rw [(apply_fields h).2.2]; exact hD)
    | (refine logRw_LedI hD ?_ h
       intro v hv'
       revert hv'
       rw [‹b.s.get (posOf sub _) = some _›]
       intro hv'
       rw [← Option.some.inj hv']
       assumption)
    | exact (‹∀ (b' : BSt K₀ K), _ = BR.go b' → False› _ h).elim
    | (cases h
       dsimp only
       rw [(apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2]
       exact hD)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : K) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)
    | skip
  -- a new exp entry
  all_goals
    obtain ⟨hv, hv0⟩ := exp_child_inv hsub hexp hI hL0 ‹sub[p]? = some (ExprK.exp _)›
      ‹b.s.get (posOf sub _) = some _›
    obtain ⟨Q₀, hQ⟩ := expConst_mem hI hreg hL0.1 hv hv0 ‹spanQS b.s.T.w (b.s.T.D _) = some _›
      ‹constOfK (_ - combZ _ _) = some _›
    rw [(apply_fields h).2.2]
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hD e he
    · simp only [List.mem_singleton] at he
      subst he
      refine ⟨fun _ _ h' => ?_, fun _ _ _ _ h' => by cases h'⟩
      cases h'
      exact ⟨Q₀ / (lookD rn.ediv p 1 : ℕ), by rw [map_div₀, map_natCast, hQ]⟩

end Ledger


section FQ

/-- **F1: no coefficient on a log entry.** With exp constants from `FQ k` and log entries
`1·σᵢ` at their own index, a `ℚ`-relation writing an element of `FQ k` through the ledger's
exponents has coefficient `0` on every log entry. -/
theorem logCoeff_zero' {k J : ℕ} {L : List (LedgerE (FQ (k + J)))} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE (FQ (k + J))), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : FQ (k + J)} (hQ : ∃ Q₀, Q = liftHom k J Q₀) (rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ)
    (hsum : ∑ j, (rr j : FQ (k + J)) * (L.map (·.a (symsFQ k J))).get j = Q)
    (j : Fin (L.map (·.a (symsFQ k J))).length)
    (hj : ∃ i c bb ab, L.getD j (.expK 0 0) = .logK i c bb ab) : rr j = 0 := by
  have hjL : (j : ℕ) < L.length := by simpa using j.isLt
  have hv : k + 1 + j < k + J + 1 := by omega
  -- the entry at `j` and the other entries
  have hentry : ∀ j' : Fin (L.map (·.a (symsFQ k J))).length,
      (L.map (·.a (symsFQ k J))).get j' = (L[(j' : ℕ)]'(by simpa using j'.isLt)).a (symsFQ k J) := by
    intro j'; simp
  have hlog : (L.map (·.a (symsFQ k J))).get j = FQ.fvar (k + J) ⟨k + 1 + j, hv⟩ := by
    obtain ⟨i, c, bb, ab, he⟩ := hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL] at he
    simp only [Option.getD_some] at he
    have hi := hidx j _ (List.getElem?_eq_getElem hjL)
    rw [he] at hi
    simp only [LedgerE.idx] at hi
    have hc := (hD _ (List.getElem_mem hjL)).2 i c bb ab he
    rw [hentry, he, LedgerE.a, hc, one_mul, hi, symsFQ_getD k J _ (by omega)]
  refine coeff_zero_of_notMem (FQ.otherSub (k + J) (k + 1 + j)) rr _ Q ?_ hsum j ?_ ?_
  · obtain ⟨Q₀, rfl⟩ := hQ; exact lift_mem_otherSub (by omega) Q₀
  · rw [hlog]; exact fvar_notMem_otherSub hv
  · intro j' hne
    have hjL' : (j' : ℕ) < L.length := by simpa using j'.isLt
    rw [hentry]
    obtain ⟨h1, h2⟩ := hD _ (List.getElem_mem hjL')
    cases he : L[(j' : ℕ)]'hjL' with
    | expK i a =>
      obtain ⟨a₀, rfl⟩ := h1 i a he
      exact lift_mem_otherSub (by omega) a₀
    | logK i c bb ab =>
      have hi := hidx j' _ (List.getElem?_eq_getElem hjL')
      rw [he] at hi
      simp only [LedgerE.idx] at hi
      rw [LedgerE.a, h2 i c bb ab he, one_mul, hi, symsFQ_getD k J _ (by omega)]
      refine Subfield.subset_closure ⟨⟨k + 1 + j', by omega⟩, ?_, rfl⟩
      intro heq
      apply hne
      exact Fin.ext (by simp at heq; omega)

theorem logCoeff_zero {k J : ℕ} {L : List (LedgerE (FQ (k + J)))} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE (FQ (k + J))), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : FQ (k + J)} (hQ : ∃ Q₀, Q = liftHom k J Q₀) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (j : Fin (L.map (·.a (symsFQ k J))).length)
    (hj : ∃ i c bb ab, L.getD j (.expK 0 0) = .logK i c bb ab) : rr j = 0 := by
  have hspec := (spanQS_spec _ _).1 _ hrr
  rw [combQK_cst] at hspec
  exact logCoeff_zero' hD hidx hlen hQ rr (RingHom.injective (LvlK.cst (K := FQ (k + J)) 0) hspec) j hj

/-- **F1: the builder's fallback test (a) is false**: no fractional coefficient lies on a log entry. -/
theorem fallbackA_false {k J : ℕ} {L : List (LedgerE (FQ (k + J)))} (hD : LedI (liftHom k J) L)
    (hidx : ∀ (i : ℕ) (e : LedgerE (FQ (k + J))), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : FQ (k + J)} (hQ : ∃ Q₀, Q = liftHom k J Q₀) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr) :
    ((List.finRange (L.map (·.a (symsFQ k J))).length).filter fun j => (rr j).den ≠ 1).any
      (fun j => match L.getD j.1 (.expK 0 0) with | .logK .. => true | _ => false) = false := by
  rw [List.any_eq_false]
  intro j hj hm
  have hden := (List.mem_filter.1 hj).2
  have hlog : ∃ i c bb ab, L.getD j (.expK 0 0) = .logK i c bb ab := by
    revert hm
    cases L.getD j (.expK 0 0) <;> simp
  have h0 := logCoeff_zero hD hidx hlen hQ hrr j hlog
  rw [h0] at hden
  simp at hden

end FQ


section Scope

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- No exp or log, from: no `x`-dependent exp or log, no log, no `x`-free exp. -/
theorem noEL_of : ∀ a : ExprK K, noXEL a = true → hasLogS a = false →
    (∀ c, ExprK.exp c ∈ a.subterms → xFreeE (ExprK.exp c) = false) → noEL a = true
  | .x, _, _, _ | .cst _, _, _, _ => rfl
  | .add b c, h1, h2, h3 => by
    simp only [noXEL, Bool.and_eq_true] at h1
    simp only [hasLogS, Bool.or_eq_false_iff] at h2
    simp only [noEL, Bool.and_eq_true]
    exact ⟨noEL_of b h1.1 h2.1 fun d hd => h3 d (ExprK.mem_subterms_add.2 (.inr (.inl hd))),
      noEL_of c h1.2 h2.2 fun d hd => h3 d (ExprK.mem_subterms_add.2 (.inr (.inr hd)))⟩
  | .mul b c, h1, h2, h3 => by
    simp only [noXEL, Bool.and_eq_true] at h1
    simp only [hasLogS, Bool.or_eq_false_iff] at h2
    simp only [noEL, Bool.and_eq_true]
    exact ⟨noEL_of b h1.1 h2.1 fun d hd => h3 d (ExprK.mem_subterms_mul.2 (.inr (.inl hd))),
      noEL_of c h1.2 h2.2 fun d hd => h3 d (ExprK.mem_subterms_mul.2 (.inr (.inr hd)))⟩
  | .neg b, h1, h2, h3 =>
    noEL_of b h1 h2 fun d hd => h3 d ((ExprK.mem_subterms_unary (f := ExprK.neg) rfl).2 (.inr hd))
  | .inv b, h1, h2, h3 =>
    noEL_of b h1 h2 fun d hd => h3 d ((ExprK.mem_subterms_unary (f := ExprK.inv) rfl).2 (.inr hd))
  | .zpow b z, h1, h2, h3 =>
    noEL_of b h1 h2 fun d hd => h3 d ((ExprK.mem_subterms_unary (f := fun a => ExprK.zpow a z) rfl).2 (.inr hd))
  | .exp b, h1, _, h3 => by
    have := h3 b ((ExprK.mem_subterms_unary (f := ExprK.exp) rfl).2 (.inl rfl))
    simp only [noXEL] at h1
    rw [h1] at this; cases this
  | .log _, _, h2, _ => by simp [hasLogS] at h2

theorem noEL_mapC {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K → K') :
    ∀ a : ExprK K, noEL (a.mapC ι) = noEL a
  | .x | .cst _ | .exp _ | .log _ => rfl
  | .add b c | .mul b c => by simp [ExprK.mapC, noEL, noEL_mapC ι b, noEL_mapC ι c]
  | .neg b | .inv b | .zpow b _ => by simp [ExprK.mapC, noEL, noEL_mapC ι b]

end Scope

/-- **On the headline's scope no exp's argument contains an exp or a log** (the two narrowings,
`sfIn` and `expArgHasLog`). -/
theorem exp_args_noEL {k : ℕ} {e₀ : ExprK (FQ k)} (hsf : sfIn e₀ = true)
    (hnl : expArgHasLog e₀ = false) (hn1 : expArgHasXFreeExp e₀ = false)
    (hn2 : xFreeExpArgHasExp e₀ = false) : ∀ b, ExprK.exp b ∈ e₀.subterms → noEL b = true := by
  intro b hb
  have hlog : hasLogS b = false := by
    by_contra hl
    obtain ⟨t, ht, c, rfl⟩ := exists_log_of_hasLogS b (by simpa using hl)
    have : expArgHasLog e₀ = true := by
      unfold expArgHasLog
      rw [List.any_eq_true]
      exact ⟨_, hb, by simp only; rw [List.any_eq_true]; exact ⟨_, ht, rfl⟩⟩
    rw [hnl] at this; cases this
  by_cases hx : xFreeE (ExprK.exp b) = true
  · have hxb : xFreeE b = true := by simpa [xFreeE] using hx
    refine noEL_of b (noXEL_of_xFree b hxb) hlog fun c hc => ?_
    exfalso
    have : xFreeExpArgHasExp e₀ = true := by
      unfold xFreeExpArgHasExp
      rw [List.any_eq_true]
      refine ⟨_, hb, ?_⟩
      simp only [hxb, Bool.true_and]
      rw [List.any_eq_true]
      exact ⟨_, hc, rfl⟩
    rw [hn2] at this; cases this
  · simp only [Bool.not_eq_true] at hx
    have hshape := (shape_exp hx).2 (sfIn_sub hsf _ hb)
    refine noEL_of b (noXEL_of_shape b hshape hlog) hlog fun c hc => ?_
    by_contra hcx
    simp only [Bool.not_eq_false] at hcx
    have : expArgHasXFreeExp e₀ = true := by
      unfold expArgHasXFreeExp
      rw [List.any_eq_true]
      refine ⟨_, hb, ?_⟩
      have hxb : xFreeE b = false := by simpa [xFreeE] using hx
      simp only [hxb, Bool.not_false, Bool.true_and]
      rw [List.any_eq_true]
      exact ⟨_, hc, hcx⟩
    rw [hn1] at this; cases this

/-- The same, after the coefficient map. -/
theorem exp_args_noEL_mapC {k J : ℕ} {ι : FQ k → FQ (k + J)} (hι : Function.Injective ι)
    {e₀ : ExprK (FQ k)} (h : ∀ b, ExprK.exp b ∈ e₀.subterms → noEL b = true) :
    ∀ b, ExprK.exp b ∈ (e₀.mapC ι).subterms → noEL b = true := by
  intro b hb
  rw [subterms_mapC hι] at hb
  obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
  cases y <;> simp [ExprK.mapC] at hyb
  rename_i b₀
  subst hyb
  rw [noEL_mapC]
  exact h b₀ hy

end Risch.S2b
