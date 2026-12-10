import Risch.S2b.FreeU

/-!
# ADR 0051 known debt 27, steps 3–4: F1 on the widened scope

F1 (`FreeExpF1.lean`) proves that no exp constant has a fractional coefficient on a log entry,
through the image invariant `IInv`: the values at positions with no exp or log below (`noEL`) lie in
`ι`'s image. On the widened scope (`S2bInR` v4: no exp narrowing) an exp's argument may contain an
`x`-free exp, whose value is a monomial in exp entries' symbols, outside `ι`'s image.

Here the invariant tracks the positions with no log and no `x`-dependent exp or log below (`noLX`),
and the field is any `φ`'s image; for `FQ` it is the subfield `FA` avoiding the variables of the
final ledger's log entries (`FreeF2`). An `x`-free exp's value is `Π σᵢ^{mᵢ}` over exp entries
(F1 itself at that position), so it stays in the field.
-/

namespace Risch.S2b

set_option linter.unusedSectionVars false

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.W0

section Inv

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- No log, and no `x`-dependent exp or log (structurally). -/
def noLX (a : ExprK K) : Bool := noXEL a && !hasLogS a

theorem hasLogS_of_noEL : ∀ a : ExprK K, noEL a = true → hasLogS a = false
  | .x, _ | .cst _, _ => rfl
  | .add b c, h | .mul b c, h => by
    simp only [noEL, Bool.and_eq_true] at h
    simp [hasLogS, hasLogS_of_noEL b h.1, hasLogS_of_noEL c h.2]
  | .neg b, h | .inv b, h | .zpow b _, h => by
    simp only [noEL] at h; simp [hasLogS, hasLogS_of_noEL b h]
  | .exp _, h | .log _, h => by simp [noEL] at h

theorem noLX_of_noEL (a : ExprK K) (h : noEL a = true) : noLX a = true := by
  simp [noLX, noXEL_of_noEL a h, hasLogS_of_noEL a h]

theorem noLX_child {node c : ExprK K} (h : noLX node = true) (hc : c ∈ node.children) :
    noLX c = true := by
  simp only [noLX, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨h1, h2⟩ := h
  cases node <;> simp_all [ExprK.children, noXEL, hasLogS, xFreeE]
  all_goals first
    | (rcases hc with rfl | rfl <;> simp_all)
    | (subst hc; exact noXEL_of_xFree _ h1)

/-- **The widened image invariant.** -/
def IInvX (sub : List (ExprK K)) (s : StC K) : Prop :=
  ExpArgsI (φ := φ) s.T ∧ (∀ pv ∈ s.val, noLX (sub.getD pv.1 .x) = true → InI φ pv.2) ∧ ShOK s

theorem IInvX.toIInv {sub : List (ExprK K)} {s : StC K} (h : IInvX (φ := φ) sub s) :
    IInv (φ := φ) sub s :=
  ⟨h.1, fun pv hpv hq => h.2.1 pv hpv (noLX_of_noEL _ hq), h.2.2⟩

theorem IInvX.get {sub : List (ExprK K)} {s : StC K} (h : IInvX (φ := φ) sub s) {q : ℕ}
    {v : LvlK K s.n} (hg : s.get q = some v) (hq : noLX (sub.getD q .x) = true) : InI φ v := by
  unfold StC.get at hg
  obtain ⟨pv, hpv, rfl⟩ := Option.map_eq_some_iff.mp hg
  have hm := List.mem_of_find?_eq_some hpv
  have hq' : pv.1 = q := by simpa using List.find?_some hpv
  exact h.2.1 pv hm (by rw [hq']; exact hq)

theorem IInvX.set {sub : List (ExprK K)} {s : StC K} (h : IInvX (φ := φ) sub s) {p : ℕ}
    {v : LvlK K s.n} (hv : noLX (sub.getD p .x) = true → InI φ v) : IInvX (φ := φ) sub (s.set p v) := by
  refine ⟨h.1, fun pv hpv => ?_, h.2.2⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · exact h.2.1 pv hpv
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem IInvX.push {sub : List (ExprK K)} {s : StC K} (h : IInvX (φ := φ) sub s) {st : StepK K s.n}
    {p : ℕ} {hh : K} {f : LvlK K (s.n + 1) → LvlK K (s.n + 1)} (hT : ExpArgsI (φ := φ) (s.T.snoc st))
    (hv : noLX (sub.getD p .x) = true → InI φ (f (LvlK.t s.n)))
    (h0 : isLogStep (s.T.snoc st) (Fin.last s.n) = false → hh = 0) :
    IInvX (φ := φ) sub (s.push st p hh f) := by
  refine ⟨hT, fun pv hpv => ?_, h.2.2.snoc st hh h0⟩
  rcases List.mem_append.mp hpv with hpv | hpv
  · obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
    exact fun hq => (h.2.1 pv' hpv' hq).up
  · cases hpv with
    | head => exact hv
    | tail _ h => cases h

theorem IInvX.pushLog {sub : List (ExprK K)} {s : StC K} (h : IInvX (φ := φ) sub s) {v : LvlK K s.n}
    {hv : v ≠ 0} {hh : K} : IInvX (φ := φ) sub (s.pushW (.log v hv) hh) := by
  refine ⟨h.1, fun pv hpv => ?_, h.2.2.snoc _ hh (by simp [isLogStep])⟩
  obtain ⟨pv', hpv', rfl⟩ := List.mem_map.mp hpv
  exact fun hq => (h.2.1 pv' hpv' hq).up

end Inv


section Visit

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
  [CharZero K] [Risch.S2.ConstSpan K] {φ : K₀ →+* K}

/-- **One checker visit keeps the widened image invariant**, when exp arguments have no log and no
`x`-dependent exp or log, constants come from `K₀`, a genE annotation has no log combination and
its constant from `K₀`, and an exp rewrite at a `noLX` position (an `x`-free exp) has its value in
the image. -/
theorem visit_IInvX {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noLX b = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {σ : List K} {L : List (LedgerE K)} {s s' : StC K} {p : ℕ} {a : AnnC K}
    (h : IInvX (φ := φ) sub s) (hv : visitC σ L sub s p a = .ok s')
    (hgE : ∀ d c q m, a = .genE d c q m → vecOf c s.n = 0 ∧ ∃ q₀, q = φ q₀)
    (hgX : ∀ d c q m b, a = .genE d c q m → sub[p]? = some (.exp b) → noLX (.exp b) = false)
    (hrwE : ∀ k m b, a = .rwE k m → sub[p]? = some (.exp b) → noLX (.exp b) = true →
      InI φ (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m))) :
    IInvX (φ := φ) sub s' := by
  by_cases ha : ∃ u hh, a = AnnC.genW u hh
  · obtain ⟨u, hh, rfl⟩ := ha
    obtain ⟨v, hv0, rfl⟩ := visitC_genW_log hv
    exact h.pushLog
  push_neg at ha
  obtain ⟨-, hV⟩ := visitC_ok ha hv
  have hchild : ∀ {node c : ExprK K} {v : LvlK K s.n}, sub[p]? = some node →
      c ∈ node.children → s.get (posOf sub c) = some v → noLX node = true → InI φ v := by
    intro node c v hn hc hg hnode
    have hmem : c ∈ sub := by
      subst hsub
      exact ExprK.child_mem_subterms (List.mem_of_getElem? hn) hc
    exact h.get hg (by rw [getD_posOf hmem]; exact noLX_child hnode hc)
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
    simp [noLX, noXEL, hasLogS] at hq
  | genE b vb d c q m hn hb hd _ _ =>
    have hmem := List.mem_of_getElem? hn
    have hvb : InI φ vb := by
      have hbm : b ∈ sub := by
        subst hsub
        exact ExprK.child_mem_subterms hmem (by simp [ExprK.children])
      exact h.get hb (by rw [getD_posOf hbm]; exact hexp b hmem)
    have hX := hgX d c q m b rfl hn
    obtain ⟨hc0, q₀, rfl⟩ := hgE d c q m rfl
    refine h.push ⟨h.1, ?_⟩ (fun hq => ?_) (fun _ => rfl)
    · rw [hc0]
      have hz : combZ (0 : Fin s.n → ℤ) s.T.theta = 0 := by simp [combZ, combQK]
      rw [hz, add_zero]
      exact div_mem (sub_mem hvb (inI_cst _ q₀)) (natCast_mem _ d)
    · rw [getD_of_get hn, hX] at hq
      cases hq
  | rwE b vb k m q hn hb _ _ _ =>
    exact h.set fun hq => hrwE k m b rfl hn (by rw [getD_of_get hn] at hq; exact hq)
  | rwL b vb N k m hn hb _ _ _ _ =>
    refine h.set fun hq => ?_
    rw [getD_of_get hn] at hq
    simp [noLX, noXEL, hasLogS] at hq

end Visit


section FA

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

/-- **The subfield avoiding the log entries' variables** of a ledger `Lf` (the pass's final
ledger): the symbols of `Lf`'s log entries are outside it; `ι`'s image and the exp entries' symbols
are inside. -/
noncomputable def FA (k J : ℕ) (Lf : List (LedgerE (FQ (k + J)))) : Subfield (FQ (k + J)) :=
  ⨅ (i : ℕ) (_ : i < J ∧ isLogAt Lf i = true), FQ.otherSub (k + J) (k + 1 + i)

theorem mem_FA {Lf : List (LedgerE KJ)} {x : KJ} :
    x ∈ FA k J Lf ↔ ∀ i, i < J → isLogAt Lf i = true → x ∈ FQ.otherSub (k + J) (k + 1 + i) := by
  unfold FA
  simp only [Subfield.mem_iInf]
  exact ⟨fun h i hi hl => h i ⟨hi, hl⟩, fun h i hi => h i hi.1 hi.2⟩

theorem lift_mem_FA (Lf : List (LedgerE KJ)) (x : FQ k) : liftHom k J x ∈ FA k J Lf :=
  mem_FA.2 fun _ _ _ => lift_mem_otherSub (by omega) x

theorem sym_mem_FA {Lf : List (LedgerE KJ)} {i : ℕ} (hi : i < J) (hl : isLogAt Lf i = false) :
    (symsFQ k J).getD i 0 ∈ FA k J Lf := by
  rw [symsFQ_getD k J i hi]
  refine mem_FA.2 fun j _ hj => Subfield.subset_closure ⟨⟨k + 1 + i, by omega⟩, ?_, rfl⟩
  intro heq
  have : i = j := by simp at heq; omega
  subst this
  rw [hl] at hj; cases hj

/-- `ι`'s image lies in `FA`'s image on the levels. -/
theorem inI_of_lift (Lf : List (LedgerE KJ)) {n : ℕ} {v : LvlK KJ n}
    (hv : InI (liftHom k J) v) : InI (FA k J Lf).subtype v := by
  classical
  obtain ⟨w, rfl⟩ := hv
  let g : FQ k →+* FA k J Lf := (liftHom k J).codRestrict (FA k J Lf) (lift_mem_FA Lf)
  have hg : (FA k J Lf).subtype.comp g = liftHom k J := by ext x; rfl
  refine ⟨LvlK.mapRH g n w, ?_⟩
  rw [LvlK.mapRH_mapRH, hg]

theorem inI_cstF {Lf : List (LedgerE KJ)} (n : ℕ) {c : KJ} (hc : c ∈ FA k J Lf) :
    InI (FA k J Lf).subtype (LvlK.cst n c) := by
  classical
  have := inI_cst (φ := (FA k J Lf).subtype) n ⟨c, hc⟩
  simpa using this

theorem mem_of_inI_cst {Lf : List (LedgerE KJ)} {n : ℕ} {v : LvlK KJ n} {q : KJ}
    (hv : InI (FA k J Lf).subtype v) (h : constOfK v = some q) : q ∈ FA k J Lf := by
  classical
  have hc := constOfK_spec h
  rw [← hc] at hv
  obtain ⟨q₀, hq₀⟩ := cst_mem_range_mapRH (FA k J Lf).subtype n q hv
  rw [← hq₀]; exact q₀.2

/-- **The ledger invariant over `FA`:** exp entries' constants lie in `FA`; log entries'
coefficient is `1`. -/
def LedIF (Lf : List (LedgerE KJ)) (L : List (LedgerE KJ)) : Prop :=
  ∀ e ∈ L, (∀ i a, e = .expK i a → a ∈ FA k J Lf) ∧ (∀ i c bb ab, e = .logK i c bb ab → c = 1)

theorem LedIF.of_LedI {Lf L : List (LedgerE KJ)} (h : LedI (liftHom k J) L) : LedIF Lf L :=
  fun e he => ⟨fun i a hea => by obtain ⟨a₀, rfl⟩ := (h e he).1 i a hea; exact lift_mem_FA Lf a₀,
    (h e he).2⟩

/-- `L`'s log entries are `Lf`'s (a prefix, as far as the log positions go). -/
def LogPre (Lf L : List (LedgerE KJ)) : Prop := ∀ i, isLogAt L i = true → isLogAt Lf i = true

/-- **F1 over `FA`: no coefficient on a log entry.** -/
theorem logCoeff_zeroF {Lf L : List (LedgerE KJ)} (hD : LedIF Lf L) (hpre : LogPre Lf L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : KJ} (hQ : Q ∈ FA k J Lf) (rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ)
    (hsum : ∑ j, (rr j : KJ) * (L.map (·.a (symsFQ k J))).get j = Q)
    (j : Fin (L.map (·.a (symsFQ k J))).length)
    (hj : ∃ i c bb ab, L.getD j (.expK 0 0) = .logK i c bb ab) : rr j = 0 := by
  have hjL : (j : ℕ) < L.length := by simpa using j.isLt
  have hv : k + 1 + j < k + J + 1 := by omega
  have hentry : ∀ j' : Fin (L.map (·.a (symsFQ k J))).length,
      (L.map (·.a (symsFQ k J))).get j' = (L[(j' : ℕ)]'(by simpa using j'.isLt)).a (symsFQ k J) := by
    intro j'; simp
  have hjlog : isLogAt L j = true := by
    obtain ⟨i, c, bb, ab, he⟩ := hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL] at he
    simp only [Option.getD_some] at he
    unfold isLogAt; rw [List.getElem?_eq_getElem hjL, he]
  have hFA : ∀ x ∈ FA k J Lf, x ∈ FQ.otherSub (k + J) (k + 1 + j) :=
    fun x hx => mem_FA.1 hx j (by omega) (hpre j hjlog)
  have hlog : (L.map (·.a (symsFQ k J))).get j = FQ.fvar (k + J) ⟨k + 1 + j, hv⟩ := by
    obtain ⟨i, c, bb, ab, he⟩ := hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL] at he
    simp only [Option.getD_some] at he
    have hi := hidx j _ (List.getElem?_eq_getElem hjL)
    rw [he] at hi
    simp only [LedgerE.idx] at hi
    have hc := (hD _ (List.getElem_mem hjL)).2 i c bb ab he
    rw [hentry, he, LedgerE.a, hc, one_mul, hi, symsFQ_getD k J _ (by omega)]
  refine coeff_zero_of_notMem (FQ.otherSub (k + J) (k + 1 + j)) rr _ Q (hFA Q hQ) hsum j ?_ ?_
  · rw [hlog]; exact fvar_notMem_otherSub hv
  · intro j' hne
    have hjL' : (j' : ℕ) < L.length := by simpa using j'.isLt
    rw [hentry]
    obtain ⟨h1, h2⟩ := hD _ (List.getElem_mem hjL')
    cases he : L[(j' : ℕ)]'hjL' with
    | expK i a => exact hFA a (h1 i a he)
    | logK i c bb ab =>
      have hi := hidx j' _ (List.getElem?_eq_getElem hjL')
      rw [he] at hi
      simp only [LedgerE.idx] at hi
      rw [LedgerE.a, h2 i c bb ab he, one_mul, hi, symsFQ_getD k J _ (by omega)]
      refine Subfield.subset_closure ⟨⟨k + 1 + j', by omega⟩, ?_, rfl⟩
      intro heq
      apply hne
      exact Fin.ext (by simp at heq; omega)

theorem logCoeff_zeroF' {Lf L : List (LedgerE KJ)} (hD : LedIF Lf L) (hpre : LogPre Lf L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : KJ} (hQ : Q ∈ FA k J Lf) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (j : Fin (L.map (·.a (symsFQ k J))).length)
    (hj : ∃ i c bb ab, L.getD j (.expK 0 0) = .logK i c bb ab) : rr j = 0 :=
  logCoeff_zeroF hD hpre hidx hlen hQ rr (spanQS_cst_some hrr) j hj

/-- F1 over `FA`, per coordinate: a fractional coefficient is not on a log entry. -/
theorem frac_not_logF {Lf L : List (LedgerE KJ)} (hD : LedIF Lf L) (hpre : LogPre Lf L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {Q : KJ} (hQ : Q ∈ FA k J Lf) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    (j : Fin (L.map (·.a (symsFQ k J))).length) (hj : (rr j).den ≠ 1) :
    ∀ i c bb ab, L.getD j (.expK 0 0) ≠ .logK i c bb ab := by
  intro i c bb ab he
  rw [logCoeff_zeroF' hD hpre hidx hlen hQ hrr j ⟨i, c, bb, ab, he⟩] at hj
  exact hj rfl

/-- **A new log symbol is outside the ledger's span** (its index a log entry of `Lf`). -/
theorem sigma_notin_spanF {Lf L : List (LedgerE KJ)} (hD : LedIF Lf L)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlt : L.length < J)
    (hnew : isLogAt Lf L.length = true) :
    FQ.fvar (k + J) ⟨k + 1 + L.length, by omega⟩ ∉
      Submodule.span ℚ {x | x ∈ L.map (·.a (symsFQ k J))} := by
  set v := k + 1 + L.length
  have hsub : ∀ x ∈ L.map (·.a (symsFQ k J)), x ∈ FQ.otherSub (k + J) v := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    obtain ⟨h1, h2⟩ := hD _ (List.getElem_mem hj)
    cases hel : L[j] with
    | expK i a => exact mem_FA.1 (h1 i a hel) L.length hlt hnew
    | logK i c bb ab =>
      have hi := hidx j _ (List.getElem?_eq_getElem hj)
      rw [hel] at hi
      simp only [LedgerE.idx] at hi
      simp only [LedgerE.a]
      rw [h2 i c bb ab hel, one_mul, hi, symsFQ_getD k J _ (by omega)]
      exact Subfield.subset_closure ⟨⟨k + 1 + j, by omega⟩, by simp; omega, rfl⟩
  have key : ∀ x ∈ Submodule.span ℚ {x | x ∈ L.map (·.a (symsFQ k J))}, x ∈ FQ.otherSub (k + J) v := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hsub x hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul q x _ hx => rw [Rat.smul_def]; exact mul_mem (SubfieldClass.ratCast_mem _ q) hx
  exact fun hm => fvar_notMem_otherSub (m := k + J) (v := v) (by omega) (key _ hm)

end FA


section Helpers

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

/-- A constant's derivative has zero tower coordinates (a regular tower). -/
theorem spanQS_D_cst {n : ℕ} {T : TowerK KJ n} (hreg : IsRegularTowerK T) {c : KJ}
    {r : Fin n → ℚ} (h : spanQS T.w (T.D (LvlK.cst n c)) = some r) : r = 0 := by
  have hspec := (spanQS_spec _ _).1 _ h
  rw [Risch.StructureK.D_cst] at hspec
  exact w_QIndep T hreg r 0 (by rw [hspec]; simp [combQK])

/-- A constant's derivative is in the span. -/
theorem spanQS_D_cst_ne {n : ℕ} {T : TowerK KJ n} {c : KJ} :
    spanQS T.w (T.D (LvlK.cst n c)) ≠ none := by
  intro h
  exact (spanQS_spec _ _).2 h 0 (by rw [Risch.StructureK.D_cst]; simp [combQK])

theorem isLogAt_cons_succ (e : LedgerE KJ) (L : List (LedgerE KJ)) (j : ℕ) :
    isLogAt (e :: L) (j + 1) = isLogAt L j := by
  simp [isLogAt]

/-- **`Π bᵢ^{mᵢ}` stays in a subfield** when every log entry's exponent is `0` and every other
entry's `b` is in it. -/
theorem combB_mem {F : Subfield KJ} (σ : List KJ) :
    ∀ (L : List (LedgerE KJ)) (m : List ℤ),
      (∀ j (h : j < L.length), (isLogAt L j = true → m.getD j 0 = 0) ∧
        (isLogAt L j = false → (L[j]'h).b σ ∈ F)) → combB σ L m ∈ F
  | [], _, _ => by simp [combB]
  | _ :: _, [], _ => by simp [combB]
  | e :: L, z :: m, h => by
    have hrest := combB_mem σ L m fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [isLogAt_cons_succ] using this
    have hcomb : combB σ (e :: L) (z :: m) = zpowB (e.b σ) z * combB σ L m := by
      simp [combB, List.zip_cons_cons, List.foldr_cons]
    rw [hcomb]
    refine mul_mem ?_ hrest
    obtain ⟨h1, h2⟩ := h 0 (by simp)
    rw [zpowB_eq]
    cases hl : isLogAt (e :: L) 0
    · exact zpow_mem (by simpa using h2 hl) z
    · have := h1 hl
      simp at this
      rw [this, zpow_zero]; exact one_mem _

/-- The ledger is a prefix of `Lf`: its log entries are `Lf`'s. -/
theorem LogPre.of_prefix {Lf L : List (LedgerE KJ)} (h : L <+: Lf) : LogPre Lf L := by
  intro i hi
  unfold isLogAt at hi ⊢
  obtain ⟨t, rfl⟩ := h
  cases hL : L[i]? with
  | none => rw [hL] at hi; cases hi
  | some e =>
    rw [hL] at hi
    have hlt : i < L.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hL; cases hL
    rw [List.getElem?_append_left hlt, hL]; exact hi

theorem isLogAt_prefix_false {Lf L : List (LedgerE KJ)} (h : L <+: Lf) {i : ℕ} (hi : i < L.length)
    (hl : isLogAt L i = false) : isLogAt Lf i = false := by
  unfold isLogAt at hl ⊢
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left hi]; exact hl

/-- **An integer combination with zero coefficients on log entries is in `FA`.** -/
theorem combB_mem_FA {Lf L : List (LedgerE KJ)} (hpre : L <+: Lf)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    {m : List ℤ} (hm : ∀ j, isLogAt L j = true → m.getD j 0 = 0) :
    combB (symsFQ k J) L m ∈ FA k J Lf := by
  refine combB_mem _ L m fun j hj => ⟨hm j, fun hl => ?_⟩
  cases he : L[j]'hj with
  | logK i c bb ab =>
    unfold isLogAt at hl; rw [List.getElem?_eq_getElem hj, he] at hl; cases hl
  | expK i a =>
    have hi := hidx j _ (List.getElem?_eq_getElem hj)
    rw [he] at hi
    simp only [LedgerE.idx] at hi
    simp only [LedgerE.b]
    rw [hi]
    exact sym_mem_FA (by omega) (isLogAt_prefix_false hpre hj hl)

/-- **The exp constant of an exp argument in `FA`'s image is in `FA`** (regular tower; log
coefficients vanish, shifts vanish on exp steps). -/
theorem expConst_memF {Lf : List (LedgerE KJ)} {sub : List (ExprK KJ)} {s : StC KJ}
    (hI : IInvX (φ := (FA k J Lf).subtype) sub s)
    (hreg : IsRegularTowerK s.T) (hL0 : ExpArgsL0 s.T) {v : LvlK KJ s.n}
    (hv : InI (FA k J Lf).subtype v)
    (hv0 : InL0 v) {r : Fin s.n → ℚ} (hr : spanQS s.T.w (s.T.D v) = some r) {q : KJ}
    (hq : constOfK (v - combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta) = some q) :
    q + s.shK ((List.finRange s.n).map fun j => (r j).num) ∈ FA k J Lf := by
  classical
  have hlog := log_coeffs_zero_of_span s.T hreg hL0 hv0 r ((spanQS_spec _ _).1 _ hr)
  have hcomb : InI (FA k J Lf).subtype
      (combZ (vecOf ((List.finRange s.n).map fun j => (r j).num) s.n) s.T.theta) := by
    unfold combZ combQK
    exact sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem _ _) (theta_inI s.T hI.1 j)
  have hqF := mem_of_inI_cst (sub_mem hv hcomb) hq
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
  rw [hsh, add_zero]; exact hqF

end Helpers


section ApplyX

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Risch.S2.ConstSpan K₀] [Field K]
  [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K] {K₁ : Type} [Field K₁] [DecidableEq K₁]
  [CharZero K₁] {φ : K₁ →+* K}

theorem apply_IInvX {cf : BCfg K₀ K} {e : ExprK K} {sub : List (ExprK K)} (hsub : sub = e.subterms)
    (hexp : ∀ b, ExprK.exp b ∈ sub → noLX b = true)
    (hcst : ∀ c, ExprK.cst c ∈ sub → ∃ c₀, c = φ c₀)
    {sub0 : List (ExprK K₀)} {b b' : BSt K₀ K} {p : ℕ} {a : AnnC K} {L : List (LedgerE K)}
    {a0 : Option (AnnC K₀ × List (LedgerE K₀))} {gen : Option Bool} {ev : List (ℕ × List ℚ × ℕ × ℕ)}
    {epos : List ℕ} {base : List (Piece K × Bool)} (hI : IInvX (φ := φ) sub b.s)
    (h : b.apply cf sub sub0 p a L a0 gen ev epos base = .go b')
    (hgE : ∀ d c q m, a = .genE d c q m → vecOf c b.s.n = 0 ∧ ∃ q₀, q = φ q₀)
    (hgX : ∀ d c q m b0, a = .genE d c q m → sub[p]? = some (.exp b0) → noLX (.exp b0) = false)
    (hrwE : ∀ k m b0, a = .rwE k m → sub[p]? = some (.exp b0) → noLX (.exp b0) = true →
      InI φ (radProdK (vecOf k b.s.n) b.s.T.rad * LvlK.cst b.s.n (combB cf.σ L m))) :
    IInvX (φ := φ) sub b'.s :=
  visit_IInvX hsub hexp hcst hI (apply_fields h).1 hgE hgX hrwE

end ApplyX


section StepVals

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

theorem cst_mem_FA {e₀ : ExprK (FQ k)} (Lf : List (LedgerE KJ)) {c : KJ}
    (h : ExprK.cst c ∈ (e₀.mapC (liftHom k J)).subterms) :
    ∃ c₀ : FA k J Lf, c = (FA k J Lf).subtype c₀ := by
  obtain ⟨c₀, rfl⟩ := cst_mem_mapC (liftHom k J).injective h
  exact ⟨⟨_, lift_mem_FA Lf c₀⟩, rfl⟩

/-- An `x`-free exp argument's value is a constant (`SInv`). -/
theorem xfree_arg_const {e : ExprK KJ} {sub : List (ExprK KJ)} (hsub : sub = e.subterms)
    {s : StC KJ} (hS : SInv (liftHom k J) sub s) {p : ℕ} {c : ExprK KJ}
    (hn : sub[p]? = some (.exp c)) (hX : noLX (.exp c) = true) {v : LvlK KJ s.n}
    (hg : s.get (posOf sub c) = some v) : ∃ c', v = LvlK.cst s.n c' := by
  have hx : xFreeE c = true := by
    simp only [noLX, noXEL, xFreeE, Bool.and_eq_true] at hX; exact hX.1
  exact (SInv.child hsub hS hn (by simp [ExprK.children]) hg).const hx

theorem xfree_r_zero {e : ExprK KJ} {sub : List (ExprK KJ)} (hsub : sub = e.subterms)
    {s : StC KJ} (hS : SInv (liftHom k J) sub s) (hreg : IsRegularTowerK s.T) {p : ℕ}
    {c : ExprK KJ} (hn : sub[p]? = some (.exp c)) (hX : noLX (.exp c) = true) {v : LvlK KJ s.n}
    (hg : s.get (posOf sub c) = some v) {r : Fin s.n → ℚ} (hr : spanQS s.T.w (s.T.D v) = some r) :
    r = 0 := by
  obtain ⟨c', rfl⟩ := xfree_arg_const hsub hS hn hX hg
  exact spanQS_D_cst hreg hr

theorem xfree_not_none {e : ExprK KJ} {sub : List (ExprK KJ)} (hsub : sub = e.subterms)
    {s : StC KJ} (hS : SInv (liftHom k J) sub s) {p : ℕ}
    {c : ExprK KJ} (hn : sub[p]? = some (.exp c)) {v : LvlK KJ s.n}
    (hg : s.get (posOf sub c) = some v) (hr : spanQS s.T.w (s.T.D v) = none) :
    noLX (.exp c) = false := by
  by_contra hX
  simp only [Bool.not_eq_false] at hX
  obtain ⟨c', rfl⟩ := xfree_arg_const hsub hS hn hX hg
  exact spanQS_D_cst_ne hr

theorem vecOf_nums_zero {n : ℕ} {r : Fin n → ℚ} (hr : r = 0) :
    vecOf ((List.finRange n).map fun j => (r j).num) n = 0 := by
  subst hr
  exact vecOf_zero (fun z hz => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz; simp) n

theorem radProdK_vecOf_zero {n : ℕ} {k : List ℤ} (hk : vecOf k n = 0) (ρ : Fin n → LvlK KJ n) :
    radProdK (vecOf k n) ρ = 1 := by
  rw [hk]; simp [radProdK]

/-- **The value of an `x`-free exp rewrite is in `FA`'s image**: the integral coordinates of an
`FA` constant. -/
theorem rw_val_memF {Lf L : List (LedgerE KJ)} {n : ℕ} (ρ : Fin n → LvlK KJ n) (hpre : L <+: Lf)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlen : L.length ≤ J)
    (hD : LedIF Lf L) {Q : KJ} (hQ : Q ∈ FA k J Lf) {rr : Fin (L.map (·.a (symsFQ k J))).length → ℚ}
    (hrr : spanQS (k := 0) (fun j : Fin (L.map (·.a (symsFQ k J))).length =>
      LvlK.cst 0 ((L.map (·.a (symsFQ k J))).get j)) (LvlK.cst 0 Q) = some rr)
    {k' : List ℤ} (hk : vecOf k' n = 0) :
    InI (FA k J Lf).subtype (radProdK (vecOf k' n) ρ * LvlK.cst n
      (combB (symsFQ k J) L ((List.finRange (L.map (·.a (symsFQ k J))).length).map fun j => (rr j).num))) := by
  rw [radProdK_vecOf_zero hk, one_mul]
  refine inI_cstF n (combB_mem_FA hpre hidx hlen fun j hj => ?_)
  have hjL : j < L.length := by
    by_contra hc
    unfold isLogAt at hj; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  have hjL' : j < (L.map (·.a (symsFQ k J))).length := by simpa using hjL
  have h0 := logCoeff_zeroF' hD (LogPre.of_prefix hpre) hidx hlen hQ hrr ⟨j, hjL'⟩ (by
    unfold isLogAt at hj
    rw [List.getElem?_eq_getElem hjL] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL]
    revert hj
    cases L[j] <;> simp)
  rw [List.getD_eq_getElem _ _ (by simpa using hjL')]
  simp only [List.getElem_map, List.getElem_finRange]
  exact (congrArg Rat.num (h0 ▸ rfl : rr _ = rr ⟨j, hjL'⟩)).trans (by rw [h0]; rfl)

/-- **The value of a new exp entry's rewrite is in `FA`'s image.** -/
theorem newE_val_memF {Lf L : List (LedgerE KJ)} {n : ℕ} (ρ : Fin n → LvlK KJ n) {a : KJ}
    (hpre : L ++ [LedgerE.expK L.length a] <+: Lf)
    (hidx : ∀ (i : ℕ) (e : LedgerE KJ), L[i]? = some e → e.idx = i) (hlt : L.length < J)
    {k' : List ℤ} (hk : vecOf k' n = 0) (d : ℤ) :
    InI (FA k J Lf).subtype (radProdK (vecOf k' n) ρ * LvlK.cst n
      (combB (symsFQ k J) (L ++ [LedgerE.expK L.length a])
        (unitV (L ++ [LedgerE.expK L.length a]).length L.length d))) := by
  rw [radProdK_vecOf_zero hk, one_mul]
  have hidx' : ∀ (i : ℕ) (e : LedgerE KJ), (L ++ [LedgerE.expK L.length a])[i]? = some e → e.idx = i := by
    intro i e he
    by_cases hi : i < L.length
    · rw [List.getElem?_append_left hi] at he; exact hidx i e he
    · rw [List.getElem?_append_right (by omega)] at he
      have : i - L.length = 0 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at he; cases he
      rw [this] at he
      simp at he; subst he; simp [LedgerE.idx]; omega
  refine inI_cstF n (combB_mem_FA hpre hidx' (by simp; omega) fun j hj => ?_)
  have hjne : j ≠ L.length := by
    rintro rfl
    unfold isLogAt at hj; simp at hj
  unfold unitV
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hjr : j < (L ++ [LedgerE.expK L.length a]).length
  · rw [List.getElem?_range hjr]; simp [hjne]
  · rw [List.getElem?_eq_none (by simpa using hjr)]; rfl

end StepVals


section StepF

variable {k J : ℕ}

local notation "KJ" => FQ (k + J)

theorem logRw_IInvX {Lf : List (LedgerE KJ)} (rep : FQRep) {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms)
    (hexpX : ∀ b, ExprK.exp b ∈ sub → noLX b = true)
    {b b' : BSt (FQ k) KJ} {p : ℕ} {c : ExprK KJ}
    (hI : IInvX (φ := (FA k J Lf).subtype) sub b.s)
    (h : bstep.logRw (cfFQ rep k J) sub e₀.subterms b p c = .go b') :
    IInvX (φ := (FA k J Lf).subtype) sub b'.s := by
  have hcst := fun c (hc : ExprK.cst c ∈ sub) => cst_mem_FA (e₀ := e₀) Lf (hsub ▸ hc)
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    obtain ⟨N', k', m', hrw⟩ := logConstAnn_rwL ‹logConstAnn _ _ _ _ _ = Except.ok _›
    refine apply_IInvX hsub hexpX hcst hI h ?_ ?_ ?_
    · intro d c' q m ha; rw [hrw] at ha; cases ha
    · intro d c' q m b0 ha; rw [hrw] at ha; cases ha
    · intro k0 m b0 ha; rw [hrw] at ha; cases ha

theorem exp_child_invX {Lf : List (LedgerE KJ)} {e : ExprK KJ} {sub : List (ExprK KJ)}
    (hexpX : ∀ b, ExprK.exp b ∈ sub → noLX b = true) (hsub : sub = e.subterms) {s : StC KJ}
    (hI : IInvX (φ := (FA k J Lf).subtype) sub s) (hL0 : L0Inv sub s) {p : ℕ} {c : ExprK KJ}
    {v : LvlK KJ s.n} (hn : sub[p]? = some (.exp c)) (hg : s.get (posOf sub c) = some v) :
    InI (FA k J Lf).subtype v ∧ InL0 v := by
  have hmexp := List.mem_of_getElem? hn
  have hcm : c ∈ sub := by
    subst hsub
    exact ExprK.child_mem_subterms hmexp (List.mem_singleton_self _)
  have hX := hexpX c hmexp
  have hX1 : noXEL c = true := by simp only [noLX, Bool.and_eq_true] at hX; exact hX.1
  exact ⟨hI.get hg (by rw [getD_posOf hcm]; exact hX), hL0.get hg (by rw [getD_posOf hcm]; exact hX1)⟩

theorem genE_q_memF {Lf : List (LedgerE KJ)} (rep : FQRep) {n : ℕ} {v : LvlK KJ n}
    (hv : InI (FA k J Lf).subtype v) (o : Option (LvlK (FQ k) n)) :
    (o.bind fun v0 => constOfK (v - LvlK.mapF (cfFQ rep k J).ι n v0)).getD 0 ∈ FA k J Lf := by
  cases o with
  | none => exact zero_mem _
  | some v0 =>
    cases hc : constOfK (v - LvlK.mapF (cfFQ rep k J).ι n v0) with
    | none => simp [hc]
    | some q =>
      simp only [Option.bind_some, hc, Option.getD_some]
      have hm : InI (FA k J Lf).subtype (v - LvlK.mapF (cfFQ rep k J).ι n v0) := by
        refine sub_mem hv (inI_of_lift Lf ⟨v0, ?_⟩)
        rw [LvlK.mapRH_coe]; rfl
      exact mem_of_inI_cst hm hc

/-- **Every builder step keeps the widened image invariant** (no log combination, no split
position; exp arguments `noLX`; a regular tower; the ledger reached a prefix of `Lf`). -/
theorem bstep_go_IInvF (rep : FQRep) {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms)
    (hexpX : ∀ b, ExprK.exp b ∈ sub → noLX b = true)
    {rn : BRun KJ} (hlc : rn.lc = []) (hsp : rn.splitAt = [])
    {Lf : List (LedgerE KJ)} {a : ℕ} {b b' : BSt (FQ k) KJ}
    (hreg : IsRegularTowerK b.s.T) (hS : SInv (liftHom k J) sub b.s) (hL0 : L0Inv sub b.s)
    (hD : LedIF Lf b.L) (hJ : LedJ J b.L) (hpre : b'.L <+: Lf)
    (hI : IInvX (φ := (FA k J Lf).subtype) sub b.s)
    (h : bstep (cfFQ rep k J) rn sub e₀.subterms b a = .go b') :
    IInvX (φ := (FA k J Lf).subtype) sub b'.s := by
  have hcst := fun c (hc : ExprK.cst c ∈ sub) => cst_mem_FA (e₀ := e₀) Lf (hsub ▸ hc)
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | exact (‹∀ (b' : BSt (FQ k) KJ), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : KJ) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)
    | exact logRw_IInvX rep hsub hexpX hI h
    | (refine apply_IInvX hsub hexpX hcst hI h ?_ ?_ ?_
       · intro _ _ _ _ ha; cases ha
       · intro _ _ _ _ _ ha; cases ha
       · intro _ _ _ ha; cases ha
       done)
    | skip
  -- the exp generator
  case h_1 =>
    have hn := ‹sub[a]? = some (ExprK.exp _)›
    have hg := ‹b.s.get (posOf sub _) = some _›
    cases h
    have hap := ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›
    have htry := ‹(_ <|> _) = some _›
    have hv := (exp_child_invX hexpX hsub hI hL0 hn hg).1
    have key := apply_IInvX hsub hexpX hcst hI hap ?g1 ?g2 ?g3
    case g1 =>
      intro d c' q m ha
      rcases try_genE htry with ⟨m', hm⟩ | ⟨m', hm⟩ <;> (rw [hm] at ha; cases ha)
      · exact ⟨vecOf_cv_zero hlc _ _ _ _, ⟨_, genE_q_memF rep hv _⟩, rfl⟩
      · exact ⟨vecOf_cv_zero hlc _ _ _ _, 0, by simp⟩
    case g2 =>
      intro d c' q m b0 _ hn'
      rw [hn] at hn'; cases hn'
      exact xfree_not_none hsub hS hn hg ‹spanQS b.s.T.w (b.s.T.D _) = none›
    case g3 =>
      intro k0 m b0 ha
      rcases try_genE htry with ⟨m', hm⟩ | ⟨m', hm⟩ <;> (rw [hm] at ha; cases ha)
    exact key
  -- the exp rewrites
  all_goals
    have hn := ‹sub[a]? = some (ExprK.exp _)›
    have hg := ‹b.s.get (posOf sub _) = some _›
    have hspan := ‹spanQS b.s.T.w (b.s.T.D _) = some _›
    obtain ⟨hv, hv0⟩ := exp_child_invX hexpX hsub hI hL0 hn hg
    have hQ := expConst_memF hI hreg hL0.1 hv hv0 hspan ‹constOfK _ = some _›
    have hL := (apply_fields h).2.2
    refine apply_IInvX hsub hexpX hcst hI h ?_ ?_ ?_
    · intro _ _ _ _ ha; cases ha
    · intro _ _ _ _ _ ha; cases ha
    intro k0 m b0 ha hn' hX
    cases ha
    rw [hn] at hn'; cases hn'
    have hr0 := xfree_r_zero hsub hS hreg hn hX hg hspan
    first
      | exact rw_val_memF _ (hL ▸ hpre) hJ.2 hJ.1 hD hQ ‹spanQS _ (LvlK.cst 0 _) = some _›
          (vecOf_nums_zero hr0)
      | exact newE_val_memF _ (hL ▸ hpre) hJ.2 ‹_ < _› (vecOf_nums_zero hr0) _
theorem logRw_LedIF {Lf : List (LedgerE KJ)} (rep : FQRep) {sub : List (ExprK KJ)}
    {sub0 : List (ExprK (FQ k))} {b b' : BSt (FQ k) KJ} {p : ℕ} {c : ExprK KJ}
    (hD : LedIF Lf b.L) (hv : ∀ v, b.s.get (posOf sub c) = some v → v ≠ 0)
    (h : bstep.logRw (cfFQ rep k J) sub sub0 b p c = .go b') : LedIF Lf b'.L := by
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

/-- **Every builder step keeps the ledger invariant over `FA`.** -/
theorem bstep_go_LedIF (rep : FQRep) {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms)
    (hexpX : ∀ b, ExprK.exp b ∈ sub → noLX b = true)
    {rn : BRun KJ} (hsp : rn.splitAt = [])
    {Lf : List (LedgerE KJ)} {a : ℕ} {b b' : BSt (FQ k) KJ}
    (hreg : IsRegularTowerK b.s.T) (hL0 : L0Inv sub b.s) (hD : LedIF Lf b.L)
    (hI : IInvX (φ := (FA k J Lf).subtype) sub b.s)
    (h : bstep (cfFQ rep k J) rn sub e₀.subterms b a = .go b') : LedIF Lf b'.L := by
  unfold bstep at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (rw [(apply_fields h).2.2]; exact hD)
    | (refine logRw_LedIF rep hD ?_ h
       intro v hv'
       revert hv'
       rw [‹b.s.get (posOf sub _) = some _›]
       intro hv'
       rw [← Option.some.inj hv']
       assumption)
    | exact (‹∀ (b' : BSt (FQ k) KJ), _ = BR.go b' → False› _ h).elim
    | (cases h
       dsimp only
       rw [(apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2]
       exact hD)
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : KJ) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | (simp [hsp] at *; done)
    | skip
  -- a new exp entry
  all_goals
    obtain ⟨hv, hv0⟩ := exp_child_invX hexpX hsub hI hL0 ‹sub[a]? = some (ExprK.exp _)›
      ‹b.s.get (posOf sub _) = some _›
    have hQ := expConst_memF hI hreg hL0.1 hv hv0 ‹spanQS b.s.T.w (b.s.T.D _) = some _›
      ‹constOfK (_ - combZ _ _) = some _›
    rw [(apply_fields h).2.2]
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hD e he
    · simp only [List.mem_singleton] at he
      subst he
      refine ⟨fun _ _ h' => ?_, fun _ _ _ _ h' => by cases h'⟩
      cases h'
      exact div_mem hQ (natCast_mem _ _)

/-- The log rewrite keeps the ledger independent (a new entry is a fresh symbol, a log entry of
`Lf`). -/
theorem logRw_LIndF {Lf : List (LedgerE KJ)} (rep : FQRep) {sub : List (ExprK KJ)}
    {sub0 : List (ExprK (FQ k))} {a : ℕ}
    {b b' : BSt (FQ k) KJ} {c : ExprK KJ}
    (hw : W0.hasW b = false) (hD : LedIF Lf b.L) (hJ : LedJ J b.L) (hpre : b'.L <+: Lf)
    (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (h : bstep.logRw (cfFQ rep k J) sub sub0 b a c = .go b') :
    ListInd (b'.L.map (·.a (symsFQ k J))) := by
  unfold bstep.logRw at h
  dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals
    have hL := (apply_fields h).2.2
    rcases logConstAnn_new hw ‹logConstAnn _ _ _ _ _ = Except.ok _› with ⟨hnew, hs⟩ | ⟨hnew, hlt, κ0, hs⟩
    · first
        | (rw [hL, hs]; exact hAI)
        | (exfalso; simp only [hnew] at *; contradiction)
    · first
        | (have hlog : isLogAt Lf b.L.length = true := by
             have hp := hpre
             rw [hL, hs] at hp
             obtain ⟨t, ht⟩ := hp
             unfold isLogAt
             rw [← ht]; simp
           rw [hL, hs, List.map_append]
           refine hAI.snoc ?_
           simp only [List.map_cons, List.map_nil, LedgerE.a, one_mul]
           rw [symsFQ_getD k J _ hlt]
           exact sigma_notin_spanF hD hJ.2 hlt hlog)
        | (exfalso; simp only [hnew] at *; contradiction)

/-- **Every step of an uncharged pass on the widened scope keeps the ledger independent.** -/
theorem bstep_go_LIndF (rep : FQRep) {e₀ : ExprK (FQ k)} {sub : List (ExprK KJ)}
    (hsub : sub = (e₀.mapC (liftHom k J)).subterms)
    (hexpX : ∀ b, ExprK.exp b ∈ sub → noLX b = true) {rn : BRun KJ} (hc0 : rn.charged = [])
    (hsp : rn.splitAt = []) (hed : ∀ q, lookD rn.ediv q 1 ≠ 0)
    {Lf : List (LedgerE KJ)} {a : ℕ} {b b' : BSt (FQ k) KJ}
    (hreg : IsRegularTowerK b.s.T) (hL0 : L0Inv sub b.s) (hD : LedIF Lf b.L) (hJ : LedJ J b.L)
    (hw : W0.hasW b = false) (hpre : b'.L <+: Lf)
    (hI : IInvX (φ := (FA k J Lf).subtype) sub b.s)
    (hAI : ListInd (b.L.map (·.a (symsFQ k J))))
    (h : bstep (cfFQ rep k J) rn sub e₀.subterms b a = .go b') :
    ListInd (b'.L.map (·.a (symsFQ k J))) := by
  unfold bstep at h
  simp only [hc0, List.contains_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte] at h
  try dsimp only at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  all_goals first
    | (simp [hsp] at *; done)
    | exact (‹∀ (b' : BSt (FQ k) KJ), _ = BR.go b' → False› _ h).elim
    | (rcases try_genE ‹(_ <|> _) = some _› with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
        exact (‹∀ (d : ℕ) (cv : List ℤ) (q : KJ) (m : List ℤ), _ = AnnC.genE d cv q m → False› _ _ _ _ hm).elim)
    | exact logRw_LIndF rep hw hD hJ hpre hAI h
    | (rw [(apply_fields h).2.2]; exact hAI)
    | (cases h
       have hL := (apply_fields ‹BSt.apply _ _ _ _ _ _ _ _ (some true) _ _ _ = BR.go _›).2.2
       dsimp only
       rw [hL]
       exact hAI)
    | (have hL := (apply_fields h).2.2
       rw [hL, List.map_append]
       refine hAI.snoc ?_
       simp only [List.map_cons, List.map_nil, LedgerE.a]
       exact div_notin_span (hed _) (spanQS_cst_none ‹spanQS _ (LvlK.cst 0 _) = none›))
    | (exfalso
       obtain ⟨hv, hv0⟩ := exp_child_invX hexpX hsub hI hL0 ‹sub[a]? = some (ExprK.exp _)›
         ‹b.s.get (posOf sub _) = some _›
       have hQ := expConst_memF hI hreg hL0.1 hv hv0 ‹spanQS b.s.T.w (b.s.T.D _) = some _›
         ‹constOfK _ = some _›
       have hpreL : b.L <+: Lf := by
         have := hpre; rw [(apply_fields h).2.2] at this
         exact (List.prefix_append _ _).trans this
       have hlog := ‹¬(!(List.any _ _)) = true›
       simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true] at hlog
       obtain ⟨j, hj, hjl⟩ := hlog
       have hden := (List.mem_filter.1 hj).2
       have hnl := frac_not_logF hD (LogPre.of_prefix hpreL) hJ.2 hJ.1 hQ
         ‹spanQS _ (LvlK.cst 0 _) = some _› j (by simpa using hden)
       unfold isLogAt at hjl
       split at hjl
       · rename_i e i c bb ab he
         exact hnl i c bb ab (by rw [List.getD_eq_getElem?_getD, he]; rfl)
       · cases hjl)

end StepF

end Risch.S2b
