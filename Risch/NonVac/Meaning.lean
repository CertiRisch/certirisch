import Risch.NonVac.Walk

/-!
# ADR 0030, M2: L1, the meaning of the walk

**L1 (`mwalk_agrees`, signed off).** In every structure that agrees with the checked state, `e`
is defined, and its value is the checked value of its last position.

The proof is the **semantic invariant** `Sem` (ADR 0030 §3, review N-1): after each visit, every
visited position is defined, with value `Val.ev`, in every structure that agrees with the state.
`Agrees` is downward closed along a step (`agrees_set`, `agrees_push`, `agrees_addRoot`), so an
old position keeps its meaning (`ev_liftVal`, `ev_pad`), and the new one is computed from its
children's (`Val.ev` of the value operations, `Risch/NonVac/Ev.lean`).
-/

namespace Risch.NonVac

open Risch Risch.Build

universe u

/-- **The semantic invariant.** Every visited position is defined, with value `Val.ev`, in every
structure that agrees with the state. -/
def Sem (e : Expr) (s : MSt) : Prop :=
  ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
    (φ : Lvl s.n →+* L) (z : List L), Agrees s S X φ z → ∀ q v, s.get q = some v →
      ∃ node, e.subterms[q]? = some node ∧ node.Defined S X ∧ node.eval S X = Val.ev φ z v

theorem Sem.init (e : Expr) : Sem.{u} e MSt.init := by
  intro L _ _ _ S X φ z _ q v h
  simp [MSt.get, MSt.init] at h

/-- The new root's monomial reads `z_m`. -/
theorem mono_unitRoot {L : Type u} [Field L] : ∀ (m : ℕ) (z : List L) (hz : z.length = m + 1),
    mono z (List.replicate m 0 ++ [1]) = z[m]'(by omega)
  | 0, [a], _ => by simp [mono]
  | m + 1, a :: z, hz => by
    have := mono_unitRoot m z (by simpa using hz)
    simp only [mono] at this ⊢
    simp only [List.replicate_succ, List.cons_append, List.zip_cons_cons, List.map_cons,
      List.prod_cons, pow_zero, one_mul, this, List.getElem_cons_succ]

theorem child_mem {e node c : Expr} {q : ℕ} (hq : e.subterms[q]? = some node)
    (hc : c ∈ node.children) : c ∈ e.subterms :=
  Expr.child_mem_subterms (List.mem_of_getElem? hq) hc

section Step

variable {e : Expr} {s : MSt}

/-- A visited child's meaning, read from `Sem`. -/
theorem Sem.child (hsem : Sem.{u} e s) {L : Type u} [Field L] [Differential L] [CharZero L]
    {S : ExpLog L} {X : L} {φ : Lvl s.n →+* L} {z : List L} (hA : Agrees s S X φ z) {b : Expr}
    (hmem : b ∈ e.subterms) {vb : Val s.n} (hb : s.get (posOf e.subterms b) = some vb) :
    b.Defined S X ∧ b.eval S X = Val.ev φ z vb := by
  obtain ⟨node, hnode, hd, hev⟩ := hsem L S X φ z hA _ _ hb
  rw [getElem?_posOf hmem, Option.some.injEq] at hnode
  subst hnode; exact ⟨hd, hev⟩

/-- A `set` step keeps the invariant, given the new position's meaning. -/
theorem Sem.set_case (hsem : Sem.{u} e s) {p : ℕ} {v : Val s.n}
    (hnew : ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
      (φ : Lvl s.n →+* L) (z : List L), Agrees s S X φ z →
        ∃ node, e.subterms[p]? = some node ∧ node.Defined S X ∧ node.eval S X = Val.ev φ z v) :
    Sem.{u} e (s.set p v) := by
  show ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
    (φ : Lvl s.n →+* L) (z : List L), Agrees (s.set p v) S X φ z → ∀ q (w : Val s.n),
      (s.set p v).get q = some w →
      ∃ node, e.subterms[q]? = some node ∧ node.Defined S X ∧ node.eval S X = Val.ev φ z w
  intro L _ _ _ S X φ z hA q w hq
  rcases get_set_cases hq with hq | ⟨-, rfl, hw⟩
  · exact hsem L S X φ z (agrees_set hA) q w hq
  · subst hw; exact hnew L S X φ z (agrees_set hA)

/-- A `push` step keeps the invariant, given the new position's meaning. -/
theorem Sem.push_case (hsem : Sem.{u} e s) (hwf : WF e.subterms s) {st : Step s.n} {p : ℕ}
    (hnew : ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
      (φ : Lvl (s.n + 1) →+* L) (z : List L), Agrees (s.push st p) S X φ z →
        ∃ node, e.subterms[p]? = some node ∧ node.Defined S X ∧
          node.eval S X = Val.ev φ z (Val.const s.m (Lvl.t s.n))) :
    Sem.{u} e (s.push st p) := by
  show ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
    (φ : Lvl (s.n + 1) →+* L) (z : List L), Agrees (s.push st p) S X φ z →
      ∀ q (w : Val (s.n + 1)), (s.push st p).get q = some w →
      ∃ node, e.subterms[q]? = some node ∧ node.Defined S X ∧ node.eval S X = Val.ev φ z w
  intro L _ _ _ S X φ z hA q w hq
  rcases get_push_cases hq with ⟨a, ha, rfl⟩ | ⟨-, rfl, hw⟩
  · obtain ⟨node, hnode, hd, hev⟩ := hsem L S X _ z (agrees_push hwf hA) q a ha
    exact ⟨node, hnode, hd, by rw [hev, ev_liftVal]⟩
  · subst hw; exact hnew L S X φ z hA

/-- An `addRoot` step keeps the invariant, given the new position's meaning. -/
theorem Sem.addRoot_case (hsem : Sem.{u} e s) (hwf : WF e.subterms s) {N : ℕ} {k : List ℤ}
    {g : Lvl s.n} {p : ℕ}
    (hnew : ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
      (φ : Lvl s.n →+* L) (z : List L), Agrees (s.addRoot N k g p) S X φ z →
        ∃ node, e.subterms[p]? = some node ∧ node.Defined S X ∧
          node.eval S X = Val.ev φ z [(List.replicate s.m 0 ++ [1], 1)]) :
    Sem.{u} e (s.addRoot N k g p) := by
  show ∀ (L : Type u) [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
    (φ : Lvl s.n →+* L) (z : List L), Agrees (s.addRoot N k g p) S X φ z →
      ∀ q (w : Val s.n), (s.addRoot N k g p).get q = some w →
      ∃ node, e.subterms[q]? = some node ∧ node.Defined S X ∧ node.eval S X = Val.ev φ z w
  intro L _ _ _ S X φ z hA q w hq
  rcases get_addRoot_cases hq with ⟨a, ha, rfl⟩ | ⟨-, rfl, hw⟩
  · obtain ⟨node, hnode, hd, hev⟩ := hsem L S X φ _ (agrees_addRoot hwf hA) q a ha
    exact ⟨node, hnode, hd, by rw [hev, pad, ev_pad φ z (hwf.len q a ha)]⟩
  · subst hw; exact hnew L S X φ z hA

/-- **The invariant is kept by every visit.** -/
theorem Sem.step {p : ℕ} {s' : MSt} (hv : MVisited e.subterms s p s')
    (hwf : WF e.subterms s) (hsem : Sem.{u} e s) : Sem.{u} e s' := by
  cases hv with
  | x h =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ⟨_, h, trivial, ?_⟩
    rw [ev_const]; exact hA.x.symm
  | rat r h =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ⟨_, h, trivial, ?_⟩
    rw [ev_const, map_ratCast]; rfl
  | add b c vb vc h hb hc =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    obtain ⟨dc, ec⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hc
    refine ⟨_, h, ⟨db, dc⟩, ?_⟩
    rw [ev_add]; show b.eval S X + c.eval S X = _; rw [eb, ec]
  | mul b c vb vc h hb hc =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    have hz : z.length = s.m := hA.len
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    obtain ⟨dc, ec⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hc
    refine ⟨_, h, ⟨db, dc⟩, ?_⟩
    rw [ev_mul φ (by rw [hwf.relsLen, hz]) (rel_of_agrees hwf hA)
      (hz ▸ hwf.len _ _ hb) (hz ▸ hwf.len _ _ hc)]
    show b.eval S X * c.eval S X = _; rw [eb, ec]
  | neg b vb h hb =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    refine ⟨_, h, db, ?_⟩
    rw [ev_neg]; show - b.eval S X = _; rw [eb]
  | inv b vb w' h hb hlen hmul =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    have hz : z.length = s.m := hA.len
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    have h1 : Val.ev φ z vb * Val.ev φ z w' = 1 := by
      rw [← ev_mul φ (by rw [hwf.relsLen, hz]) (rel_of_agrees hwf hA)
        (hz ▸ hwf.len _ _ hb) (hz ▸ len_of_all hlen), hmul, ev_one]
    refine ⟨_, h, ⟨db, ?_⟩, ?_⟩
    · rw [eb]; exact left_ne_zero_of_mul_eq_one h1
    · show (b.eval S X)⁻¹ = _; rw [eb]; exact inv_eq_of_mul_eq_one_right h1
  | zpowNN b k vb h hb hk =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    have hz : z.length = s.m := hA.len
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    refine ⟨_, h, ⟨db, fun hk' => absurd hk' (not_lt.mpr hk)⟩, ?_⟩
    rw [← hz, ev_pow φ (by rw [hwf.relsLen, hz]) (rel_of_agrees hwf hA)
      (hz ▸ hwf.len _ _ hb)]
    show b.eval S X ^ k = _
    rw [eb, ← zpow_natCast, Int.toNat_of_nonneg hk]
  | zpowNeg b k vb w' h hb hk hlen hmul =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    have hz : z.length = s.m := hA.len
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    have h1 : Val.ev φ z vb * Val.ev φ z w' = 1 := by
      rw [← ev_mul φ (by rw [hwf.relsLen, hz]) (rel_of_agrees hwf hA)
        (hz ▸ hwf.len _ _ hb) (hz ▸ len_of_all hlen), hmul, ev_one]
    refine ⟨_, h, ⟨db, fun _ => by rw [eb]; exact left_ne_zero_of_mul_eq_one h1⟩, ?_⟩
    rw [← hz, ev_pow φ (by rw [hwf.relsLen, hz]) (rel_of_agrees hwf hA)
      (hz ▸ len_of_all hlen)]
    show b.eval S X ^ k = _
    rw [eb, ← inv_eq_of_mul_eq_one_right h1, inv_pow]
    have hk' : k = -(k.natAbs : ℤ) := by omega
    conv_lhs => rw [hk', zpow_neg, zpow_natCast]
  | expRw b vb c k h hb hp hk hc =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    rw [ev_pure φ z hp, hc] at eb
    obtain ⟨hA1, hE⟩ := hA.expA (vecOf k s.n)
    refine ⟨_, h, ⟨db, by rw [eb]; exact hA1⟩, ?_⟩
    rw [ev_const]; show S.E (b.eval S X) = _; rw [eb, hE]
  | logRw b vb c k h hb hp hk hc =>
    refine hsem.set_case fun L _ _ _ S X φ z hA => ?_
    obtain ⟨db, eb⟩ := hsem.child hA (child_mem h (by simp [Expr.children])) hb
    rw [ev_pure φ z hp, hc] at eb
    obtain ⟨hP1, hL⟩ := hA.logP (vecOf k s.n)
    refine ⟨_, h, ⟨db, by rw [eb]; exact hP1⟩, ?_⟩
    rw [ev_const]; show S.Lg (b.eval S X) = _; rw [eb, hL]
  | expGen b vb c h hb hp =>
    refine hsem.push_case hwf fun L _ _ _ S X φ z hA => ?_
    obtain ⟨db, eb⟩ := hsem.child (agrees_push hwf hA) (child_mem h (by simp [Expr.children])) hb
    rw [ev_pure _ z hp] at eb
    obtain ⟨hA1, hE⟩ := hA.expA (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ)
    have e1 : combZ (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp c)).theta =
        Lvl.up c := by
      rw [combZ_eq_zcomb, zcomb_unit]; simp [Tower.theta]
    have e2 : radProd (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp c)).rad =
        Lvl.t s.n := by
      rw [radProd_eq_zprod, zprod_unit]; simp [Tower.rad]
    change φ (combZ (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp c)).theta) ∈ S.A at hA1
    change S.E (φ (combZ (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp c)).theta)) =
      φ (radProd (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp c)).rad) at hE
    rw [e1] at hA1 hE; rw [e2] at hE
    refine ⟨_, h, ⟨db, by rw [eb]; exact hA1⟩, ?_⟩
    rw [ev_const]; show S.E (b.eval S X) = _; rw [eb]; exact hE
  | logGen b vb c h0 h hb hp =>
    refine hsem.push_case hwf fun L _ _ _ S X φ z hA => ?_
    obtain ⟨db, eb⟩ := hsem.child (agrees_push hwf hA) (child_mem h (by simp [Expr.children])) hb
    rw [ev_pure _ z hp] at eb
    obtain ⟨hP1, hL⟩ := hA.logP (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ)
    have e1 : combZ (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log c h0)).theta =
        Lvl.t s.n := by
      rw [combZ_eq_zcomb, zcomb_unit]; simp [Tower.theta]
    have e2 : radProd (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log c h0)).rad =
        Lvl.up c := by
      rw [radProd_eq_zprod, zprod_unit]; simp [Tower.rad]
    change φ (radProd (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log c h0)).rad) ∈ S.P at hP1
    change S.Lg (φ (radProd (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log c h0)).rad)) =
      φ (combZ (Fin.snoc 0 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log c h0)).theta) at hL
    rw [e2] at hP1 hL; rw [e1] at hL
    refine ⟨_, h, ⟨db, by rw [eb]; exact hP1⟩, ?_⟩
    rw [ev_const]; show S.Lg (b.eval S X) = _; rw [eb]; exact hL
  | root b vb c N k h hb hp hN hk hc =>
    refine hsem.addRoot_case hwf fun L _ _ _ S X φ z hA => ?_
    have hz : z.length = s.m + 1 := by have := hA.len; simpa [MSt.addRoot] using this
    obtain ⟨db, eb⟩ := hsem.child (agrees_addRoot hwf hA)
      (child_mem h (by simp [Expr.children])) hb
    rw [ev_pure φ _ hp] at eb
    have hi : s.m < (s.addRoot N k (radProd (vecOf k s.n) s.T.rad) p).roots.length := by
      simp [MSt.addRoot, hwf.rootsLen]
    obtain ⟨hA1, hzm⟩ := hA.root s.m hi
    have er : (s.addRoot N k (radProd (vecOf k s.n) s.T.rad) p).roots[s.m] = (N, k) := by
      simp only [MSt.addRoot]
      rw [List.getElem_append_right (by rw [hwf.rootsLen])]; simp [hwf.rootsLen]
    simp only [er] at hA1 hzm
    change φ (combZ (vecOf k s.n) s.T.theta) / (N : L) ∈ S.A at hA1
    change z[s.m]? = some (S.E (φ (combZ (vecOf k s.n) s.T.theta) / (N : L))) at hzm
    have hNL : (N : L) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hφc : φ c = φ (combZ (vecOf k s.n) s.T.theta) / (N : L) := by
      rw [← hc, map_mul, map_natCast]; field_simp
    rw [← hφc] at hA1 hzm
    refine ⟨_, h, ⟨db, by rw [eb]; exact hA1⟩, ?_⟩
    rw [ev_cons, ev_nil, add_zero, term, map_one, one_mul, mono_unitRoot s.m z hz]
    show S.E (b.eval S X) = _
    rw [eb]
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hzm
    exact hzm.symm

end Step

/-- A duplicate-free list of naturals below `N`, of length `N`, contains every `i < N`. -/
theorem mem_of_nodup_range {l : List ℕ} {N : ℕ} (hl : l.Nodup) (hr : ∀ x ∈ l, x < N)
    (hlen : l.length = N) {i : ℕ} (hi : i < N) : i ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range N := fun x hx => by
    rw [List.mem_toFinset] at hx; simpa using hr x hx
  have hcard : (Finset.range N).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hl, hlen]
  have := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← List.mem_toFinset, this]; simpa using hi

/-- **L1 (the walk's meaning; signed off, ADR 0030 Appendix A).** In every structure that agrees
with the checked state, `e` is defined, and its value is the checked value of its last
position. -/
theorem mwalk_agrees {e : Expr} {c : MCert} {s : MSt} (h : modelCheckE e c = .ok s)
    {L : Type u} [Field L] [Differential L] [CharZero L] (S : ExpLog L) (X : L)
    (φ : Lvl s.n →+* L) (z : List L) (hA : Agrees s S X φ z) :
    e.Defined S X ∧ e.eval S X = Val.ev φ z ((s.get (e.subterms.length - 1)).getD []) := by
  unfold modelCheckE at h
  cases hw : mwalk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s₀ =>
    simp only [hw, bind, Except.bind] at h
    split_ifs at h with hlen hreg
    all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst s₀
      obtain ⟨hwf, hsem⟩ : WF e.subterms s ∧ Sem.{u} e s :=
        mwalk_induction (fun s => WF e.subterms s ∧ Sem.{u} e s)
          (fun s p s' hn hv h => ⟨h.1.step hn hv, Sem.step hv h.1 h.2⟩)
          c.visit MSt.init s ⟨WF.init _, Sem.init e⟩ hw
      have hpos : 0 < e.subterms.length :=
        List.length_pos_of_mem (Expr.mem_subterms.mpr (Expr.mem_allSub_self e))
      have hmem : e.subterms.length - 1 ∈ s.val.map Prod.fst :=
        mem_of_nodup_range hwf.nodup hwf.range (by simpa using hlen) (by omega)
      cases hg : s.get (e.subterms.length - 1) with
      | none => exact absurd hmem ((get_none_iff s _).mp hg)
      | some v =>
        obtain ⟨node, hnode, hd, hev⟩ := hsem L S X φ z hA _ v hg
        rw [Expr.getElem?_subterms_last, Option.some.injEq] at hnode
        subst hnode
        exact ⟨hd, by simpa using hev⟩

end Risch.NonVac
