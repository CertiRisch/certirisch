import Risch.NonVac.Ev

/-!
# ADR 0030, M2: the walk of the model checker

* `MVisited`: the successful outcomes of `mvisit`, one per checker branch; `mvisit_ok`.
* `mwalk_induction`: a property kept by every successful visit holds at the end.
-/

namespace Risch.NonVac

open Risch Risch.Build

/-- The successful outcomes of `mvisit` at position `p`, one per checker branch. -/
inductive MVisited (sub : List Expr) (s : MSt) (p : ℕ) : MSt → Prop
  | x : sub[p]? = some .x → MVisited sub s p (s.set p (Val.const s.m (Lvl.x s.n)))
  | rat (q : ℚ) : sub[p]? = some (.rat q) → MVisited sub s p (s.set p (Val.const s.m (q : Lvl s.n)))
  | add (b c : Expr) (vb vc : Val s.n) : sub[p]? = some (.add b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      MVisited sub s p (s.set p (Val.add vb vc))
  | mul (b c : Expr) (vb vc : Val s.n) : sub[p]? = some (.mul b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      MVisited sub s p (s.set p (Val.mul s.rels vb vc))
  | neg (b : Expr) (vb : Val s.n) : sub[p]? = some (.neg b) → s.get (posOf sub b) = some vb →
      MVisited sub s p (s.set p (Val.neg vb))
  | inv (b : Expr) (vb w : Val s.n) : sub[p]? = some (.inv b) → s.get (posOf sub b) = some vb →
      (w.all fun t => t.1.length = s.m) = true → Val.mul s.rels vb w = Val.one s.m →
      MVisited sub s p (s.set p w)
  | zpowNN (b : Expr) (k : ℤ) (vb : Val s.n) : sub[p]? = some (.zpow b k) →
      s.get (posOf sub b) = some vb → 0 ≤ k →
      MVisited sub s p (s.set p (Val.pow s.rels s.m vb k.toNat))
  | zpowNeg (b : Expr) (k : ℤ) (vb w : Val s.n) : sub[p]? = some (.zpow b k) →
      s.get (posOf sub b) = some vb → ¬ 0 ≤ k →
      (w.all fun t => t.1.length = s.m) = true → Val.mul s.rels vb w = Val.one s.m →
      MVisited sub s p (s.set p (Val.pow s.rels s.m w k.natAbs))
  | expGen (b : Expr) (vb : Val s.n) (c : Lvl s.n) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → vb.pure? = some c → MVisited sub s p (s.push (.exp c) p)
  | logGen (b : Expr) (vb : Val s.n) (c : Lvl s.n) (h : c ≠ 0) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → vb.pure? = some c → MVisited sub s p (s.push (.log c h) p)
  | expRw (b : Expr) (vb : Val s.n) (c : Lvl s.n) (k : List ℤ) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → vb.pure? = some c → k.length = s.n →
      c = combZ (vecOf k s.n) s.T.theta →
      MVisited sub s p (s.set p (Val.const s.m (radProd (vecOf k s.n) s.T.rad)))
  | logRw (b : Expr) (vb : Val s.n) (c : Lvl s.n) (k : List ℤ) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → vb.pure? = some c → k.length = s.n →
      c = radProd (vecOf k s.n) s.T.rad →
      MVisited sub s p (s.set p (Val.const s.m (combZ (vecOf k s.n) s.T.theta)))
  | root (b : Expr) (vb : Val s.n) (c : Lvl s.n) (N : ℕ) (k : List ℤ) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → vb.pure? = some c → 2 ≤ N → k.length = s.n →
      (N : Lvl s.n) * c = combZ (vecOf k s.n) s.T.theta →
      MVisited sub s p (s.addRoot N k (radProd (vecOf k s.n) s.T.rad) p)
  | rootOf (b : Expr) (vb : Val s.n) (c : Lvl s.n) (i : ℕ) (m : ℤ) (k : List ℤ) (r : ℕ × List ℤ)
      (rel : RootRel s.n) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → vb.pure? = some c → s.roots[i]? = some r →
      s.rels[i]? = some rel → k.length = s.n →
      (r.1 : Lvl s.n) * (c - combZ (vecOf k s.n) s.T.theta) =
        (m : Lvl s.n) * combZ (vecOf r.2 s.n) s.T.theta →
      MVisited sub s p (s.set p (Val.norm [((List.replicate s.m 0).set i (m % (r.1 : ℤ)).toNat,
        radProd (vecOf k s.n) s.T.rad * rel.g ^ (m / (r.1 : ℤ)))]))

set_option linter.unusedSimpArgs false in
/-- **A successful visit** is one of the checker's branches, at an unvisited position. -/
theorem mvisit_ok {sub : List Expr} {s s' : MSt} {p : ℕ} {a : MAnn}
    (h : mvisit sub s p a = .ok s') : s.get p = none ∧ MVisited sub s p s' := by
  unfold mvisit at h
  by_cases hv : (s.get p).isSome
  · simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hv, Bool.false_eq_true, ite_false] at h
    refine ⟨Option.not_isSome_iff_eq_none.mp hv, ?_⟩
    cases hn : sub[p]? with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
    | some node =>
      simp only [hn] at h
      cases node <;> cases a
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case x.plain => cases h; exact .x hn
      case rat.plain q => cases h; exact .rat q hn
      case add.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .add b c _ _ hn hb hc
      case mul.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .mul b c _ _ hn hb hc
      case neg.plain b =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .neg b _ hn hb
      case inv.plain b =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hw : Val.invCand s.rels s.m vb <;> simp [hw, bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw] at h
        rename_i w
        split_ifs at h with h1 h2
        cases h; exact .inv b vb w hn hb (by simpa using h1) h2
      case zpow.plain b k =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        split_ifs at h with hk
        · cases h; exact .zpowNN b k vb hn hb hk
        · cases hw : Val.invCand s.rels s.m vb <;> simp [hw, bind, Except.bind, pure,
            Except.pure, throw, throwThe, MonadExceptOf.throw] at h
          rename_i w
          split_ifs at h with h1 h2
          cases h; exact .zpowNeg b k vb w hn hb hk (by simpa using h1) h2
      case exp.gen b =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        cases h; exact .expGen b vb _ hn hb hp
      case log.gen b =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i c
        split_ifs at h with h0
        cases h; exact .logGen b vb c h0 hn hb hp
      case exp.rw b k =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i c
        split_ifs at h with h1 h2
        cases h; exact .expRw b vb c k hn hb hp (by simpa using h1) (by simpa using h2)
      case log.rw b k =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i c
        split_ifs at h with h1 h2
        cases h; exact .logRw b vb c k hn hb hp (by simpa using h1) (by simpa using h2)
      case exp.root b N k =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i c
        split_ifs at h with h1 h2 h3
        cases h; exact .root b vb c N k hn hb hp (by omega) (by simpa using h2) (by simpa using h3)
      case exp.rootOf b i m k =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i c
        cases hr : s.roots[i]? <;> simp [hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i r
        cases hl : s.rels[i]? <;> simp [hl, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        rename_i rel
        split_ifs at h with h1 h2
        cases h; exact .rootOf b vb c i m k r rel hn hb hp hr hl (by simpa using h1) (by simpa using h2)

set_option linter.unusedSimpArgs false in
/-- **`rootOf`'s lookup (ADR 0030 F7, review L-3).** A `rootOf i m k` visit the checker accepts
cites an existing root: `mvisit`'s lookups `s.roots[i]?` and `s.rels[i]?` refuse a missing index. -/
theorem mvisit_rootOf_lookup {sub : List Expr} {s s' : MSt} {p i : ℕ} {m : ℤ} {k : List ℤ}
    (h : mvisit sub s p (.rootOf i m k) = .ok s') :
    i < s.roots.length ∧ i < s.rels.length := by
  unfold mvisit at h
  by_cases hv : (s.get p).isSome
  · simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hv, Bool.false_eq_true, ite_false] at h
    cases hn : sub[p]? with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
    | some node =>
      simp only [hn] at h
      cases node
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      case exp b =>
        cases hb : s.get (posOf sub b) <;> simp [hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
        rename_i vb
        cases hp : vb.pure? <;> simp [hp, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        cases hr : s.roots[i]? <;> simp [hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        cases hl : s.rels[i]? <;> simp [hl, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at h
        exact ⟨(List.getElem?_eq_some_iff.mp hr).1, (List.getElem?_eq_some_iff.mp hl).1⟩

/-- **Induction along the walk.** -/
theorem mwalk_induction {sub : List Expr} (Q : MSt → Prop)
    (hstep : ∀ s p s', s.get p = none → MVisited sub s p s' → Q s → Q s') :
    ∀ (vs : List (ℕ × MAnn)) (s₀ s : MSt), Q s₀ →
      vs.foldlM (fun s pa => mvisit sub s pa.1 pa.2) s₀ = .ok s → Q s
  | [], s₀, s, h0, h => by
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h; exact h0
  | pa :: vs, s₀, s, h0, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases h1 : mvisit sub s₀ pa.1 pa.2 with
    | error m => rw [h1] at h; cases h
    | ok s₁ =>
      rw [h1] at h
      obtain ⟨hn, hv⟩ := mvisit_ok h1
      exact mwalk_induction Q hstep vs s₁ s (hstep _ _ _ hn hv h0) h

/-! ## Looking up values -/

theorem find_map_append {α β : Type} (l : List (ℕ × α)) (f : α → β) (p q : ℕ) (b : β) :
    ((l.map fun pv => (pv.1, f pv.2)) ++ [(p, b)]).find? (·.1 = q) =
      match l.find? (·.1 = q) with
      | some pv => some (pv.1, f pv.2)
      | none => if p = q then some (p, b) else none := by
  induction l with
  | nil => by_cases h : p = q <;> simp [h]
  | cons a l ih =>
    by_cases h : a.1 = q
    · simp [h]
    · simp [h, ih]

/-- What a lookup sees after a visit appends `(p, b)` and maps the old values by `f`. -/
theorem get_after {α β : Type} (l : List (ℕ × α)) (f : α → β) (p q : ℕ) (b : β) (w : β)
    (h : (((l.map fun pv => (pv.1, f pv.2)) ++ [(p, b)]).find? (·.1 = q)).map (·.2) = some w) :
    (∃ a, (l.find? (·.1 = q)).map (·.2) = some a ∧ w = f a) ∨
      ((l.find? (·.1 = q)) = none ∧ q = p ∧ w = b) := by
  rw [find_map_append] at h
  cases hf : l.find? (·.1 = q) with
  | some pv =>
    rw [hf] at h; simp at h
    exact Or.inl ⟨pv.2, by simp, h.symm⟩
  | none =>
    rw [hf] at h
    by_cases hpq : p = q
    · simp [hpq] at h; exact Or.inr ⟨rfl, hpq.symm, h.symm⟩
    · simp [hpq] at h

theorem get_after_old {α β : Type} (l : List (ℕ × α)) (f : α → β) (p q : ℕ) (b : β) {a : α}
    (h : (l.find? (·.1 = q)).map (·.2) = some a) :
    (((l.map fun pv => (pv.1, f pv.2)) ++ [(p, b)]).find? (·.1 = q)).map (·.2) = some (f a) := by
  rw [find_map_append]
  cases hf : l.find? (·.1 = q) with
  | some pv => rw [hf] at h; simp at h; simp [h]
  | none => rw [hf] at h; simp at h

theorem get_after_new {α β : Type} (l : List (ℕ × α)) (f : α → β) (p : ℕ) (b : β)
    (h : (l.find? (·.1 = p)) = none) :
    (((l.map fun pv => (pv.1, f pv.2)) ++ [(p, b)]).find? (·.1 = p)).map (·.2) = some b := by
  rw [find_map_append, h]; simp

/-! The three kinds of step, as maps of the value list. -/

theorem set_val (s : MSt) (p : ℕ) (v : Val s.n) :
    (s.set p v).val = (s.val.map fun pv => (pv.1, id pv.2)) ++ [(p, v)] := by
  simp [MSt.set]

theorem get_def (s : MSt) (q : ℕ) : s.get q = (s.val.find? (·.1 = q)).map (·.2) := rfl

/-! ## Vectors of exponents across levels -/

theorem vecOf_succ (k : List ℤ) (n : ℕ) (hk : k.length ≤ n) :
    vecOf k (n + 1) = (Fin.snoc (vecOf k n) 0 : Fin (n + 1) → ℤ) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [vecOf, Fin.snoc_last, Fin.val_last]
    exact List.getD_eq_default _ _ hk
  · simp [vecOf, Fin.snoc_castSucc]

theorem up_combZ_vecOf {n : ℕ} (T : Tower n) (st : Step n) (k : List ℤ) (hk : k.length ≤ n) :
    Lvl.up (combZ (vecOf k n) T.theta) = combZ (vecOf k (n + 1)) (T.snoc st).theta := by
  rw [combZ_eq_zcomb, combZ_eq_zcomb, up_zcomb T st, vecOf_succ k n hk]

theorem up_radProd_vecOf {n : ℕ} (T : Tower n) (st : Step n) (k : List ℤ) (hk : k.length ≤ n) :
    Lvl.up (radProd (vecOf k n) T.rad) = radProd (vecOf k (n + 1)) (T.snoc st).rad := by
  rw [radProd_eq_zprod, radProd_eq_zprod, up_zprod T st, vecOf_succ k n hk]

/-! ## Well-formedness (syntactic) -/

/-- The checker's bookkeeping: the relations match the witnessed roots (`g = ∏ρᵏ` at the current
level, `N ≥ 2`, `k` no longer than the level), every value's exponent lists have length `m`, and
the visited positions are distinct and in range. -/
structure WF (sub : List Expr) (s : MSt) : Prop where
  relsLen : s.rels.length = s.m
  rootsLen : s.roots.length = s.m
  rel : ∀ i (h1 : i < s.rels.length) (h2 : i < s.roots.length),
    (s.rels[i]).N = (s.roots[i]).1 ∧ 2 ≤ (s.roots[i]).1 ∧ (s.roots[i]).2.length ≤ s.n ∧
    (s.rels[i]).g = radProd (vecOf (s.roots[i]).2 s.n) s.T.rad
  len : ∀ q v, s.get q = some v → Len s.m v
  nodup : (s.val.map Prod.fst).Nodup
  range : ∀ q ∈ s.val.map Prod.fst, q < sub.length

theorem WF.init (sub : List Expr) : WF sub MSt.init where
  relsLen := rfl
  rootsLen := rfl
  rel := fun i h1 _ => absurd h1 (by simp [MSt.init])
  len := fun q v h => by simp [MSt.get, MSt.init] at h
  nodup := by simp [MSt.init]
  range := by simp [MSt.init]

theorem get_none_iff (s : MSt) (p : ℕ) : s.get p = none ↔ p ∉ s.val.map Prod.fst := by
  simp only [MSt.get, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    List.mem_map]
  constructor
  · rintro h ⟨⟨a, b⟩, hab, rfl⟩; exact h _ hab rfl
  · intro h x hx hxp; exact h ⟨x, hx, hxp⟩

/-- Keys after a step: the old ones and `p`. -/
theorem keys_after {α β : Type} (l : List (ℕ × α)) (f : α → β) (p : ℕ) (b : β) :
    ((l.map fun pv => (pv.1, f pv.2)) ++ [(p, b)]).map Prod.fst = l.map Prod.fst ++ [p] := by
  simp [Function.comp_def]

theorem keys_nodup_after {l : List ℕ} {p : ℕ} (hl : l.Nodup) (hp : p ∉ l) : (l ++ [p]).Nodup :=
  by
    rw [List.nodup_append]; refine ⟨hl, by simp, ?_⟩
    intro a ha b hb hab; simp at hb; subst hb; subst hab; exact hp ha

/-- `Len` along `addRoot`'s padding. -/
theorem len_pad {n m : ℕ} {v : Val n} (hv : Len m v) :
    Len (m + 1) (v.map fun t => (t.1 ++ [0], t.2)) := by
  intro t ht; simp only [List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht; simp [hv u hu]

theorem len_liftVal {n m : ℕ} {v : Val n} (hv : Len m v) : Len m (MSt.liftVal v) := by
  intro t ht; simp only [MSt.liftVal, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht; exact hv u hu

theorem len_of_all {n m : ℕ} {w : Val n} (h : (w.all fun t => t.1.length = m) = true) : Len m w :=
  fun t ht => by simpa using List.all_eq_true.mp h t ht

/-! ## Agreement downward along a step -/

section Agree

universe u

variable {L : Type u} [Field L] [Differential L]

theorem agrees_set {s : MSt} {p : ℕ} {v : Val s.n} {S : ExpLog L} {X : L} {φ : Lvl s.n →+* L}
    {z : List L} (h : Agrees (s.set p v) S X φ z) : Agrees s S X φ z :=
  ⟨h.x, h.expA, h.logP, h.len, h.root⟩

theorem agrees_push {sub : List Expr} {s : MSt} (hwf : WF sub s) {st : Step s.n} {p : ℕ}
    {S : ExpLog L} {X : L} {φ : Lvl (s.n + 1) →+* L} {z : List L}
    (h : Agrees (s.push st p) S X φ z) : Agrees s S X (φ.comp Lvl.up) z where
  x := h.x
  expA := fun k => by
    obtain ⟨h1, h2⟩ := h.expA (Fin.snoc k 0)
    have e1 : Lvl.up (combZ k s.T.theta) = combZ (Fin.snoc k 0) (s.T.snoc st).theta := by
      rw [combZ_eq_zcomb, combZ_eq_zcomb, up_zcomb]
    have e2 : Lvl.up (radProd k s.T.rad) = radProd (Fin.snoc k 0) (s.T.snoc st).rad := by
      rw [radProd_eq_zprod, radProd_eq_zprod, up_zprod]
    refine ⟨?_, ?_⟩
    · show φ (Lvl.up (combZ k s.T.theta)) ∈ S.A
      rw [e1]; exact h1
    · show S.E (φ (Lvl.up (combZ k s.T.theta))) = φ (Lvl.up (radProd k s.T.rad))
      rw [e1, e2]; exact h2
  logP := fun k => by
    obtain ⟨h1, h2⟩ := h.logP (Fin.snoc k 0)
    have e1 : Lvl.up (combZ k s.T.theta) = combZ (Fin.snoc k 0) (s.T.snoc st).theta := by
      rw [combZ_eq_zcomb, combZ_eq_zcomb, up_zcomb]
    have e2 : Lvl.up (radProd k s.T.rad) = radProd (Fin.snoc k 0) (s.T.snoc st).rad := by
      rw [radProd_eq_zprod, radProd_eq_zprod, up_zprod]
    refine ⟨?_, ?_⟩
    · show φ (Lvl.up (radProd k s.T.rad)) ∈ S.P
      rw [e2]; exact h1
    · show S.Lg (φ (Lvl.up (radProd k s.T.rad))) = φ (Lvl.up (combZ k s.T.theta))
      rw [e1, e2]; exact h2
  len := h.len
  root := fun i hi => by
    have hk := (hwf.rel i (by rw [hwf.relsLen, ← hwf.rootsLen]; exact hi) hi).2.2.1
    have := h.root i hi
    show φ (Lvl.up (combZ (vecOf (s.roots[i]).2 s.n) s.T.theta)) / _ ∈ S.A ∧
      z[i]? = some (S.E (φ (Lvl.up (combZ (vecOf (s.roots[i]).2 s.n) s.T.theta)) / _))
    rw [up_combZ_vecOf s.T st _ hk]; exact this

theorem agrees_addRoot {sub : List Expr} {s : MSt} (hwf : WF sub s) {N : ℕ} {k : List ℤ}
    {g : Lvl s.n} {p : ℕ} {S : ExpLog L} {X : L} {φ : Lvl s.n →+* L} {z : List L}
    (h : Agrees (s.addRoot N k g p) S X φ z) : Agrees s S X φ (z.take s.m) where
  x := h.x
  expA := h.expA
  logP := h.logP
  len := by have := h.len; simp [MSt.addRoot] at this; simp [this]
  root := fun i hi => by
    have hi' : i < (s.roots ++ [(N, k)]).length := by simp; omega
    have := h.root i hi'
    simp only [MSt.addRoot, List.getElem_append_left hi] at this
    refine ⟨this.1, ?_⟩
    have hm : i < s.m := by rw [← hwf.rootsLen]; exact hi
    rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hm h)]; exact this.2

/-- `E(N·b) = (E b)ᴺ` on `A`. -/
theorem E_nsmul (S : ExpLog L) {b : L} (hb : b ∈ S.A) : ∀ N : ℕ, S.E ((N : L) * b) = S.E b ^ N
  | 0 => by simp [S.E_zero]
  | N + 1 => by
    have hN : (N : L) * b ∈ S.A := by rw [← nsmul_eq_mul]; exact S.A.nsmul_mem hb N
    rw [Nat.cast_succ, add_mul, one_mul, S.E_add _ hN _ hb, E_nsmul S hb N, pow_succ]

/-- `E(k·b) = (E b)ᵏ` on `A`, for `k ∈ ℤ` (as `Risch.Route`'s `E_zsmul`, which this file does not
import). -/
theorem E_zmul (S : ExpLog L) {b : L} (hb : b ∈ S.A) (k : ℤ) : S.E ((k : L) * b) = S.E b ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using E_nsmul S hb m
  · have hm : ((m : L) * b) ∈ S.A := by rw [← nsmul_eq_mul]; exact S.A.nsmul_mem hb m
    have h1 := ExpLog.E_neg_mul S hm
    rw [E_nsmul S hb m] at h1
    rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact eq_inv_of_mul_eq_one_left h1

/-- **The relations hold in an agreeing structure:** `zᵢ^{Nᵢ} = φ(gᵢ)`. -/
theorem rel_of_agrees [CharZero L] {sub : List Expr} {s : MSt} (hwf : WF sub s) {S : ExpLog L}
    {X : L} {φ : Lvl s.n →+* L} {z : List L} (hA : Agrees s S X φ z) :
    ∀ i (hz : i < z.length) (hr : i < s.rels.length), z[i] ^ (s.rels[i]).N = φ (s.rels[i]).g := by
  intro i hz hr
  have hro : i < s.roots.length := by rw [hwf.rootsLen, ← hwf.relsLen]; exact hr
  obtain ⟨hN, h2, -, hg⟩ := hwf.rel i hr hro
  obtain ⟨hA', hz'⟩ := hA.root i hro
  rw [List.getElem?_eq_getElem hz, Option.some.injEq] at hz'
  rw [hz', hN, hg, ← E_nsmul S hA', ← (hA.expA _).2]
  congr 1
  have : ((s.roots[i]).1 : L) ≠ 0 := by exact_mod_cast (show (s.roots[i]).1 ≠ 0 by omega)
  field_simp

end Agree

/-! ## The three kinds of step: keys and lookups -/

theorem keys_set (s : MSt) (p : ℕ) (v : Val s.n) :
    (s.set p v).val.map Prod.fst = s.val.map Prod.fst ++ [p] := by
  simp [MSt.set]

theorem keys_push (s : MSt) (st : Step s.n) (p : ℕ) :
    (s.push st p).val.map Prod.fst = s.val.map Prod.fst ++ [p] := by
  simp [MSt.push, Function.comp_def]

theorem keys_addRoot (s : MSt) (N : ℕ) (k : List ℤ) (g : Lvl s.n) (p : ℕ) :
    (s.addRoot N k g p).val.map Prod.fst = s.val.map Prod.fst ++ [p] := by
  simp [MSt.addRoot, Function.comp_def]

theorem get_set_cases {s : MSt} {p q : ℕ} {v w : Val s.n} (h : (s.set p v).get q = some w) :
    s.get q = some w ∨ (s.get q = none ∧ q = p ∧ w = v) := by
  have h' : (((s.val.map fun (pv : ℕ × Val s.n) => (pv.1, id pv.2)) ++ [(p, v)]).find?
      (·.1 = q)).map (·.2) = some w := by simpa [MSt.get, MSt.set] using h
  rcases get_after s.val id p q v w h' with ⟨a, ha, rfl⟩ | ⟨hn, hq, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨by simp [MSt.get, hn], hq, rfl⟩

theorem get_set_old {s : MSt} {p q : ℕ} {v w : Val s.n} (h : s.get q = some w) :
    (s.set p v).get q = some w := by
  have := get_after_old s.val id p q v h
  simpa [MSt.get, MSt.set] using this

theorem get_push_cases {s : MSt} {st : Step s.n} {p q : ℕ} {w : Val (s.n + 1)}
    (h : (s.push st p).get q = some w) :
    (∃ a, s.get q = some a ∧ w = MSt.liftVal a) ∨
      (s.get q = none ∧ q = p ∧ w = Val.const s.m (Lvl.t s.n)) := by
  rcases get_after s.val MSt.liftVal p q _ w h with ⟨a, ha, rfl⟩ | ⟨hn, hq, rfl⟩
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr ⟨by simp [MSt.get, hn], hq, rfl⟩

/-- `addRoot`'s padding as a function. -/
def pad {n : ℕ} (v : Val n) : Val n := v.map fun t => (t.1 ++ [0], t.2)

theorem get_addRoot_cases {s : MSt} {N : ℕ} {k : List ℤ} {g : Lvl s.n} {p q : ℕ} {w : Val s.n}
    (h : (s.addRoot N k g p).get q = some w) :
    (∃ a, s.get q = some a ∧ w = pad a) ∨
      (s.get q = none ∧ q = p ∧ w = [(List.replicate s.m 0 ++ [1], 1)]) := by
  rcases get_after s.val pad p q _ w h with ⟨a, ha, rfl⟩ | ⟨hn, hq, rfl⟩
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr ⟨by simp [MSt.get, hn], hq, rfl⟩

/-! ## Well-formedness is kept -/

theorem WF.keys {sub : List Expr} {s : MSt} (hwf : WF sub s) {p : ℕ} (hn : s.get p = none)
    (hp : p < sub.length) :
    (s.val.map Prod.fst ++ [p]).Nodup ∧ ∀ q ∈ s.val.map Prod.fst ++ [p], q < sub.length :=
  ⟨keys_nodup_after hwf.nodup ((get_none_iff s p).mp hn), fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact hwf.range q hq
    · simp at hq; omega⟩

theorem WF.set {sub : List Expr} {s : MSt} (hwf : WF sub s) {p : ℕ} (hn : s.get p = none)
    (hp : p < sub.length) {v : Val s.n} (hv : Len s.m v) : WF sub (s.set p v) where
  relsLen := hwf.relsLen
  rootsLen := hwf.rootsLen
  rel := hwf.rel
  len := fun q w h => by
    rcases get_set_cases h with h | ⟨-, -, hw⟩
    · exact hwf.len q w h
    · rw [hw]; exact hv
  nodup := by rw [keys_set]; exact (hwf.keys hn hp).1
  range := by rw [keys_set]; exact (hwf.keys hn hp).2

theorem WF.push {sub : List Expr} {s : MSt} (hwf : WF sub s) {p : ℕ} (hn : s.get p = none)
    (hp : p < sub.length) (st : Step s.n) : WF sub (s.push st p) where
  relsLen := by simp [MSt.push, hwf.relsLen]
  rootsLen := hwf.rootsLen
  rel := fun i h1 h2 => by
    have h1' : i < s.rels.length := by simpa [MSt.push] using h1
    obtain ⟨hN, h2', hk, hg⟩ := hwf.rel i h1' h2
    have eN : ((s.push st p).rels[i]).N = (s.rels[i]).N := by simp [MSt.push]
    have eg : ((s.push st p).rels[i]).g = Lvl.up (s.rels[i]).g := by simp [MSt.push]
    refine ⟨eN.trans hN, h2', Nat.le_succ_of_le hk, ?_⟩
    rw [eg, hg]; exact up_radProd_vecOf s.T st _ hk
  len := fun q w h => by
    rcases get_push_cases h with ⟨a, ha, rfl⟩ | ⟨-, -, rfl⟩
    · exact len_liftVal (hwf.len q a ha)
    · exact len_const _ _
  nodup := by rw [keys_push]; exact (hwf.keys hn hp).1
  range := by rw [keys_push]; exact (hwf.keys hn hp).2

/-- The new root's monomial `r_m`. -/
theorem len_unitRoot {n : ℕ} (m : ℕ) :
    Len (m + 1) ([(List.replicate m 0 ++ [1], 1)] : Val n) := by
  intro t ht; simp at ht; rw [ht]; simp

theorem WF.addRoot {sub : List Expr} {s : MSt} (hwf : WF sub s) {p : ℕ} (hn : s.get p = none)
    (hp : p < sub.length) {N : ℕ} {k : List ℤ} (hN : 2 ≤ N) (hk : k.length = s.n) :
    WF sub (s.addRoot N k (radProd (vecOf k s.n) s.T.rad) p) where
  relsLen := by simp [MSt.addRoot, hwf.relsLen]
  rootsLen := by simp [MSt.addRoot, hwf.rootsLen]
  rel := fun i h1 h2 => by
    have hr := hwf.relsLen; have ho := hwf.rootsLen
    simp only [MSt.addRoot, List.length_append, List.length_singleton] at h1 h2
    by_cases hi : i < s.m
    · have h1' : i < s.rels.length := by omega
      have h2' : i < s.roots.length := by omega
      simp only [MSt.addRoot, List.getElem_append_left h1', List.getElem_append_left h2']
      exact hwf.rel i h1' h2'
    · have hm : i = s.m := by omega
      subst hm
      simp only [MSt.addRoot, List.getElem_append_right (show s.rels.length ≤ s.m by omega),
        List.getElem_append_right (show s.roots.length ≤ s.m by omega), hr, ho, Nat.sub_self,
        List.getElem_singleton]
      exact ⟨by simp, hN, by simp [hk], by simp⟩
  len := fun q w h => by
    rcases get_addRoot_cases h with ⟨a, ha, rfl⟩ | ⟨-, -, rfl⟩
    · exact len_pad (hwf.len q a ha)
    · exact len_unitRoot s.m
  nodup := by rw [keys_addRoot]; exact (hwf.keys hn hp).1
  range := by rw [keys_addRoot]; exact (hwf.keys hn hp).2

theorem lt_of_getElem? {sub : List Expr} {p : ℕ} {e : Expr} (h : sub[p]? = some e) :
    p < sub.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

/-- **Well-formedness along the walk.** -/
theorem WF.step {sub : List Expr} {s s' : MSt} {p : ℕ} (hn : s.get p = none)
    (hv : MVisited sub s p s') (hwf : WF sub s) : WF sub s' := by
  have L := hwf.len
  have hr := hwf.relsLen
  cases hv with
  | x h => exact hwf.set hn (lt_of_getElem? h) (len_const _ _)
  | rat q h => exact hwf.set hn (lt_of_getElem? h) (len_const _ _)
  | add b c vb vc h hb hc => exact hwf.set hn (lt_of_getElem? h) (len_add (L _ _ hb) (L _ _ hc))
  | mul b c vb vc h hb hc =>
    exact hwf.set hn (lt_of_getElem? h) (len_mul hr (L _ _ hb) (L _ _ hc))
  | neg b vb h hb => exact hwf.set hn (lt_of_getElem? h) (len_neg (L _ _ hb))
  | inv b vb w h hb hw _ => exact hwf.set hn (lt_of_getElem? h) (len_of_all hw)
  | zpowNN b k vb h hb _ => exact hwf.set hn (lt_of_getElem? h) (len_pow hr (L _ _ hb) _)
  | zpowNeg b k vb w h hb _ hw _ =>
    exact hwf.set hn (lt_of_getElem? h) (len_pow hr (len_of_all hw) _)
  | expGen b vb c h _ _ => exact hwf.push hn (lt_of_getElem? h) _
  | logGen b vb c h0 h _ _ => exact hwf.push hn (lt_of_getElem? h) _
  | expRw b vb c k h _ _ _ _ => exact hwf.set hn (lt_of_getElem? h) (len_const _ _)
  | logRw b vb c k h _ _ _ _ => exact hwf.set hn (lt_of_getElem? h) (len_const _ _)
  | root b vb c N k h _ _ hN hk _ => exact hwf.addRoot hn (lt_of_getElem? h) hN hk
  | rootOf b vb c i m k r rel h _ _ _ _ _ _ =>
    exact hwf.set hn (lt_of_getElem? h) (len_norm (fun t ht => by simp at ht; rw [ht]; simp))

end Risch.NonVac
