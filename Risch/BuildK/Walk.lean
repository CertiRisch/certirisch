import Risch.BuildK.Check
import Risch.Build.Check

/-!
# ADR 0018, S2: the checker's walk over `K` (support for K11 and K14)

ADR 0008's walk lemmas (`Risch/Build/Expr.lean`'s `LocalOK`/`defined_iff`, and
`Risch/Build/Check.lean`'s `Visited`, `visitOne_ok`, `walk_induction`, the subterm and state
lemmas, and `towerModel`'s local invariant `LocalAt`/`LocalInv`) over `K`: `Expr ↦ ExprK K`,
`Lvl ↦ LvlK K`, the rational leaf `.rat q` (value `(q : Lvl n)`) ↦ the constant leaf `.cst c`
(value `LvlK.cst n c`), and constants read through `σ`. Not signed off (proof support).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog zcomb zprod)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

namespace ExprK

variable {L : Type u} [Field L] [Differential L]

/-- The local condition of one node (`Defined` is these, over all subterms: `defined_iff`). -/
def LocalOK (σ : K →+* L) (S : ExpLog L) (X : L) : (ExprK K) → Prop
  | .inv a => a.eval σ S X ≠ 0
  | .zpow a k => k < 0 → a.eval σ S X ≠ 0
  | .exp a => a.eval σ S X ∈ S.A
  | .log a => a.eval σ S X ∈ S.P
  | _ => True

/-- Membership in `ins`. -/
@[simp] theorem mem_ins {s e : (ExprK K)} {acc : List (ExprK K)} : s ∈ ins e acc ↔ s ∈ acc ∨ s = e := by
  unfold ins; split_ifs with h
  · exact ⟨Or.inl, fun h' => h'.elim id (fun h'' => h'' ▸ h)⟩
  · simp

/-- All subterms with repetitions (children first, `e` last): `subterms` without deduplication. -/
def allSub : (ExprK K) → List (ExprK K)
  | .x => [.x]
  | .cst c => [.cst c]
  | .add a b => a.allSub ++ b.allSub ++ [.add a b]
  | .mul a b => a.allSub ++ b.allSub ++ [.mul a b]
  | .neg a => a.allSub ++ [.neg a]
  | .inv a => a.allSub ++ [.inv a]
  | .zpow a k => a.allSub ++ [.zpow a k]
  | .exp a => a.allSub ++ [.exp a]
  | .log a => a.allSub ++ [.log a]

theorem mem_post {s : (ExprK K)} (e : (ExprK K)) : ∀ acc : List (ExprK K), s ∈ e.post acc ↔ s ∈ acc ∨ s ∈ e.allSub := by
  induction e with
  | x => intro acc; simp [post, allSub]
  | cst c => intro acc; simp [post, allSub]
  | add a b iha ihb => intro acc; simp only [post, allSub, mem_ins, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | mul a b iha ihb => intro acc; simp only [post, allSub, mem_ins, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | neg a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | inv a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | zpow a k ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | exp a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto
  | log a ih => intro acc; simp only [post, allSub, mem_ins, ih, List.mem_append, List.mem_singleton]; tauto

/-- Membership in `subterms` is membership in `allSub`. -/
theorem mem_subterms {s e : (ExprK K)} : s ∈ e.subterms ↔ s ∈ e.allSub := by
  rw [subterms, mem_post]; simp

theorem mem_subterms_add {s a b : (ExprK K)} : s ∈ (ExprK.add a b).subterms ↔
    s = .add a b ∨ s ∈ a.subterms ∨ s ∈ b.subterms := by
  simp only [mem_subterms, allSub, List.mem_append, List.mem_singleton]; tauto

theorem mem_subterms_mul {s a b : (ExprK K)} : s ∈ (ExprK.mul a b).subterms ↔
    s = .mul a b ∨ s ∈ a.subterms ∨ s ∈ b.subterms := by
  simp only [mem_subterms, allSub, List.mem_append, List.mem_singleton]; tauto

theorem mem_subterms_unary {s a : (ExprK K)} {f : (ExprK K) → (ExprK K)}
    (hf : (f a).allSub = a.allSub ++ [f a]) :
    s ∈ (f a).subterms ↔ s = f a ∨ s ∈ a.subterms := by
  simp only [mem_subterms, hf, List.mem_append, List.mem_singleton]; tauto

/-- `Defined` is the local condition at every subterm; in particular every obligation is in `P`.
(Statement signed off; proof: induction on `e` with `post`'s membership, stage S1.) -/
theorem defined_iff (σ : K →+* L) (S : ExpLog L) (X : L) (e : (ExprK K)) :
    e.Defined σ S X ↔ ∀ s ∈ e.subterms, s.LocalOK σ S X := by
  induction e with
  | x => simp [Defined, subterms, post, ins, LocalOK]
  | cst c => simp [Defined, subterms, post, ins, LocalOK]
  | add a b iha ihb =>
    simp only [Defined, iha, ihb, mem_subterms_add]
    constructor
    · rintro ⟨ha, hb⟩ s (rfl | hs | hs)
      · trivial
      · exact ha s hs
      · exact hb s hs
    · intro h; exact ⟨fun s hs => h s (.inr (.inl hs)), fun s hs => h s (.inr (.inr hs))⟩
  | mul a b iha ihb =>
    simp only [Defined, iha, ihb, mem_subterms_mul]
    constructor
    · rintro ⟨ha, hb⟩ s (rfl | hs | hs)
      · trivial
      · exact ha s hs
      · exact hb s hs
    · intro h; exact ⟨fun s hs => h s (.inr (.inl hs)), fun s hs => h s (.inr (.inr hs))⟩
  | neg a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := ExprK.neg) rfl]
    constructor
    · rintro h s (rfl | hs)
      · trivial
      · exact h s hs
    · intro h s hs; exact h s (.inr hs)
  | inv a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := ExprK.inv) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩
  | zpow a k ih =>
    simp only [Defined, ih, mem_subterms_unary (f := fun a => ExprK.zpow a k) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩
  | exp a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := ExprK.exp) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩
  | log a ih =>
    simp only [Defined, ih, mem_subterms_unary (f := ExprK.log) rfl]
    constructor
    · rintro ⟨h, h0⟩ s (rfl | hs)
      · exact h0
      · exact h s hs
    · intro h; exact ⟨fun s hs => h s (.inr hs), h _ (.inl rfl)⟩

end ExprK

/-! ## The walk: what a successful visit does (used by `towerModel` and Rep) -/

/-- The successful outcomes of `visitOne` at position `p`, one per checker branch. -/
inductive Visited (sub : List (ExprK K)) (s : (St K)) (p : ℕ) : (St K) → Prop
  | x : sub[p]? = some .x → Visited sub s p (s.set p (LvlK.x s.n))
  | cst (c : K) : sub[p]? = some (.cst c) → Visited sub s p (s.set p (LvlK.cst s.n c))
  | add (b c : (ExprK K)) (vb vc : LvlK K s.n) : sub[p]? = some (.add b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      Visited sub s p (s.set p (vb + vc))
  | mul (b c : (ExprK K)) (vb vc : LvlK K s.n) : sub[p]? = some (.mul b c) →
      s.get (posOf sub b) = some vb → s.get (posOf sub c) = some vc →
      Visited sub s p (s.set p (vb * vc))
  | neg (b : (ExprK K)) (vb : LvlK K s.n) : sub[p]? = some (.neg b) → s.get (posOf sub b) = some vb →
      Visited sub s p (s.set p (-vb))
  | inv (b : (ExprK K)) (vb : LvlK K s.n) : sub[p]? = some (.inv b) → s.get (posOf sub b) = some vb →
      vb ≠ 0 → Visited sub s p (s.set p vb⁻¹)
  | zpow (b : (ExprK K)) (k : ℤ) (vb : LvlK K s.n) : sub[p]? = some (.zpow b k) →
      s.get (posOf sub b) = some vb → (k < 0 → vb ≠ 0) → Visited sub s p (s.set p (vb ^ k))
  | expGen (b : (ExprK K)) (vb : LvlK K s.n) : sub[p]? = some (.exp b) → s.get (posOf sub b) = some vb →
      Visited sub s p (s.push (.exp vb) p)
  | logGen (b : (ExprK K)) (vb : LvlK K s.n) (h : vb ≠ 0) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → Visited sub s p (s.push (.log vb h) p)
  | expRw (b : (ExprK K)) (vb : LvlK K s.n) (k : List ℤ) : sub[p]? = some (.exp b) →
      s.get (posOf sub b) = some vb → k.length = s.n → vb = combZ (vecOf k s.n) s.T.theta →
      Visited sub s p (s.set p (radProdK (vecOf k s.n) s.T.rad))
  | logRw (b : (ExprK K)) (vb : LvlK K s.n) (k : List ℤ) : sub[p]? = some (.log b) →
      s.get (posOf sub b) = some vb → k.length = s.n → vb = radProdK (vecOf k s.n) s.T.rad →
      Visited sub s p (s.set p (combZ (vecOf k s.n) s.T.theta))

set_option linter.unusedSimpArgs false in
/-- **A successful visit** is one of the checker's branches, at an unvisited position. -/
theorem visitOne_ok {sub : List (ExprK K)} {s s' : (St K)} {p : ℕ} {a : Ann}
    (h : visitOne sub s p a = .ok s') : s.get p = none ∧ Visited sub s p s' := by
  unfold visitOne at h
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
      case cst.plain c => cases h; exact .cst c hn
      case add.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [St.getE, hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .add b c _ _ hn hb hc
      case mul.plain b c =>
        cases hb : s.get (posOf sub b) <;> cases hc : s.get (posOf sub c) <;>
          simp [St.getE, hb, hc, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .mul b c _ _ hn hb hc
      case neg.plain b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .neg b _ hn hb
      case inv.plain b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .inv b _ hn hb h0
      case zpow.plain b k =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .zpow b k _ hn hb (fun hk h0' => h0 ⟨hk, h0'⟩)
      case exp.gen b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        cases h; exact .expGen b _ hn hb
      case log.gen b =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h0
        cases h; exact .logGen b _ h0 hn hb
      case exp.rw b N k =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h1 h2 h3
        cases h; exact .expRw b _ k hn hb h2 h3
      case log.rw b N k =>
        cases hb : s.get (posOf sub b) <;>
          simp [St.getE, hb, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map] at h
        split_ifs at h with h1 h2 h3
        cases h; exact .logRw b _ k hn hb h2 h3

/-- **Induction along the walk**: a property of states that holds initially and is kept by every
successful visit holds at the end. -/
theorem walk_induction {sub : List (ExprK K)} (Q : (St K) → Prop)
    (hstep : ∀ s p s', s.get p = none → Visited sub s p s' → Q s → Q s') :
    ∀ (vs : List (ℕ × Ann)) (s₀ s : (St K)), Q s₀ →
      vs.foldlM (fun s pa => visitOne sub s pa.1 pa.2) s₀ = .ok s → Q s
  | [], s₀, s, h0, h => by
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h; exact h0
  | pa :: vs, s₀, s, h0, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases h1 : visitOne sub s₀ pa.1 pa.2 with
    | error m => rw [h1] at h; cases h
    | ok s₁ =>
      rw [h1] at h
      obtain ⟨hn, hv⟩ := visitOne_ok h1
      exact walk_induction Q hstep vs s₁ s (hstep _ _ _ hn hv h0) h

theorem walk_induction' {sub : List (ExprK K)} (Q : (St K) → Prop) (h0 : Q St.init)
    (hstep : ∀ s p s', s.get p = none → Visited sub s p s' → Q s → Q s')
    {vs : List (ℕ × Ann)} {s : (St K)} (h : walk sub vs = .ok s) : Q s :=
  walk_induction Q hstep vs St.init s h0 h

/-! ## Subterms: structure lemmas -/

namespace ExprK

/-- A size that decreases to children. -/
def size : (ExprK K) → ℕ
  | .x | .cst _ => 1
  | .add a b | .mul a b => a.size + b.size + 1
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => a.size + 1

theorem mem_allSub_self (e : (ExprK K)) : e ∈ e.allSub := by
  cases e <;> simp [allSub]

theorem size_le_of_mem_allSub {s : (ExprK K)} : ∀ {e : (ExprK K)}, s ∈ e.allSub → s.size ≤ e.size
  | .x, h | .cst _, h => by simp [allSub] at h; subst h; exact le_rfl
  | .add a b, h | .mul a b, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · have := size_le_of_mem_allSub h; simp only [size]; omega
    · have := size_le_of_mem_allSub h; simp only [size]; omega
    · exact le_rfl
  | .neg a, h | .inv a, h | .zpow a _, h | .exp a, h | .log a, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · have := size_le_of_mem_allSub h; simp only [size]; omega
    · exact le_rfl

theorem allSub_trans {s e' : (ExprK K)} (hs : s ∈ e'.allSub) : ∀ {e : (ExprK K)}, e' ∈ e.allSub → s ∈ e.allSub
  | .x, h | .cst _, h => by simp [allSub] at h; subst h; exact hs
  | .add a b, h | .mul a b, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with (h | h) | rfl
    · exact .inl (.inl (allSub_trans hs h))
    · exact .inl (.inr (allSub_trans hs h))
    · simpa only [allSub, List.mem_append, List.mem_singleton] using hs
  | .neg a, h | .inv a, h | .zpow a _, h | .exp a, h | .log a, h => by
    simp only [allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact .inl (allSub_trans hs h)
    · simpa only [allSub, List.mem_append, List.mem_singleton] using hs

theorem child_mem_allSub {c e : (ExprK K)} (h : c ∈ e.children) : c ∈ e.allSub := by
  cases e <;> simp [children, allSub] at h ⊢ <;>
    rcases h with rfl | rfl <;> simp [mem_allSub_self]

/-- A child of a subterm is a subterm. -/
theorem child_mem_subterms {e e' c : (ExprK K)} (he : e' ∈ e.subterms) (hc : c ∈ e'.children) :
    c ∈ e.subterms := by
  rw [mem_subterms] at he ⊢
  exact allSub_trans (child_mem_allSub hc) he

/-- `e` is the last subterm. -/
theorem subterms_last (e : (ExprK K)) : ∃ l, e.subterms = l ++ [e] := by
  have key : ∀ (acc : List (ExprK K)), e ∉ acc → ∃ l, ins e acc = l ++ [e] := by
    intro acc h; exact ⟨acc, by simp [ins, h]⟩
  have hnot : ∀ c ∈ e.children, e ∉ c.allSub := by
    intro c hc hm
    have h1 := size_le_of_mem_allSub hm
    cases e <;> simp [children] at hc <;> rcases hc with rfl | rfl <;> simp [size] at h1
  cases e with
  | x => exact ⟨[], rfl⟩
  | cst c => exact ⟨[], rfl⟩
  | add a b =>
    refine key _ ?_
    rw [mem_post, mem_post]; simp only [List.not_mem_nil, false_or, not_or]
    exact ⟨hnot a (by simp [children]), hnot b (by simp [children])⟩
  | mul a b =>
    refine key _ ?_
    rw [mem_post, mem_post]; simp only [List.not_mem_nil, false_or, not_or]
    exact ⟨hnot a (by simp [children]), hnot b (by simp [children])⟩
  | neg a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | inv a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | zpow a k => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | exp a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))
  | log a => exact key _ (by rw [mem_post]; simpa using hnot a (by simp [children]))

theorem getElem?_subterms_last (e : (ExprK K)) : e.subterms[e.subterms.length - 1]? = some e := by
  obtain ⟨l, hl⟩ := subterms_last e
  rw [hl]; simp

end ExprK

/-- The position of a member is its index. -/
theorem getElem?_posOf {sub : List (ExprK K)} {c : (ExprK K)} (h : c ∈ sub) : sub[posOf sub c]? = some c := by
  unfold posOf
  exact List.getElem?_idxOf h

/-! ## States: `get` under `set` and `push` -/

namespace St

theorem mem_val_of_get {s : (St K)} {q : ℕ} {w : LvlK K s.n} (h : s.get q = some w) : (q, w) ∈ s.val := by
  unfold get at h
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : pv.1 = q := by simpa using List.find?_some hf
    obtain ⟨a, b⟩ := pv
    simp only at h2 h; subst h2; subst h; exact h1

theorem get_set_of {s : (St K)} {p q : ℕ} {v w : LvlK K s.n} (h : s.get q = some w) :
    (s.set p v).get q = some w := by
  unfold get set at *
  simp only [List.find?_append]
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv => rw [hf] at h; simpa using h

theorem get_push_of {s : (St K)} {st : StepK K s.n} {p q : ℕ} {w : LvlK K s.n} (h : s.get q = some w) :
    (s.push st p).get q = some (LvlK.up w) := by
  unfold get at h
  cases hf : s.val.find? (·.1 = q) with
  | none => rw [hf] at h; cases h
  | some pv =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have e1 : List.find? ((fun x : ℕ × LvlK K (s.n + 1) => decide (x.1 = q)) ∘
        fun pv : ℕ × LvlK K s.n => (pv.1, LvlK.up pv.2)) s.val = some pv := by
      rw [← hf]; rfl
    show Option.map (·.2) (List.find? (fun x => decide (x.1 = q))
      (s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, LvlK.t s.n)])) = some (LvlK.up w)
    rw [List.find?_append, List.find?_map, e1]
    simp [h]

end St

/-! ## The tower model and the walk (`towerModel`) -/

theorem combZ_eq_zcomb {n : ℕ} (k : Fin n → ℤ) (g : Fin n → LvlK K n) : combZ k g = zcomb k g := by
  unfold combZ combQK zcomb
  simp only [Rat.cast_intCast]

theorem radProd_eq_zprod {n m : ℕ} (k : Fin m → ℤ) (g : Fin m → LvlK K n) : radProdK k g = zprod k g :=
  rfl

theorem thetaK_castSucc {n : ℕ} (T : TowerK K n) (st : StepK K n) (i : Fin n) :
    (T.snoc st).theta i.castSucc = LvlK.up (T.theta i) := by
  cases st <;> simp [TowerK.theta]

theorem radK_castSucc {n : ℕ} (T : TowerK K n) (st : StepK K n) (i : Fin n) :
    (T.snoc st).rad i.castSucc = LvlK.up (T.rad i) := by
  cases st <;> simp [TowerK.rad]

theorem zcomb_snoc {L : Type*} [Field L] {m : ℕ} (k : Fin m → ℤ) (c : ℤ) (g : Fin (m + 1) → L) :
    zcomb (Fin.snoc k c : Fin (m + 1) → ℤ) g = zcomb k (fun i => g i.castSucc) + c * g (Fin.last m) := by
  unfold zcomb; rw [Fin.sum_univ_castSucc]; simp

theorem zprod_snoc {L : Type*} [Field L] {m : ℕ} (k : Fin m → ℤ) (c : ℤ) (g : Fin (m + 1) → L) :
    zprod (Fin.snoc k c : Fin (m + 1) → ℤ) g = zprod k (fun i => g i.castSucc) * g (Fin.last m) ^ c := by
  unfold zprod; rw [Fin.prod_univ_castSucc]; simp

theorem up_zcomb {n : ℕ} (T : TowerK K n) (st : StepK K n) (k : Fin n → ℤ) :
    LvlK.up (zcomb k T.theta) = zcomb (Fin.snoc k 0 : Fin (n + 1) → ℤ) (T.snoc st).theta := by
  rw [zcomb_snoc]
  simp only [thetaK_castSucc, Int.cast_zero, zero_mul, add_zero]
  unfold zcomb; simp [map_sum]

theorem up_zprod {n : ℕ} (T : TowerK K n) (st : StepK K n) (k : Fin n → ℤ) :
    LvlK.up (zprod k T.rad) = zprod (Fin.snoc k 0 : Fin (n + 1) → ℤ) (T.snoc st).rad := by
  rw [zprod_snoc]
  simp only [radK_castSucc, zpow_zero, mul_one]
  unfold zprod; simp [map_prod]

theorem zcomb_unit {n : ℕ} (g : Fin (n + 1) → LvlK K (n + 1)) :
    zcomb (Fin.snoc 0 1 : Fin (n + 1) → ℤ) g = g (Fin.last n) := by
  rw [zcomb_snoc]; simp [zcomb]

theorem zprod_unit {n : ℕ} (g : Fin (n + 1) → LvlK K (n + 1)) :
    zprod (Fin.snoc 0 1 : Fin (n + 1) → ℤ) g = g (Fin.last n) := by
  rw [zprod_snoc]; simp [zprod]

/-- The local invariant of `towerModel`: each value is its node's value over its children's
values, and an `exp`/`log` value is a product/combination of the tower's `ρ`/`θ` (at the state's
own level). -/
def LocalAt (sub : List (ExprK K)) {n : ℕ} (g : ℕ → Option (LvlK K n)) (θ ρ : Fin n → LvlK K n) (p : ℕ)
    (v : LvlK K n) : Prop :=
  match sub[p]? with
  | some .x => v = LvlK.x n
  | some (.cst c) => v = LvlK.cst n c
  | some (.add b c) => ∃ vb vc, g (posOf sub b) = some vb ∧ g (posOf sub c) = some vc ∧ v = vb + vc
  | some (.mul b c) => ∃ vb vc, g (posOf sub b) = some vb ∧ g (posOf sub c) = some vc ∧ v = vb * vc
  | some (.neg b) => ∃ vb, g (posOf sub b) = some vb ∧ v = -vb
  | some (.inv b) => ∃ vb, g (posOf sub b) = some vb ∧ vb ≠ 0 ∧ v = vb⁻¹
  | some (.zpow b k) => ∃ vb, g (posOf sub b) = some vb ∧ (k < 0 → vb ≠ 0) ∧ v = vb ^ k
  | some (.exp b) => ∃ vb, g (posOf sub b) = some vb ∧ ∃ k : Fin n → ℤ, vb = zcomb k θ ∧ v = zprod k ρ
  | some (.log b) => ∃ vb, g (posOf sub b) = some vb ∧ ∃ k : Fin n → ℤ, vb = zprod k ρ ∧ v = zcomb k θ
  | none => False

/-- `LocalAt` is carried along a ring hom that maps the `θ`/`ρ` combinations along. -/
theorem LocalAt.map {sub : List (ExprK K)} {n m : ℕ} {g : ℕ → Option (LvlK K n)} {g' : ℕ → Option (LvlK K m)}
    {θ ρ : Fin n → LvlK K n} {θ' ρ' : Fin m → LvlK K m} (f : LvlK K n →+* LvlK K m)
    (hg : ∀ q w, g q = some w → g' q = some (f w)) (hx : f (LvlK.x n) = LvlK.x m)
    (hcst : ∀ c, f (LvlK.cst n c) = LvlK.cst m c)
    (hθ : ∀ k : Fin n → ℤ, ∃ k' : Fin m → ℤ, f (zcomb k θ) = zcomb k' θ' ∧ f (zprod k ρ) = zprod k' ρ')
    {p : ℕ} {v : LvlK K n} (h : LocalAt sub g θ ρ p v) : LocalAt sub g' θ' ρ' p (f v) := by
  unfold LocalAt at h ⊢
  rcases hp : sub[p]? with _ | node
  · rw [hp] at h; exact h
  rw [hp] at h
  cases node with
  | x => simp only at h ⊢; rw [h, hx]
  | cst c => simp only at h ⊢; rw [h, hcst]
  | add b c =>
    obtain ⟨vb, vc, hb, hc, rfl⟩ := h
    exact ⟨_, _, hg _ _ hb, hg _ _ hc, map_add f _ _⟩
  | mul b c =>
    obtain ⟨vb, vc, hb, hc, rfl⟩ := h
    exact ⟨_, _, hg _ _ hb, hg _ _ hc, map_mul f _ _⟩
  | neg b =>
    obtain ⟨vb, hb, rfl⟩ := h
    exact ⟨_, hg _ _ hb, map_neg f _⟩
  | inv b =>
    obtain ⟨vb, hb, h0, rfl⟩ := h
    exact ⟨_, hg _ _ hb, (map_ne_zero f).mpr h0, map_inv₀ f _⟩
  | zpow b k =>
    obtain ⟨vb, hb, h0, rfl⟩ := h
    exact ⟨_, hg _ _ hb, fun hk => (map_ne_zero f).mpr (h0 hk), map_zpow₀ f _ _⟩
  | exp b =>
    obtain ⟨vb, hb, k, rfl, rfl⟩ := h
    obtain ⟨k', h1, h2⟩ := hθ k
    exact ⟨_, hg _ _ hb, k', h1, h2⟩
  | log b =>
    obtain ⟨vb, hb, k, rfl, rfl⟩ := h
    obtain ⟨k', h1, h2⟩ := hθ k
    exact ⟨_, hg _ _ hb, k', h2, h1⟩

/-- The invariant on a state. -/
def LocalInv (sub : List (ExprK K)) (s : (St K)) : Prop :=
  ∀ pv ∈ s.val, LocalAt sub s.get s.T.theta s.T.rad pv.1 pv.2

theorem LocalInv.set {sub : List (ExprK K)} {s : (St K)} (h : LocalInv sub s) (p : ℕ) (v : LvlK K s.n)
    (hv : LocalAt sub (s.set p v).get s.T.theta s.T.rad p v) : LocalInv sub (s.set p v) := by
  intro pv hpv
  change pv ∈ s.val ++ [(p, v)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  swap
  · rw [List.mem_singleton.mp hpv]; exact hv
  · exact LocalAt.map (RingHom.id _) (fun q w hw => St.get_set_of hw) rfl (fun _ => rfl)
      (fun k => ⟨k, rfl, rfl⟩) (h pv hpv)

theorem LocalInv.push {sub : List (ExprK K)} {s : (St K)} (h : LocalInv sub s) (st : StepK K s.n) (p : ℕ)
    (hv : LocalAt sub (s.push st p).get (s.T.snoc st).theta (s.T.snoc st).rad p (LvlK.t s.n)) :
    LocalInv sub (s.push st p) := by
  intro pv hpv
  change pv ∈ s.val.map (fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, LvlK.t s.n)] at hpv
  rcases List.mem_append.mp hpv with hpv | hpv
  swap
  · rw [List.mem_singleton.mp hpv]; exact hv
  obtain ⟨pv0, hpv0, rfl⟩ := List.mem_map.mp hpv
  exact LocalAt.map LvlK.up (fun q w hw => St.get_push_of hw) rfl (fun _ => rfl)
    (fun k => ⟨_, up_zcomb s.T st k, up_zprod s.T st k⟩) (h pv0 hpv0)

/-- Every successful visit keeps the invariant. -/
theorem LocalInv.visit {sub : List (ExprK K)} {s s' : (St K)} {p : ℕ} (hv : Visited sub s p s')
    (h : LocalInv sub s) : LocalInv sub s' := by
  cases hv with
  | x hn => exact h.set _ _ (by unfold LocalAt; rw [hn]; rfl)
  | cst c hn => exact h.set _ _ (by unfold LocalAt; rw [hn]; rfl)
  | add b c vb vc hn hb hc =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, vc, St.get_set_of hb, St.get_set_of hc, rfl⟩)
  | mul b c vb vc hn hb hc =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, vc, St.get_set_of hb, St.get_set_of hc, rfl⟩)
  | neg b vb hn hb => exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, St.get_set_of hb, rfl⟩)
  | inv b vb hn hb h0 =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, St.get_set_of hb, h0, rfl⟩)
  | zpow b k vb hn hb h0 =>
    exact h.set _ _ (by unfold LocalAt; rw [hn]; exact ⟨vb, St.get_set_of hb, h0, rfl⟩)
  | expGen b vb hn hb =>
    refine h.push _ _ ?_
    unfold LocalAt; rw [hn]
    refine ⟨_, St.get_push_of hb, Fin.snoc 0 1, ?_, ?_⟩
    · show LvlK.up vb = zcomb (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp vb)).theta
      rw [zcomb_unit]; simp [TowerK.theta]
    · show LvlK.t s.n = zprod (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.exp vb)).rad
      rw [zprod_unit]; simp [TowerK.rad]
  | logGen b vb h0 hn hb =>
    refine h.push _ _ ?_
    unfold LocalAt; rw [hn]
    refine ⟨_, St.get_push_of hb, Fin.snoc 0 1, ?_, ?_⟩
    · show LvlK.up vb = zprod (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log vb h0)).rad
      rw [zprod_unit]; simp [TowerK.rad]
    · show LvlK.t s.n = zcomb (Fin.snoc (0 : Fin s.n → ℤ) 1 : Fin (s.n + 1) → ℤ) (s.T.snoc (.log vb h0)).theta
      rw [zcomb_unit]; simp [TowerK.theta]
  | expRw b vb k hn hb hk hid =>
    exact h.set _ _ (by
      unfold LocalAt; rw [hn]
      exact ⟨vb, St.get_set_of hb, vecOf k s.n, by rw [hid, combZ_eq_zcomb]; rfl, radProd_eq_zprod _ _⟩)
  | logRw b vb k hn hb hk hid =>
    exact h.set _ _ (by
      unfold LocalAt; rw [hn]
      exact ⟨vb, St.get_set_of hb, vecOf k s.n, by rw [hid, radProd_eq_zprod]; rfl, combZ_eq_zcomb _ _⟩)

theorem LocalInv.init (sub : List (ExprK K)) : LocalInv sub St.init := by
  intro pv h; cases h

end Risch.M2I
