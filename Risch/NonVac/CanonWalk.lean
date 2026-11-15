import Risch.NonVac.Canon
import Risch.Build.Order
import Risch.NonVac.Walk

/-!
# ADR 0030 F7, R2: structural facts about the routes' class (plan steps 3 and 3′)

For an input routed `g0` with `n = 2` whose source `toH` evaluates:
* `hv_of_toLvl0`: on `exp`/`log`-free subterms (`a`'s), `hv` is `toLvl0`'s value (review L-2);
* `classify`: every subterm has a value (`hv`), or is `log a`, or is `c·log a` (inside an atom);
* `hv_snd_zero`: without a half-integer atom below, the `y`-coordinate is `0`;
* `posOf_le_of_allSub`: in post-order, a descendant comes no later.
-/

namespace Risch.NonVac

open Risch Risch.Build Risch.Route Risch.Hyp Risch.G0

section Facts

variable (a : Expr) (P : Lvl 0)

/-- No `exp`/`log` node below. -/
def ElFree (s : Expr) : Prop := ∀ t ∈ s.allSub, isExpLog t = false

theorem ElFree.child {s c : Expr} (h : ElFree s) (hc : c ∈ s.children) : ElFree c :=
  fun t ht => h t (Expr.allSub_trans ht (Expr.child_mem_allSub hc))

theorem ppow_snd0 {F : Type*} [Field F] (g v : F) (k : ℕ) : ppow g (v, 0) k = (v ^ k, 0) := by
  induction k with
  | zero => simp [ppow]
  | succ k ih => rw [ppow, ih]; simp [pmul, pow_succ]

theorem pinv_snd0 {F : Type*} [Field F] (g : F) {v : F} (hv : v ≠ 0) : pinv g (v, 0) = (v⁻¹, 0) := by
  simp only [pinv, pnrm]; ext
  · simp; field_simp
  · simp

/-- **`a`'s subterms (review L-2).** On an `exp`/`log`-free expression, `hv` is `toLvl0`'s value
(`x` read as `x`, no atoms), with `y`-coordinate `0`. -/
theorem hv_of_toLvl0 : ∀ s : Expr, ElFree s → ∀ v : Lvl 0,
    toLvl0 (some (Lvl.x 0)) (fun _ => none) s = some v → hv a P s = some (v, 0) := by
  intro s
  induction s with
  | x => intro _ v h; cases h; rfl
  | rat q => intro _ v h; cases h; rfl
  | add b c ihb ihc =>
    intro hf v h
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.add b c) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => (toLvl0 (some (Lvl.x 0)) (fun _ => none) c).bind fun vc => some (vb + vc) := rfl
    rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vc, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [hv, ihb (hf.child (by simp [Expr.children])) vb hb,
      ihc (hf.child (by simp [Expr.children])) vc hc]
  | mul b c ihb ihc =>
    intro hf v h
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.mul b c) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => (toLvl0 (some (Lvl.x 0)) (fun _ => none) c).bind fun vc => some (vb * vc) := rfl
    rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vc, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [hv, ihb (hf.child (by simp [Expr.children])) vb hb,
      ihc (hf.child (by simp [Expr.children])) vc hc, pmul]
  | neg b ihb =>
    intro hf v h
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.neg b) = (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => some (-vb) := rfl
    rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [hv, ihb (hf.child (by simp [Expr.children])) vb hb]
  | inv b ihb =>
    intro hf v h
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.inv b) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => if vb = 0 then none else some vb⁻¹ := rfl
    rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h0
    cases h
    have hn : pnrm P (vb, 0) ≠ 0 := by simp [pnrm, h0]
    simp only [hv, ihb (hf.child (by simp [Expr.children])) vb hb, bind, Option.bind_some,
      if_neg hn, pure, pinv_snd0 P h0]
  | zpow b k ihb =>
    intro hf v h
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.zpow b k) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => if k < 0 ∧ vb = 0 then none else some (vb ^ k) := rfl
    rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h0
    cases h
    rw [hv, ihb (hf.child (by simp [Expr.children])) vb hb]
    simp only [bind, Option.bind_some]
    by_cases hk : 0 ≤ k
    · simp only [if_pos hk, pure, ppow_snd0, Option.some.injEq]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp
    · have hvb : vb ≠ 0 := fun h' => h0 ⟨by omega, h'⟩
      have hn : pnrm P (vb, 0) ≠ 0 := by simp [pnrm, hvb]
      simp only [if_neg hk, if_neg hn, pure, Option.some.injEq]
      rw [pinv_snd0 P hvb, ppow_snd0]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m : ℤ)) := ⟨k.natAbs, by omega⟩
      subst hm
      simp [zpow_neg]
  | exp b _ => intro hf; exact absurd (hf _ (Expr.mem_allSub_self _)) (by simp [isExpLog])
  | log b _ => intro hf; exact absurd (hf _ (Expr.mem_allSub_self _)) (by simp [isExpLog])

/-- `toLvl0` is defined on the subterms of an expression it is defined on. -/
theorem toLvl0_allSub : ∀ s : Expr, ∀ v : Lvl 0,
    toLvl0 (some (Lvl.x 0)) (fun _ => none) s = some v →
    ∀ t ∈ s.allSub, ∃ w, toLvl0 (some (Lvl.x 0)) (fun _ => none) t = some w := by
  intro s
  induction s with
  | x => intro v h t ht; simp [Expr.allSub] at ht; subst ht; exact ⟨v, h⟩
  | rat q => intro v h t ht; simp [Expr.allSub] at ht; subst ht; exact ⟨v, h⟩
  | add b c ihb ihc =>
    intro v h t ht
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.add b c) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => (toLvl0 (some (Lvl.x 0)) (fun _ => none) c).bind fun vc => some (vb + vc) := rfl
    have h' := h; rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vc, hc, -⟩ := Option.bind_eq_some_iff.mp h
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact ihb vb hb t ht
    · exact ihc vc hc t ht
    · exact ⟨v, h'⟩
  | mul b c ihb ihc =>
    intro v h t ht
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.mul b c) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => (toLvl0 (some (Lvl.x 0)) (fun _ => none) c).bind fun vc => some (vb * vc) := rfl
    have h' := h; rw [e] at h
    obtain ⟨vb, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vc, hc, -⟩ := Option.bind_eq_some_iff.mp h
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact ihb vb hb t ht
    · exact ihc vc hc t ht
    · exact ⟨v, h'⟩
  | neg b ihb =>
    intro v h t ht
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.neg b) = (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => some (-vb) := rfl
    have h' := h; rw [e] at h
    obtain ⟨vb, hb, -⟩ := Option.bind_eq_some_iff.mp h
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact ihb vb hb t ht
    · exact ⟨v, h'⟩
  | inv b ihb =>
    intro v h t ht
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.inv b) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => if vb = 0 then none else some vb⁻¹ := rfl
    have h' := h; rw [e] at h
    obtain ⟨vb, hb, -⟩ := Option.bind_eq_some_iff.mp h
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact ihb vb hb t ht
    · exact ⟨v, h'⟩
  | zpow b k ihb =>
    intro v h t ht
    have e : toLvl0 (some (Lvl.x 0)) (fun _ => none) (.zpow b k) =
        (toLvl0 (some (Lvl.x 0)) (fun _ => none) b).bind fun vb => if k < 0 ∧ vb = 0 then none else some (vb ^ k) := rfl
    have h' := h; rw [e] at h
    obtain ⟨vb, hb, -⟩ := Option.bind_eq_some_iff.mp h
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact ihb vb hb t ht
    · exact ⟨v, h'⟩
  | exp b _ | log b _ => intro v h; cases h

/-- **The classification (plan step 3′).** Below a node with a value, every subterm has a value,
or is `log a`, or is `c·log a` (the inside of an atom), given that `a`'s subterms have values. -/
theorem classify (ha : ∀ s ∈ a.allSub, (hv a P s).isSome) : ∀ t : Expr, (hv a P t).isSome →
    ∀ s ∈ t.allSub, (hv a P s).isSome ∨ s = .log a ∨ ∃ c, s = .mul (.rat c) (.log a) := by
  intro t
  induction t with
  | x | rat _ => intro h s hs; simp [Expr.allSub] at hs; subst hs; exact .inl h
  | add b c ihb ihc | mul b c ihb ihc =>
    intro h s hs
    cases hb : hv a P b with
    | none => simp [hv, hb] at h
    | some u =>
      cases hc : hv a P c with
      | none => simp [hv, hb, hc] at h
      | some v =>
        simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
        rcases hs with (hs | hs) | rfl
        · exact ihb (by simp [hb]) s hs
        · exact ihc (by simp [hc]) s hs
        · exact .inl h
  | neg b ihb =>
    intro h s hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ihb (by revert h; simp only [hv]; cases hv a P b <;> simp) s hs
    · exact .inl h
  | inv b ihb =>
    intro h s hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ihb (by revert h; simp only [hv]; cases hv a P b <;> simp) s hs
    · exact .inl h
  | zpow b k ihb =>
    intro h s hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ihb (by revert h; simp only [hv]; cases hv a P b <;> simp) s hs
    · exact .inl h
  | exp b _ =>
    intro h s hs
    -- an atom `exp(c·log a)`
    have hr : ∃ c, radNode? (.exp b) = some (c, a) := by
      revert h; simp only [hv]
      rcases hrn : radNode? (.exp b) with _ | ⟨c, a'⟩
      · simp
      · simp only; split_ifs with ha'
        · intro _; exact ⟨c, by rw [ha']⟩
        · simp
    obtain ⟨c, hc⟩ := hr
    have he := radNode?_eq hc
    rw [he] at hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((hs | (hs | hs)) | hs) | hs
    · subst hs; exact .inl (by simp [hv])
    · exact .inl (ha s hs)
    · exact .inr (.inl hs)
    · exact .inr (.inr ⟨c, hs⟩)
    · exact .inl (by rw [hs, ← he]; exact h)
  | log b _ => intro h; simp [hv] at h

/-- **The `y`-coordinate vanishes** below which every radical atom over `a` has `c ∈ ℤ`. -/
theorem hv_snd_zero : ∀ t : Expr,
    (∀ s ∈ t.allSub, ∀ c, radNode? s = some (c, a) → c.den = 1) →
    ∀ h, hv a P t = some h → h.2 = 0 := by
  intro t
  induction t with
  | x | rat _ => intro _ h hh; simp [hv] at hh; subst hh; rfl
  | add b c ihb ihc =>
    intro hd h hh
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
    obtain ⟨u, hu, v, hv', rfl⟩ := hh
    have h1 := ihb (fun s hs => hd s (by simp [Expr.allSub, hs])) u hu
    have h2 := ihc (fun s hs => hd s (by simp [Expr.allSub, hs])) v hv'
    simp [h1, h2]
  | mul b c ihb ihc =>
    intro hd h hh
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
    obtain ⟨u, hu, v, hv', rfl⟩ := hh
    have h1 := ihb (fun s hs => hd s (by simp [Expr.allSub, hs])) u hu
    have h2 := ihc (fun s hs => hd s (by simp [Expr.allSub, hs])) v hv'
    simp [pmul, h1, h2]
  | neg b ihb =>
    intro hd h hh
    simp only [hv, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
    obtain ⟨u, hu, rfl⟩ := hh
    simp [ihb (fun s hs => hd s (by simp [Expr.allSub, hs])) u hu]
  | inv b ihb =>
    intro hd h hh
    simp only [hv, bind, Option.bind_eq_some_iff] at hh
    obtain ⟨u, hu, hh⟩ := hh
    split_ifs at hh
    simp only [pure, Option.some.injEq] at hh; subst hh
    simp [pinv, ihb (fun s hs => hd s (by simp [Expr.allSub, hs])) u hu]
  | zpow b k ihb =>
    intro hd h hh
    simp only [hv, bind, Option.bind_eq_some_iff] at hh
    obtain ⟨u, hu, hh⟩ := hh
    have h0 := ihb (fun s hs => hd s (by simp [Expr.allSub, hs])) u hu
    have hu' : u = (u.1, 0) := by ext <;> simp [h0]
    split_ifs at hh <;> simp only [pure, Option.some.injEq] at hh <;> subst hh
    · rw [hu', ppow_snd0]
    · have : pinv P u = ((pinv P u).1, 0) := by ext <;> simp [pinv, h0]
      rw [this, ppow_snd0]
  | exp b _ =>
    intro hd h hh
    simp only [hv] at hh
    rcases hrn : radNode? (.exp b) with _ | ⟨c, a'⟩
    · rw [hrn] at hh; cases hh
    · rw [hrn] at hh
      simp only at hh
      split_ifs at hh with ha'
      simp only [Option.some.injEq] at hh; subst hh; subst ha'
      have hc := hd _ (Expr.mem_allSub_self _) c hrn
      have : (c * 2).num % 2 = 0 := by
        have hc' : (c.num : ℚ) = c := Rat.coe_int_num_of_den_eq_one hc
        have h2 : c * 2 = ((c.num * 2 : ℤ) : ℚ) := by push_cast; rw [hc']
        rw [h2, Rat.num_intCast]; omega
      simp [ypow, this]
  | log b _ => intro _ h hh; simp [hv] at hh

end Facts

/-! ## Positions -/

theorem getElem?_subterms_posOf {e s : Expr} (hs : s ∈ e.subterms) :
    e.subterms[posOf e.subterms s]? = some s := getElem?_posOf hs

theorem posOf_lt_length {e s : Expr} (hs : s ∈ e.subterms) : posOf e.subterms s < e.subterms.length :=
  lt_of_getElem? (getElem?_posOf hs)

/-- **A descendant comes no later** in the subterm list. -/
theorem posOf_le_of_allSub {e : Expr} : ∀ {s : Expr}, s ∈ e.subterms → ∀ t ∈ s.allSub,
    posOf e.subterms t ≤ posOf e.subterms s := by
  intro s
  induction s with
  | x | rat _ => intro _ t ht; simp [Expr.allSub] at ht; subst ht; exact le_rfl
  | add b c ihb ihc | mul b c ihb ihc =>
    intro hs t ht
    have hp := posOf_lt_length hs
    have hg : e.subterms[posOf e.subterms _] = _ :=
      (List.getElem?_eq_some_iff.mp (getElem?_posOf hs)).2
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · have hb : b ∈ e.subterms := Expr.child_mem_subterms hs (by simp [Expr.children])
      have := posOf_child_lt hp (c := b) (by rw [hg]; simp [Expr.children])
      exact le_trans (ihb hb t ht) this.le
    · have hc : c ∈ e.subterms := Expr.child_mem_subterms hs (by simp [Expr.children])
      have := posOf_child_lt hp (c := c) (by rw [hg]; simp [Expr.children])
      exact le_trans (ihc hc t ht) this.le
    · exact le_rfl
  | neg b ihb | inv b ihb | zpow b _ ihb | exp b ihb | log b ihb =>
    intro hs t ht
    have hp := posOf_lt_length hs
    have hg : e.subterms[posOf e.subterms _] = _ :=
      (List.getElem?_eq_some_iff.mp (getElem?_posOf hs)).2
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · have hb : b ∈ e.subterms := Expr.child_mem_subterms hs (by simp [Expr.children])
      have := posOf_child_lt hp (c := b) (by rw [hg]; simp [Expr.children])
      exact le_trans (ihb hb t ht) this.le
    · exact le_rfl

end Risch.NonVac
