import Risch.Route.Run2
import Risch.Route.XYSound

/-!
# ADR 0017, T3: N1, the meaning lemma of `toXYk`

Signed off 2026-11-10 (ADR 0017, Appendix A). In an exp/log structure in which `e` is defined,
every radicand `aᵢ` of `toXYk e` occurs under a radical node `exp(c·log aᵢ)` with `c.den = 2`
(`mem_sqRadicands`), so `log aᵢ` is a subterm, `aᵢ ∈ P`, and `½·Lg aᵢ` lies in `A` (it is a
`ℤ`-combination of `c·Lg aᵢ` and `Lg aᵢ`: `inv_den_mem`). The values are `yᵢ = E(½·Lg aᵢ)` and
`ℓᵢ = Lg aᵢ` (`0` beyond the radicands); a radical node `exp(c·log aᵢ)` is `yᵢ^{2c}`
(`trk_eval`). Generation: the subterms' values are built from `X`, the `yᵢ` and the `ℓᵢ`
(`trk_mem`), and `yᵢ = E(½·Lg aᵢ)` lies in the field of the subterms' values (`expSub`).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.Sqrt
open scoped Differential

/-! ## The radicands -/

/-- `sqRadicands`' step, as a named function. -/
def sqStep (acc : Option (List Expr)) (s : Expr) : Option (List Expr) := do
  let cur ← acc
  match radNode? s with
  | some (c, a) =>
    if c.den = 1 then pure cur
    else if c.den = 2 then pure (if cur.contains a then cur else cur ++ [a])
    else none
  | none => pure cur

theorem sqRadicands_eq (e : Expr) : sqRadicands e = e.subterms.foldl sqStep (some []) := rfl

theorem sqStep_fold (Q : Expr → Prop) : ∀ (l : List Expr) (acc : Option (List Expr)),
    (∀ cur, acc = some cur → ∀ a ∈ cur, Q a) →
    (∀ s ∈ l, ∀ c a, radNode? s = some (c, a) → c.den = 2 → Q a) →
    ∀ cur, l.foldl sqStep acc = some cur → ∀ a ∈ cur, Q a
  | [], acc, h, _, cur, hc => by simpa using h cur hc
  | s :: l, acc, h, hs, cur, hc => by
    refine sqStep_fold Q l (sqStep acc s) ?_ (fun t ht => hs t (List.mem_cons_of_mem _ ht)) cur hc
    intro cur' hcur' a ha
    rcases acc with _ | acc0
    · simp [sqStep] at hcur'
    · have h0 := h acc0 rfl
      unfold sqStep at hcur'
      simp only [Option.bind_eq_bind, Option.bind_some] at hcur'
      rcases hr : radNode? s with _ | ⟨c, a'⟩
      · rw [hr] at hcur'; cases hcur'; exact h0 a ha
      · rw [hr] at hcur'
        simp only at hcur'
        split_ifs at hcur' with h1 h2 h3
        · cases hcur'; exact h0 a ha
        · cases hcur'; exact h0 a ha
        · obtain rfl := Option.some.inj hcur'
          rcases List.mem_append.mp ha with ha | ha
          · exact h0 a ha
          · simp at ha; subst ha; exact hs s (by simp) c a hr h2

/-- **The radicands' spec.** Each radicand occurs under a radical node with denominator `2`. -/
theorem mem_sqRadicands {e : Expr} {rads : List Expr} (h : sqRadicands e = some rads)
    {a : Expr} (ha : a ∈ rads) :
    ∃ s ∈ e.subterms, ∃ c, radNode? s = some (c, a) ∧ c.den = 2 := by
  rw [sqRadicands_eq] at h
  exact sqStep_fold (fun a => ∃ s ∈ e.subterms, ∃ c, radNode? s = some (c, a) ∧ c.den = 2)
    e.subterms (some []) (by intro cur hc a ha; cases hc; simp at ha)
    (fun s hs c a hr hd => ⟨s, hs, c, hr, hd⟩) rads h a ha

/-! ## The translation's value -/

section Eval

variable {L : Type u} [Field L] [Differential L]

omit [Differential L] in
theorem zpowXYk_eval (x : L) (y : ℕ → L) (v : XYkExpr) (k : ℤ) :
    (zpowXYk v k).eval x y = v.eval x y ^ k := by
  unfold zpowXYk
  split_ifs with hk
  · simp only [XYkExpr.eval]
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · simp only [XYkExpr.eval]
    rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem idxOf?_spec {rads : List Expr} {a : Expr} {i : ℕ} (h : rads.idxOf? a = some i) :
    ∃ hi : i < rads.length, rads[i] = a := by
  obtain ⟨hi, h1, -⟩ := List.idxOf?_eq_some_iff.mp h
  exact ⟨hi, h1⟩

/-- `trk`'s exp case: a radical node with `a` at index `i` and `2c ∈ ℤ`. -/
theorem trk_exp {rads : List Expr} {b : Expr} {v : XYkExpr} (h : trk rads (.exp b) = some v) :
    ∃ c a i, b = .mul (.rat c) (.log a) ∧ rads.idxOf? a = some i ∧ (2 * c).den = 1 ∧
      v = zpowXYk (.y i) (2 * c).num := by
  unfold trk at h
  split at h
  · next c a hr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, h⟩ := h
    split_ifs at h with h2
    cases h
    have := radNode?_eq hr
    cases this
    exact ⟨c, a, i, rfl, hi, h2, rfl⟩
  · cases h

theorem two_c_num {c : ℚ} (h : (2 * c).den = 1) : (((2 * c).num : ℤ) : ℚ) = 2 * c := by
  have := Rat.num_div_den (2 * c)
  rw [h, Nat.cast_one, div_one] at this
  exact this

variable [CharZero L] (S : ExpLog L) (X : L)

/-- The square root's exponent `½·Lg a`. -/
noncomputable def halfLg (a : Expr) : L := ((((2 : ℚ))⁻¹ : ℚ) : L) * S.Lg (a.eval S X)

/-- The translation preserves values, given `yᵢ = E(½·Lg aᵢ)` with `½·Lg aᵢ ∈ A`. -/
theorem trk_eval (rads : List Expr) (y : ℕ → L)
    (hy : ∀ i (hi : i < rads.length), halfLg S X rads[i] ∈ S.A ∧ y i = S.E (halfLg S X rads[i])) :
    ∀ (e : Expr) (v : XYkExpr), trk rads e = some v → v.eval X y = e.eval S X := by
  intro e
  induction e with
  | x => intro v h; cases h; rfl
  | rat q => intro v h; cases h; rfl
  | add a b iha ihb =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    simp only [XYkExpr.eval, Expr.eval, iha va ha, ihb vb hb]
  | mul a b iha ihb =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    simp only [XYkExpr.eval, Expr.eval, iha va ha, ihb vb hb]
  | neg a iha =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    simp only [XYkExpr.eval, Expr.eval, iha va ha]
  | inv a iha =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    simp only [XYkExpr.eval, Expr.eval, iha va ha]
  | zpow a k iha =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    rw [zpowXYk_eval, iha va ha]; rfl
  | exp b _ =>
    intro v h
    obtain ⟨c, a, i, rfl, hi, h2, rfl⟩ := trk_exp h
    obtain ⟨hil, hia⟩ := idxOf?_spec hi
    obtain ⟨hA, hyi⟩ := hy i hil
    rw [hia] at hA hyi
    rw [zpowXYk_eval]
    simp only [XYkExpr.eval, hyi]
    rw [← E_zsmul S hA]
    simp only [Expr.eval, halfLg]
    congr 1
    have h2c : (((2 * c).num : ℤ) : L) = 2 * (c : L) := by
      have := congrArg (fun r : ℚ => (r : L)) (two_c_num h2); push_cast at this; exact this
    rw [h2c]; push_cast; field_simp
  | log a _ => intro v h; cases h

end Eval

/-! ## Generation -/

section Gen

variable {L : Type u} [Field L] [Differential L]

omit [Differential L] in
theorem zpowXYk_mem (K : Subfield L) (x : L) (y : ℕ → L) (v : XYkExpr) (k : ℤ)
    (hv : v.eval x y ∈ K) : (zpowXYk v k).eval x y ∈ K := by
  rw [zpowXYk_eval]; exact K.zpow_mem hv k

/-- An `exp`/`log`-free expression's subterms have values in every subfield containing `X`. -/
theorem plain_mem (S : ExpLog L) (X : L) (K : Subfield L) (hX : X ∈ K) :
    ∀ (a : Expr) (av : Lvl 0), toLvl0 (some (Lvl.x 0)) (fun _ => none) a = some av →
      ∀ s ∈ a.subterms, s.eval S X ∈ K := by
  intro a
  induction a with
  | x =>
    intro _ _ s hs
    rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs; exact hX
  | rat q =>
    intro _ _ s hs
    rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs
    simp only [Expr.eval]; exact SubfieldClass.ratCast_mem K q
  | add a b iha ihb =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    have h1 := iha va ha; have h2 := ihb vb hb
    intro s hs
    rcases Expr.mem_subterms_add.mp hs with rfl | hs | hs
    · exact K.add_mem (h1 _ (ExprSub.mem_self _)) (h2 _ (ExprSub.mem_self _))
    · exact h1 s hs
    · exact h2 s hs
  | mul a b iha ihb =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    have h1 := iha va ha; have h2 := ihb vb hb
    intro s hs
    rcases Expr.mem_subterms_mul.mp hs with rfl | hs | hs
    · exact K.mul_mem (h1 _ (ExprSub.mem_self _)) (h2 _ (ExprSub.mem_self _))
    · exact h1 s hs
    · exact h2 s hs
  | neg a iha =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    have h1 := iha va ha
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .neg z) (by rfl)).mp hs with rfl | hs
    · exact K.neg_mem (h1 _ (ExprSub.mem_self _))
    · exact h1 s hs
  | inv a iha =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, -⟩ := h
    have h1 := iha va ha
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .inv z) (by rfl)).mp hs with rfl | hs
    · exact K.inv_mem (h1 _ (ExprSub.mem_self _))
    · exact h1 s hs
  | zpow a k iha =>
    intro av h; unfold toLvl0 at h
    simp only [Option.orElse, bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, -⟩ := h
    have h1 := iha va ha
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .zpow z k) (by rfl)).mp hs with rfl | hs
    · exact K.zpow_mem (h1 _ (ExprSub.mem_self _)) k
    · exact h1 s hs
  | exp a _ => intro av h; unfold toLvl0 at h; cases h
  | log a _ => intro av h; unfold toLvl0 at h; cases h

variable [CharZero L] (S : ExpLog L) (X : L)

/-- **Generation, one way:** every subterm's value of a translated expression lies in every
subfield containing `X`, the `yᵢ = E(½·Lg aᵢ)`, the `Lg aᵢ` and the radicands' subterms'
values. -/
theorem trk_mem (rads : List Expr) (y : ℕ → L) (K : Subfield L) (hX : X ∈ K)
    (hy : ∀ i (hi : i < rads.length), halfLg S X rads[i] ∈ S.A ∧ y i = S.E (halfLg S X rads[i]))
    (hyK : ∀ i < rads.length, y i ∈ K)
    (hℓK : ∀ a ∈ rads, S.Lg (a.eval S X) ∈ K)
    (haK : ∀ a ∈ rads, ∀ s ∈ a.subterms, s.eval S X ∈ K) :
    ∀ (e : Expr) (v : XYkExpr), trk rads e = some v → ∀ s ∈ e.subterms, s.eval S X ∈ K := by
  intro e
  induction e with
  | x => intro v _ s hs; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs; exact hX
  | rat q =>
    intro v _ s hs; rw [Expr.mem_subterms] at hs; simp [Expr.allSub] at hs; subst hs
    simp only [Expr.eval]; exact SubfieldClass.ratCast_mem K q
  | add a b iha ihb =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    have h1 := iha va ha; have h2 := ihb vb hb
    intro s hs
    rcases Expr.mem_subterms_add.mp hs with rfl | hs | hs
    · exact K.add_mem (h1 _ (ExprSub.mem_self _)) (h2 _ (ExprSub.mem_self _))
    · exact h1 s hs
    · exact h2 s hs
  | mul a b iha ihb =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    have h1 := iha va ha; have h2 := ihb vb hb
    intro s hs
    rcases Expr.mem_subterms_mul.mp hs with rfl | hs | hs
    · exact K.mul_mem (h1 _ (ExprSub.mem_self _)) (h2 _ (ExprSub.mem_self _))
    · exact h1 s hs
    · exact h2 s hs
  | neg a iha =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    have h1 := iha va ha
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .neg z) (by rfl)).mp hs with rfl | hs
    · exact K.neg_mem (h1 _ (ExprSub.mem_self _))
    · exact h1 s hs
  | inv a iha =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    have h1 := iha va ha
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .inv z) (by rfl)).mp hs with rfl | hs
    · exact K.inv_mem (h1 _ (ExprSub.mem_self _))
    · exact h1 s hs
  | zpow a k iha =>
    intro v h
    simp only [trk, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    have h1 := iha va ha
    intro s hs
    rcases (Expr.mem_subterms_unary (f := fun z => .zpow z k) (by rfl)).mp hs with rfl | hs
    · exact K.zpow_mem (h1 _ (ExprSub.mem_self _)) k
    · exact h1 s hs
  | exp b _ =>
    intro v h
    have hval := trk_eval S X rads y hy _ v h
    obtain ⟨c, a, i, rfl, hi, h2, rfl⟩ := trk_exp h
    obtain ⟨hil, hia⟩ := idxOf?_spec hi
    have ha : a ∈ rads := hia ▸ List.getElem_mem hil
    intro s hs
    rw [Expr.mem_subterms] at hs
    simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · subst hs; simp only [Expr.eval]; exact SubfieldClass.ratCast_mem K c
    · rcases hs with hs | hs
      · exact haK a ha s (Expr.mem_subterms.mpr hs)
      · subst hs; exact hℓK a ha
    · subst hs; simp only [Expr.eval]
      exact K.mul_mem (SubfieldClass.ratCast_mem K c) (hℓK a ha)
    · subst hs; rw [← hval, zpowXYk_eval]
      exact K.zpow_mem (hyK i hil) _
  | log a _ => intro v h; cases h

end Gen

/-! ## N1 -/

section N1

variable {L : Type u} [Field L] [Differential L]

/-- The radicands' facts: `log a` and `a` are subterms, `a ∈ P`, and `½·Lg a ∈ A` with
`E(½·Lg a)` in the field of the subterms' values (`c·Lg a` and `Lg a` are, and `1/2` is a
`ℤ`-combination of `c` and `1`). -/
theorem sqRad_facts [CharZero L] (S : ExpLog L) (X : L) {e : Expr} {rads : List Expr}
    (hrads : sqRadicands e = some rads) (hdef : e.Defined S X) :
    ∀ a ∈ rads, Expr.log a ∈ e.subterms ∧ a ∈ e.subterms ∧ a.eval S X ∈ S.P ∧
      halfLg S X a ∈ S.A ∧ S.E (halfLg S X a) ∈ subField S X e := by
  set F := subField S X e with hF
  intro a ha
  obtain ⟨s, hs, c, hr, hden⟩ := mem_sqRadicands hrads ha
  have hse := radNode?_eq hr
  have hlog : Expr.log a ∈ e.subterms := by
    refine ExprSub.mem_trans hs ?_
    rw [hse, Expr.mem_subterms]; simp [Expr.allSub]
  have haS : a ∈ e.subterms :=
    ExprSub.mem_trans hlog (ExprSub.child_mem (by simp [Expr.children]))
  have haP : a.eval S X ∈ S.P := localOK_of_mem hdef hlog
  set ℓa := S.Lg (a.eval S X)
  have hℓA : ℓa ∈ S.A := S.Lg_mem _ haP
  have hcm : c ∈ expSub S ℓa F := by
    have hok := localOK_of_mem hdef hs
    rw [hse] at hok
    refine (mem_expSub S).mpr ⟨by simpa [Expr.LocalOK, Expr.eval] using hok, ?_⟩
    have := subterm_mem_subField S X hs
    rw [hse] at this
    simpa [Expr.eval] using this
  have h1m : (1 : ℚ) ∈ expSub S ℓa F := by
    refine (mem_expSub S).mpr ⟨by simpa using hℓA, ?_⟩
    simp only [Rat.cast_one, one_mul]
    rw [S.E_Lg _ haP]
    exact subterm_mem_subField S X haS
  have h2 := (mem_expSub S).mp (inv_den_mem _ hcm h1m)
  rw [hden] at h2
  exact ⟨hlog, haS, haP, by simpa [halfLg] using h2.1, by simpa [halfLg] using h2.2⟩

/-- **N1, with the values named.** `yᵢ = E(½·Lg aᵢ)` and `ℓᵢ = Lg aᵢ` for the radicands `aᵢ`
(`0` beyond them), with the facts N1 states, and `½·Lg aᵢ ∈ A`. -/
theorem toXYk_sound_explicit [CharZero L] (e : Expr) (p : XYkProblem) (hp : toXYk e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y ℓ : ℕ → L),
      (∀ i, p.P.length ≤ i → y i = 0 ∧ ℓ i = 0) ∧
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → y i ^ 2 = ev (p.P.getD i 1)) ∧
      (∀ i < p.P.length, y i ≠ 0) ∧
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X →
        ev (p.P.getD i 1) ≠ 0 ∧ (ℓ i)′ = Differential.logDeriv (ev (p.P.getD i 1))) ∧
      p.src.eval X y = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length))) ∧
      (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  unfold toXYk at hp
  simp only [bind, Option.bind_eq_some_iff] at hp
  obtain ⟨rads, hrads, hp⟩ := hp
  split_ifs at hp with hlt
  simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
  obtain ⟨P, hP, src, hsrc, rfl⟩ := hp
  obtain ⟨hlen, hget⟩ := mapM_getElem? _ rads P hP
  simp only
  rw [hlen]
  -- the radicands' facts
  have hrad := sqRad_facts S X hrads hdef
  -- the values
  let y : ℕ → L := fun i => if i < rads.length then S.E (halfLg S X (rads.getD i .x)) else 0
  let ℓ : ℕ → L := fun i => if i < rads.length then S.Lg ((rads.getD i .x).eval S X) else 0
  have hgetD : ∀ i (hi : i < rads.length), rads.getD i .x = rads[i] := by
    intro i hi; simp [List.getD_eq_getElem?_getD, hi]
  have hy : ∀ i (hi : i < rads.length), halfLg S X rads[i] ∈ S.A ∧
      y i = S.E (halfLg S X rads[i]) := by
    intro i hi
    refine ⟨(hrad _ (List.getElem_mem hi)).2.2.2.1, ?_⟩
    simp only [y, hi, ↓reduceIte, hgetD i hi]
  -- the radicands' values
  have hPi : ∀ i (hi : i < rads.length), ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X →
      ev (P.getD i 1) = rads[i].eval S X := by
    intro i hi ev hx
    have hPi := hget i
    rw [List.getElem?_eq_getElem hi, Option.bind_some] at hPi
    obtain ⟨av, hav⟩ : ∃ av, toLvl0 (some (Lvl.x 0)) (fun _ => none) rads[i] = some av := by
      rcases h : toLvl0 (some (Lvl.x 0)) (fun _ => none) rads[i] with _ | av
      · rw [h] at hPi
        have : i < P.length := by rw [hlen]; exact hi
        rw [List.getElem?_eq_getElem this] at hPi; cases hPi
      · exact ⟨av, rfl⟩
    rw [hav] at hPi
    have hPg : P.getD i 1 = av := by
      rw [List.getD_eq_getElem?_getD, hPi]; rfl
    rw [hPg]
    exact toLvl0_eval S X ev (some (Lvl.x 0)) (fun _ => none)
      (fun w hw => by cases hw; exact hx) rads[i] av (fun _ _ _ h => by cases h) hav
  refine ⟨y, ℓ, fun i hi => by simp [y, ℓ, not_lt.mpr hi], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `yᵢ² = Pᵢ(X)`
    intro i hi ev hx
    obtain ⟨hA, hyi⟩ := hy i hi
    obtain ⟨-, -, haP, -, -⟩ := hrad _ (List.getElem_mem hi)
    rw [hyi, hPi i hi ev hx, sq, ← S.E_add _ hA _ hA,
      show halfLg S X rads[i] + halfLg S X rads[i] = S.Lg (rads[i].eval S X) by
        simp only [halfLg]; push_cast; ring,
      S.E_Lg _ haP]
  · intro i hi
    obtain ⟨hA, hyi⟩ := hy i hi
    rw [hyi]; exact S.P_ne_zero _ (S.E_mem _ hA)
  · intro i hi ev hx
    obtain ⟨-, -, haP, -, -⟩ := hrad _ (List.getElem_mem hi)
    rw [hPi i hi ev hx]
    refine ⟨S.P_ne_zero _ haP, ?_⟩
    simp only [ℓ, hi, ↓reduceIte, hgetD i hi]
    rw [S.deriv_Lg haP]; rfl
  · exact trk_eval S X rads y hy e src hsrc
  · -- generation, one way
    set K := Subfield.closure (insert X (y '' Set.Iio rads.length ∪ ℓ '' Set.Iio rads.length))
    have hXK : X ∈ K := Subfield.subset_closure (Set.mem_insert _ _)
    have hyK : ∀ i < rads.length, y i ∈ K := fun i hi =>
      Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inl ⟨i, hi, rfl⟩))
    have hℓK : ∀ a ∈ rads, S.Lg (a.eval S X) ∈ K := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have : ℓ i = S.Lg (rads[i].eval S X) := by simp [ℓ, hi]
      rw [← this]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨i, hi, rfl⟩))
    have haK : ∀ a ∈ rads, ∀ s ∈ a.subterms, s.eval S X ∈ K := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hPi' := hget i
      rw [List.getElem?_eq_getElem hi, Option.bind_some] at hPi'
      rcases h : toLvl0 (some (Lvl.x 0)) (fun _ => none) rads[i] with _ | av
      · rw [h] at hPi'
        have : i < P.length := by rw [hlen]; exact hi
        rw [List.getElem?_eq_getElem this] at hPi'; cases hPi'
      · exact plain_mem S X K hXK _ av h
    exact trk_mem S X rads y K hXK hy hyK hℓK haK e src hsrc
  · -- generation, the other way
    rintro z (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hi' : i < rads.length := hi
      rw [(hy i hi').2]
      exact (hrad _ (List.getElem_mem hi')).2.2.2.2
    · have hi' : i < rads.length := hi
      have : ℓ i = (Expr.log rads[i]).eval S X := by simp [ℓ, hi', Expr.eval]
      rw [this]
      exact subterm_mem_subField S X (hrad _ (List.getElem_mem hi')).1

/-- **N1 (the meaning lemma of `toXYk`; K1's analogue).** In every exp/log structure in which `e`
is defined there are square roots `yᵢ` and log values `ℓᵢ` with: `yᵢ² = Pᵢ(X)`, `yᵢ ≠ 0`,
`ℓᵢ′ = logDeriv Pᵢ(X)`; the source's value is `e`'s; every subterm's value lies in the field
generated by `X`, the `yᵢ` and the `ℓᵢ`; and the `yᵢ`, `ℓᵢ` lie in the field generated by `X`
and the subterms' values. -/
theorem toXYk_sound [CharZero L] (e : Expr) (p : XYkProblem) (hp : toXYk e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y ℓ : ℕ → L),
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → y i ^ 2 = ev (p.P.getD i 1)) ∧
      (∀ i < p.P.length, y i ≠ 0) ∧
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X →
        ev (p.P.getD i 1) ≠ 0 ∧ (ℓ i)′ = Differential.logDeriv (ev (p.P.getD i 1))) ∧
      p.src.eval X y = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length))) ∧
      (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  obtain ⟨y, ℓ, -, h⟩ := toXYk_sound_explicit e p hp S X hdef
  exact ⟨y, ℓ, h⟩

end N1

end Risch.Route
