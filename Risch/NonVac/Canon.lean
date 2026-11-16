import Risch.NonVac.Pair
import Risch.NonVac.G0Verdict
import Risch.Hyp.Defs
import Risch.Route.XYLemmas

/-!
# ADR 0030 F7, R2: the routes' class, read as pairs

On routes `hyp`/`hypB`/`hypK` (route `g0`, `n = 2`, a radicand `a` with value `P`), Hyp's `toH`
evaluates the source in `ℚ(x)[y]/(y² − P)`. Here:

* `hv a P`: the same evaluation, on `Expr` directly, as pairs `(A, B) = A + B·y` (the pair algebra
  of `Pair.lean` with `g = P`). The radical atoms `exp(c·log a)` are `y^{2c}` (`ypow`).
* `hv_of_toH`: on the route's table, `toH P (tr env s) = some h` gives `hv s = some (h.a, h.b)`.
* `ypow`'s closed form, and `toH_zpowXY_y`.
-/

namespace Risch.NonVac

open Risch Risch.Build Risch.Route Risch.Hyp Risch.G0

/-! ## `y^j` -/

section Ypow

variable (P : Lvl 0)

/-- `y^j` as a pair, `y² = P`: `P^{j/2}` for even `j`, `P^{⌊j/2⌋}·y` for odd `j`. -/
def ypow (j : ℤ) : Lvl 0 × Lvl 0 :=
  if j % 2 = 0 then (P ^ (j / 2), 0) else (0, P ^ (j / 2))

theorem ppow_y (m : ℕ) : ppow P ((0, 1) : Lvl 0 × Lvl 0) m =
    if m % 2 = 0 then (P ^ (m / 2), 0) else (0, P ^ (m / 2)) := by
  induction m with
  | zero => simp [ppow]
  | succ m ih =>
    rw [ppow, ih]
    rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have h1 : (i + i) % 2 = 0 := by omega
      have h2 : (i + i + 1) % 2 = 1 := by omega
      have h3 : (i + i + 1) / 2 = (i + i) / 2 := by omega
      rw [if_pos h1, if_neg (by omega), h3]
      simp only [pmul]; ext <;> simp
    · have h1 : (2 * i + 1) % 2 = 1 := by omega
      have h2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      have h3 : (2 * i + 1 + 1) / 2 = (2 * i + 1) / 2 + 1 := by omega
      rw [if_neg (by omega), if_pos h2, h3]
      simp only [pmul]; ext <;> simp [pow_succ]

theorem ypow_nat (m : ℕ) : ypow P (m : ℤ) = ppow P ((0, 1) : Lvl 0 × Lvl 0) m := by
  rw [ppow_y, ypow]
  have hm : ((m : ℤ) % 2 = 0) ↔ m % 2 = 0 := by omega
  have hd : (m : ℤ) / 2 = ((m / 2 : ℕ) : ℤ) := by omega
  by_cases h : m % 2 = 0
  · rw [if_pos (hm.mpr h), if_pos h, hd, zpow_natCast]
  · rw [if_neg (fun h' => h (hm.mp h')), if_neg h, hd, zpow_natCast]

theorem pnrm_y : pnrm P ((0, 1) : Lvl 0 × Lvl 0) = -P := by simp [pnrm]

/-- `y^{−m} = (yᵐ)⁻¹`. -/
theorem ypow_neg (hP : P ≠ 0) (m : ℕ) :
    ypow P (-(m : ℤ)) = pinv P (ppow P ((0, 1) : Lvl 0 × Lvl 0) m) := by
  rw [ppow_y]
  rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have h1 : (i + i) % 2 = 0 := by omega
    have h2 : (-((i + i : ℕ) : ℤ)) % 2 = 0 := by omega
    have h3 : (-((i + i : ℕ) : ℤ)) / 2 = -(i : ℤ) := by omega
    have h4 : (i + i) / 2 = i := by omega
    simp only [ypow, h1, h2, h3, h4, if_true, pinv, pnrm]
    ext
    · simp only; rw [zpow_neg, zpow_natCast]; field_simp; ring
    · simp
  · have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : ¬ ((-((2 * i + 1 : ℕ) : ℤ)) % 2 = 0) := by omega
    have h3 : (-((2 * i + 1 : ℕ) : ℤ)) / 2 = -((i : ℤ) + 1) := by omega
    have h4 : (2 * i + 1) / 2 = i := by omega
    simp only [ypow, h1, h2, h3, h4, if_false, pinv, pnrm, one_ne_zero]
    ext
    · simp
    · simp only; rw [zpow_neg, zpow_add₀ hP, zpow_natCast, zpow_one]
      have : P ^ i ≠ 0 := pow_ne_zero _ hP
      field_simp; ring

/-- `toH` of `zpowXY y j` is `ypow j`. -/
theorem toH_zpowXY_y (hP : P ≠ 0) (j : ℤ) :
    ∃ h, toH P (zpowXY .y j) = some h ∧ (h.a, h.b) = ypow P j := by
  have hpowH : ∀ m : ℕ, ∃ h, toH P (.pow .y m) = some h ∧
      (h.a, h.b) = ppow P ((0, 1) : Lvl 0 × Lvl 0) m := by
    intro m
    refine ⟨HElt.pow P ⟨0, 1⟩ m, by simp [toH], ?_⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [HElt.pow, HElt.mul, ppow, pmul] at ih ⊢
      rw [← ih]
  unfold zpowXY
  split_ifs with hj
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨h, h1, h2⟩ := hpowH m
    exact ⟨h, by simpa using h1, by rw [h2, ypow_nat]⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -(m : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hm
    have hm0 : (-(-(m : ℤ))).toNat = m := by omega
    obtain ⟨h, h1, h2⟩ := hpowH m
    have hn : h.a ^ 2 - h.b ^ 2 * P ≠ 0 := by
      have := pnrm_pow P ((0, 1) : Lvl 0 × Lvl 0) m
      rw [← h2, pnrm_y] at this
      simp only [pnrm] at this
      rw [this]; exact pow_ne_zero _ (neg_ne_zero.mpr hP)
    refine ⟨⟨h.a / (h.a ^ 2 - h.b ^ 2 * P), -h.b / (h.a ^ 2 - h.b ^ 2 * P)⟩, ?_, ?_⟩
    · rw [hm0]
      have hh' : toH P (.inv (.pow .y m)) = (toH P (.pow .y m)).bind (HElt.inv? P) := rfl
      rw [hh', h1]
      simp [HElt.inv?, hn]
    · rw [ypow_neg P hP, ← h2]; rfl

end Ypow

/-! ## `hv`: the source's value as a pair -/

/-- **The source's value**, on `Expr`, as a pair `A + B·y` (`y² = P`): Hyp's `toH ∘ tr` with the
checker's order for negative powers (the inverse first). The radical atoms `exp(c·log a)` are
`y^{2c}`; every other `exp`/`log` node has no value. -/
def hv (a : Expr) (P : Lvl 0) : Expr → Option (Lvl 0 × Lvl 0)
  | .x => some (Lvl.x 0, 0)
  | .rat q => some ((q : Lvl 0), 0)
  | .add b c => do
      let u ← hv a P b
      let v ← hv a P c
      pure (u.1 + v.1, u.2 + v.2)
  | .mul b c => do pure (pmul P (← hv a P b) (← hv a P c))
  | .neg b => do
      let u ← hv a P b
      pure (-u.1, -u.2)
  | .inv b => do
      let u ← hv a P b
      if pnrm P u = 0 then none else pure (pinv P u)
  | .zpow b k => do
      let u ← hv a P b
      if 0 ≤ k then pure (ppow P u k.toNat)
      else if pnrm P u = 0 then none else pure (ppow P (pinv P u) k.natAbs)
  | e@(.exp _) =>
      match radNode? e with
      | some (c, a') => if a' = a then some (ypow P (c * 2).num) else none
      | none => none
  | .log _ => none

/-- **The bridge.** On a table whose entries are radical atoms over `a` (`y^{2c}`) or generators,
`toH P (tr env s) = some h` gives `hv s = some (h.a, h.b)`. -/
theorem hv_of_toH {a : Expr} {P : Lvl 0} (hP : P ≠ 0) {env : List (Expr × XYExpr)}
    (henv : ∀ s v, env.lookup s = some v →
      (∃ c, radNode? s = some (c, a) ∧ v = zpowXY .y (c * 2).num) ∨ ∃ i, v = .gen i) :
    ∀ (s : Expr) (t : XYExpr) (h : HElt), tr env s = some t → toH P t = some h →
      hv a P s = some (h.a, h.b) := by
  intro s
  -- the table's entries
  have hlook : ∀ (s : Expr) (v : XYExpr) (h : HElt), env.lookup s = some v → toH P v = some h →
      hv a P s = some (h.a, h.b) := by
    intro s v h hl hh
    rcases henv s v hl with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨h', h1, h2⟩ := toH_zpowXY_y P hP (c * 2).num
      rw [h1, Option.some.injEq] at hh; subst hh
      have hs := radNode?_eq hc; subst hs
      simp only [hv, radNode?, if_true, h2]
    · simp [toH] at hh
  induction s with
  | x =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · cases ht; simp [toH] at hh; subst hh; rfl
  | rat q =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · cases ht; simp [toH] at hh; subst hh; rfl
  | add b c ihb ihc =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
      obtain ⟨tb, htb, tc, htc, rfl⟩ := ht
      simp only [toH, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
      obtain ⟨hb, hhb, hc, hhc, rfl⟩ := hh
      simp [hv, ihb tb hb htb hhb, ihc tc hc htc hhc, HElt.add]
  | mul b c ihb ihc =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
      obtain ⟨tb, htb, tc, htc, rfl⟩ := ht
      simp only [toH, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
      obtain ⟨hb, hhb, hc, hhc, rfl⟩ := hh
      simp [hv, ihb tb hb htb hhb, ihc tc hc htc hhc, HElt.mul, pmul]
  | neg b ihb =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
      obtain ⟨tb, htb, rfl⟩ := ht
      simp only [toH, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hh
      obtain ⟨hb, hhb, rfl⟩ := hh
      simp [hv, ihb tb hb htb hhb, HElt.neg]
  | inv b ihb =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
      obtain ⟨tb, htb, rfl⟩ := ht
      simp only [toH, bind, Option.bind_eq_some_iff] at hh
      obtain ⟨hb, hhb, hh⟩ := hh
      simp only [HElt.inv?] at hh
      split_ifs at hh with hn
      cases hh
      have hn' : pnrm P (hb.a, hb.b) ≠ 0 := by simpa [pnrm] using hn
      simp only [hv, ihb tb hb htb hhb, bind, Option.bind_some, if_neg hn', pure]
      rfl
  | zpow b k ihb =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
      obtain ⟨tb, htb, rfl⟩ := ht
      have hpowH : ∀ (m : ℕ) (hm : HElt), toH P (.pow tb m) = some hm →
          ∃ hb, toH P tb = some hb ∧ (hm.a, hm.b) = ppow P (hb.a, hb.b) m := by
        intro m hm h1
        simp only [toH, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1
        obtain ⟨hb, hhb, rfl⟩ := h1
        refine ⟨hb, hhb, ?_⟩
        induction m with
        | zero => rfl
        | succ m ih => simp only [HElt.pow, HElt.mul, ppow, pmul] at ih ⊢; rw [← ih]
      unfold zpowXY at hh
      split_ifs at hh with hk
      · obtain ⟨hb, hhb, he⟩ := hpowH _ _ hh
        simp [hv, ihb tb hb htb hhb, hk, he]
      · have hh' : (toH P (.pow tb (-k).toNat)).bind (HElt.inv? P) = some h := hh
        obtain ⟨hm, hhm, hh⟩ := Option.bind_eq_some_iff.mp hh'
        obtain ⟨hb, hhb, he⟩ := hpowH _ _ hhm
        simp only [HElt.inv?] at hh
        split_ifs at hh with hn
        cases hh
        have hm1 : (-k).toNat = k.natAbs := by omega
        rw [hm1] at he
        have hnm : pnrm P (hm.a, hm.b) ≠ 0 := by simpa [pnrm] using hn
        have hnb : pnrm P (hb.a, hb.b) ≠ 0 := by
          rw [he, pnrm_pow] at hnm; exact fun h0 => hnm (by rw [h0, zero_pow (by omega)])
        rw [hv, ihb tb hb htb hhb]
        simp only [bind, Option.bind_some, hk, if_false, hnb, pure, Option.some.injEq]
        rw [ppow_pinv P _ hnb, ← he]; rfl
  | exp b _ =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · cases ht
  | log b _ =>
    intro t h ht hh; unfold tr at ht; split at ht
    · next w hw => cases ht; exact hlook _ _ _ hw hh
    · cases ht

end Risch.NonVac
