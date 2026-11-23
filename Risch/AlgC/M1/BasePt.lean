import Risch.AlgC.M1.Scope
import Risch.G5.Defs
import Risch.G5.GoodPrime

/-!
# ADR 0054 stage M1f: **M1-D23** the fixed-rule base point and **M1-D3ᵇ** the scope `S1b`

D5's fallback (review M-3 (d); the lead's decision after the TD-S spike, 2026-11-22): `basePt` is
the first `x₀ ∈ [0, 1, −1, 2, −2]` with `T(x₀)` a nonzero `n`-th power `y₀ⁿ` in `ℚ` and `(x₀, y₀)`
not a Weierstrass point, computed from the input by a fixed rule (rule 9c). Texts verbatim from
Appendix A. Also the order search's fuel `ordFuel`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.G5

/-- The integer `n`-th root, if `a` is a perfect `n`-th power (binary search). -/
def iroot (n a : ℕ) : Option ℕ :=
  let rec go (lo hi : ℕ) : ℕ → ℕ
    | 0 => lo
    | fuel + 1 => if hi ≤ lo + 1 then lo else
        let mid := (lo + hi) / 2
        if mid ^ n ≤ a then go mid hi fuel else go lo mid fuel
  let r := go 0 (a + 1) (Nat.log2 (a + 1) + 2)
  if r ^ n = a then some r else none

/-- A rational `n`-th root (`n ≥ 1`), if one exists. -/
def ratRoot (n : ℕ) (q : ℚ) : Option ℚ :=
  if q < 0 then
    if n % 2 = 1 then (ratRoot.pos n (-q)).map (- ·) else none
  else ratRoot.pos n q
where pos (n : ℕ) (q : ℚ) : Option ℚ :=
  match iroot n q.num.toNat, iroot n q.den with
  | some a, some b => some ((a : ℚ) / b)
  | _, _ => none

/-- **M1-D23. The fixed-rule base point:** the first `x₀ ∈ [0, 1, −1, 2, −2]` with `T(x₀)` a
nonzero `n`-th power `y₀ⁿ` in `ℚ` and `(x₀, y₀)` not a Weierstrass point (`nonWeier5`). -/
def basePt (C : Curve) : Option (ℚ × ℚ) :=
  match superF C with
  | some T => ([0, 1, -1, 2, -2] : List ℚ).firstM fun x₀ =>
      if T.eval x₀ = 0 then none else
        (ratRoot C.n (T.eval x₀)).bind fun y₀ =>
          if nonWeier5 C.n T x₀ y₀ then some (x₀, y₀) else none
  | none => none

/-- **M1-D3ᵇ. The fallback scope** (used only if TD-S fails; decidable on the input, R1). -/
def S1b (inp : AlgInput) : Prop := S1 inp ∧ (basePt inp.C).isSome = true

/-- The fuel for the order search: `(n·(p^g + 1) + n)^g`. That it bounds the order of every
degree-0 reduced class is `ordFuel_bound` (amendment E item 7), which M1-S10 relies on. -/
def ordFuel (p n d : ℕ) : ℕ := (n * (p ^ supGenus n d + 1) + n) ^ supGenus n d

/-! ### `basePt`'s soundness (amendment E, review L-1) -/

lemma iroot_pow {n a r : ℕ} (h : iroot n a = some r) : r ^ n = a := by
  unfold iroot at h
  dsimp only at h
  split_ifs at h with h1
  · cases h; exact h1

lemma ratRoot_pos_pow {n : ℕ} {q y : ℚ} (hq : 0 ≤ q) (h : ratRoot.pos n q = some y) : y ^ n = q := by
  unfold ratRoot.pos at h
  split at h
  · rename_i a b ha hb
    cases h
    have h1 := iroot_pow ha
    have h2 := iroot_pow hb
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, h1, h2]
    have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
    rw [hnum]; exact Rat.num_div_den q
  · cases h

lemma ratRoot_pow {n : ℕ} {q y : ℚ} (h : ratRoot n q = some y) : y ^ n = q := by
  unfold ratRoot at h
  split_ifs at h with hq hn
  · obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 h
    have := ratRoot_pos_pow (by linarith) hy'
    rw [Odd.neg_pow (Nat.odd_iff.2 hn), this, neg_neg]
  · exact ratRoot_pos_pow (not_lt.1 hq) h

lemma firstM_some {α β : Type} (g : α → Option β) : ∀ (l : List α) (b : β),
    l.firstM g = some b → ∃ a ∈ l, g a = some b
  | [], b, h => by simp [List.firstM] at h
  | a :: l, b, h => by
    simp only [List.firstM] at h
    cases ha : g a with
    | some b' =>
      rw [ha] at h
      exact ⟨a, List.mem_cons_self .., by rw [ha]; exact h⟩
    | none =>
      rw [ha] at h
      obtain ⟨a', ha', h'⟩ := firstM_some g l b h
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- **Amendment E (review L-1): `basePt` is sound.** -/
theorem basePt_sound (C : Curve) (f : PQ) (hf : superF C = some f) (x₀ y₀ : ℚ)
    (hA : basePt C = some (x₀, y₀)) :
    y₀ ^ C.n = f.eval x₀ ∧ y₀ ≠ 0 ∧ nonWeier5 C.n f x₀ y₀ = true := by
  unfold basePt at hA
  rw [hf] at hA
  dsimp only at hA
  obtain ⟨x, -, hx⟩ := firstM_some _ _ _ hA
  split_ifs at hx with h0
  obtain ⟨y, hy, hxy⟩ := Option.bind_eq_some_iff.1 hx
  split_ifs at hxy with hW
  cases hxy
  have hpow := ratRoot_pow hy
  have hn := two_le_n_of_superF hf
  refine ⟨hpow, fun h => h0 ?_, hW⟩
  rw [← hpow, h, zero_pow (by omega)]

end Risch.AlgC.M1
