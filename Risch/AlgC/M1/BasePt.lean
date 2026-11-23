import Risch.AlgC.M1.Scope
import Risch.G5.Defs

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

/-- The fuel for the order search: `(n·(p^g + 1) + n)^g` (an unproved reading; it only bounds the
search, so an overestimate is harmless given M1-S10s). -/
def ordFuel (p n d : ℕ) : ℕ := (n * (p ^ supGenus n d + 1) + n) ^ supGenus n d

end Risch.AlgC.M1
