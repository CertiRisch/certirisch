import Risch.FF.Canon

/-!
# ADR 0051 route A (A2): tests of the certificate checker, `okCanon`, `canon` and the fallback

* Degenerate rows (pre-sign-off checklist item 2), each a `#guard`.
* Forgeries of `CopCert.check` and of `okCanon` (rules 9, 9b): permanent `= false` tests.
* Honest-input controls (item 3): each forgery's honest twin is accepted.
* `canon` and test (c), the fallback: `Test/FFCanonRun.lean`.
-/

set_option autoImplicit false

namespace Test.FFCanon

open Risch.FF Risch.FF.SP

mutual
/-- Structural equality of `SP` (tests only). -/
def spEq : SP → SP → Bool
  | c a, c b => a == b
  | p v ts, p w us => v == w && tsEq ts us
  | _, _ => false
def tsEq : List (ℕ × SP) → List (ℕ × SP) → Bool
  | [], [] => true
  | (e, a) :: ts, (f, b) :: us => e == f && spEq a b && tsEq ts us
  | _, _ => false
end

instance : BEq SP := ⟨spEq⟩

/-- A literal polynomial of `FQ 1` (variables `c₀ = x₀`, `c₁ = x₁`), checked by `decide`. -/
def pk (x : SP) (h : (wfB x && bdB 2 x) = true := by decide) : PolyK 1 :=
  ⟨x, wfB_sound (Bool.and_eq_true _ _ ▸ h).1, bdB_sound (Bool.and_eq_true _ _ ▸ h).2⟩

def pr (n d : SP) (hn : (wfB n && bdB 2 n) = true := by decide)
    (hd' : (wfB d && bdB 2 d) = true := by decide) (hd : d.isZero = false := by decide) : FQpair 1 :=
  ⟨pk n hn, pk d hd', hd⟩

def c0 : SP := p 0 [(1, c 1)]                 -- c₀
def c0sq : SP := p 0 [(2, c 1)]               -- c₀²
def c0p1 : SP := p 0 [(1, c 1), (0, c 1)]     -- c₀ + 1
def c1 : SP := p 1 [(1, c 1)]                 -- c₁
def nd (x : FQpair 1) : SP × SP := (x.n.val, x.d.val)
def none' : FQpair 1 → Option (SP × SP × CopCert) := fun _ => none

/-! ## The checker: honest certificates accepted -/

#guard CopCert.check 2 (.unit 1) [c 0, c 1]
#guard CopCert.check 2 (.unit 0) [c (-1), c0]
#guard CopCert.check 2 .ints [c 2, c 3]
-- `[c₀ + 1, c₀]`: `1·(c₀+1) − 1·c₀ = 1`, free of `c₀`; the coefficients `[1, 1, 1]` contain a unit
#guard CopCert.check 2 (.lvl 0 [c 1, c (-1)] (.unit 0)) [c0p1, c0]
-- `[c₀, c₁]` over `x₁`: `0·c₀ + 1·c₁ = c₁` is not free of `x₁`; `1·c₀ + 0·c₁ = c₀` is, and the
-- coefficients `[c₀, 1]` contain a unit
#guard CopCert.check 2 (.lvl 1 [c 1, c 0] (.unit 1)) [c0, c1]

/-! ## Forgeries of the checker (rule 9b): each `= false` -/

-- `r = 0`: `1·c₀ + (−1)·c₀`
#guard CopCert.check 2 (.lvl 0 [c 1, c (-1)] (.unit 0)) [c0, c0] = false
-- `r` still containing `x_v`: `1·c₀ + 0·c₀²` (honest twin: none exists, `[c₀, c₀²]` is not coprime)
#guard CopCert.check 2 (.lvl 0 [c 1, c 0] (.unit 0)) [c0, c0sq] = false
-- `s` too short, too long (honest twin: the accepted `[c₀ + 1, c₀]` above)
#guard CopCert.check 2 (.lvl 0 [c 1] (.unit 0)) [c0p1, c0] = false
#guard CopCert.check 2 (.lvl 0 [c 1, c (-1), c 0] (.unit 0)) [c0p1, c0] = false
-- a non-WF cofactor: `p 0 [(0, c 1)]` (a lone constant term, not normalized) means `1`
#guard CopCert.check 2 (.lvl 0 [p 0 [(0, c 1)], c (-1)] (.unit 0)) [c0p1, c0] = false
-- a non-WF cofactor with a trailing zero term: means `c₀`, the sum's zero test would be incomplete
#guard CopCert.check 2 (.lvl 0 [p 0 [(1, c 1), (0, c 0)], c 0] (.unit 0)) [c 1, c0] = false
-- a cofactor with a variable over the bound (`x₂` in `FQ 1`)
#guard CopCert.check 2 (.lvl 0 [c 1, p 2 [(1, c 1)]] (.unit 0)) [c0p1, c0] = false
-- `ints` with gcd 2; `ints` over a non-constant; `ints` over `[]` (gcd 0)
#guard CopCert.check 2 .ints [c 2, c 4] = false
#guard CopCert.check 2 .ints [c 1, c0] = false
#guard CopCert.check 2 .ints [] = false
-- `unit i` out of range; on `c 2`
#guard CopCert.check 2 (.unit 2) [c 1, c 2] = false
#guard CopCert.check 2 (.unit 1) [c 1, c 2] = false
-- `lvl v` with `v` below an element's level (`c₁` has level 1)
#guard CopCert.check 2 (.lvl 0 [c 1, c 0] (.unit 1)) [c0, c1] = false
-- a `sub` certifying another list: `.ints` holds for `[1, 1, 1]`'s units only via `unit`; here
-- `sub = ints` on the coefficient list `[c₀ ...]` of `[c₀, c₁]` over `x₁` (not all constants)
#guard CopCert.check 2 (.lvl 1 [c 1, c 0] .ints) [c0, c1] = false
-- a list with a zero element: `[0, d]` is coprime only when `d` is a unit
#guard CopCert.check 2 (.unit 1) [c 0, c 1]
#guard CopCert.check 2 (.unit 1) [c 0, c 2] = false
#guard CopCert.check 2 .ints [c 0, c 2] = false

/-! ## `okCanon`: honest pairs accepted, forgeries rejected -/

def x24 : FQpair 1 := pr (c 2) (c 4)
#guard okCanon x24 (c 1) (c 2) (.unit 0)
-- a non-reduced pair (`2/4`) with a certificate for `[1, 2]`
#guard okCanon x24 (c 2) (c 4) (.unit 0) = false
#guard okCanon x24 (c 2) (c 4) .ints = false
-- the wrong sign
#guard okCanon x24 (c (-1)) (c (-2)) (.unit 0) = false
-- a pair of another class
#guard okCanon x24 (c 1) (c 3) (.unit 0) = false
-- an out-of-bound numerator (`x₂` in `FQ 1`), a non-WF numerator meaning `1`
#guard okCanon (pr (c 1) (c 1)) (p 2 [(1, c 1)]) (c 1) (.unit 1) = false
#guard okCanon (pr (c 1) (c 1)) (p 0 [(0, c 1)]) (c 1) (.unit 1) = false
-- a non-WF numerator with a trailing zero term (means `c₀`), for `c₀/1`; honest twin accepted
#guard okCanon (pr c0 (c 1)) (p 0 [(1, c 1), (0, c 0)]) (c 1) (.unit 1) = false
#guard okCanon (pr c0 (c 1)) c0 (c 1) (.unit 1)
-- a non-WF denominator with a trailing zero term (means `c₀`), for `1/c₀`; honest twin accepted
#guard okCanon (pr (c 1) c0) (c 1) (p 0 [(1, c 1), (0, c 0)]) (.unit 0) = false
#guard okCanon (pr (c 1) c0) (c 1) c0 (.unit 0)
-- a zero denominator
#guard okCanon (pr (c 0) (c 1)) (c 0) (c 0) (.unit 0) = false

end Test.FFCanon
