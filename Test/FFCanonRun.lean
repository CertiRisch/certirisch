import Risch.FF.Canon

/-!
# ADR 0051 route A (A2): `canon`, the fast path and the fallback search (test (c))

Split from `Test/FFCanon.lean` (the checker and `okCanon`), so that a mutant that sends a value to
an endless fallback search cannot hide the checker tests' `#guard` failures (mutation M13, M22).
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

def x24 : FQpair 1 := pr (c 2) (c 4)

/-! ## Degenerate rows: `canon` (fast path) and `canonWith none'` (the fallback) -/

-- `0/d` gives `(0, 1)`
#guard nd (canon (pr (c 0) c0)) == (c 0, c 1)
-- `2/4` gives `1/2`
#guard nd (canon x24) == (c 1, c 2)
-- `1/(−2)` gives `−1/2`
#guard nd (canon (pr (c 1) (c (-2)))) == (c (-1), c 2)
-- `n = d` gives `1/1`
#guard nd (canon (pr c0p1 c0p1)) == (c 1, c 1)
-- a constant denominator over a polynomial numerator: `(2c₀ + 2)/4 = (c₀ + 1)/2`
#guard nd (canon (pr (p 0 [(1, c 2), (0, c 2)]) (c 4))) == (c0p1, c 2)
-- `c₀/c₀²` gives `1/c₀`
#guard nd (canon (pr c0 c0sq)) == (c 1, c0)
-- `−c₀/(−c₀²)` gives `1/c₀`; `c₀/(−c₀)` gives `−1/1`
#guard nd (canon (pr (p 0 [(1, c (-1))]) (p 0 [(2, c (-1))]))) == (c 1, c0)
#guard nd (canon (pr c0 (p 0 [(1, c (-1))]))) == (c (-1), c 1)
-- two variables: `c₀c₁/(c₀c₁ + c₁) = c₀/(c₀ + 1)`
#guard nd (canon (pr (p 1 [(1, c0)]) (p 1 [(1, c0p1)]))) == (c0, c0p1)
-- the fast path's answer on these is accepted (`canonFast` then `okCanon`)
#guard (canonFast (pr c0 c0sq)).isSome
#guard match canonFast (pr c0 c0sq) with
  | some (n, d, cert) => okCanon (pr c0 c0sq) n d cert
  | none => false

-- the gcd's fuel exhausted (`gcd 0 _ _ = 1`, not a gcd): the fast path answers the unreduced
-- `(2, 4)` with an `ints` certificate, `okCanon` rejects it, the fallback answers `1/2`
#guard match canonFastF 0 4096 x24 with
  | some (n, d, cert) => (n, d) == (c 2, c 4) && !okCanon x24 n d cert
  | none => false
#guard nd (canonWith (canonFastF 0 4096) x24) == (c 1, c 2)

/-! ## Test (c): the fallback search runs -/

-- `canonWith none'`: every read goes to the fallback (`Nat.find` over `cand`)
#guard nd (canonWith none' (pr (c 0) (c 1))) == (c 0, c 1)
#guard nd (canonWith none' (pr (c 0) c0)) == (c 0, c 1)
#guard nd (canonWith none' (pr (c 1) (c 1))) == (c 1, c 1)
#guard nd (canonWith none' x24) == (c 1, c 2)
#guard nd (canonWith none' (pr (c 1) (c (-2)))) == (c (-1), c 2)
#guard nd (canonWith none' (pr (c 3) (c 6))) == nd (canon (pr (c 3) (c 6)))
-- a forging fast producer: the non-reduced `(2, 4)` with a certificate for `[1, 2]`; `okCanon`
-- rejects it and the fallback answers `1/2`
#guard nd (canonWith (fun _ => some (c 2, c 4, .unit 0)) x24) == (c 1, c 2)
-- a forging producer that answers another class: rejected, the fallback answers
#guard nd (canonWith (fun _ => some (c 1, c 3, .unit 0)) x24) == (c 1, c 2)
-- the fallback's candidate indices (printed for the ADR)
#eval! [pr (c 0) (c 1), pr (c 1) (c 1), x24, pr (c 1) (c (-2)), pr (c 3) (c 6)].map fun x =>
  (Enum.findFrom (fun i => okCanon x (Enum.cand i).1 (Enum.cand i).2.1 (Enum.cand i).2.2) (exists_okCanon x) 0
    (fun _ h => absurd h (Nat.not_lt_zero _))).1

end Test.FFCanon
