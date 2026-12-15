import Risch.GC.C5.Defs

/-!
# ADR 0065 C5a: good reduction of the normalization at `p`, and the prime search

* Value guards on the reduction maps (`redRat`, `redP`, `redMC`) and on `searchFrom`.
* `goodRedC` at bad primes (not `p`-integral, or the reduced check fails) and good ones, on the elliptic curve
  `y² = −x³ − 1`, the cusp `y² = −x³`, the node `y² = −x²(x + 1)`, a degree-3 curve and `y² = −x³ + 49x`.
* A forged `δ` (`δ₁ + 1`) is rejected at a good prime.
* **D3 v2** (ADR §17.10): `badBound` carries the leading coefficients of `F`'s `low_i`.
* `primeSearchC` returns the least odd good prime. Only curves whose `badBound` is small (≤ 12,288) are searched here,
  so a mutant that makes every prime bad still finishes (ADR §17 build: the mutation table catches M6–M8 by guard).
  The search on `y³ = x` (good at `2`, `badBound ≈ 7.7·10⁸`) is in `Test/Adr65C5aSearch.lean`.
-/

namespace Adr65C5aTests

open CompPoly Risch.GC Risch.GC.C5

def oz (cs : List ℤ) : CPolynomial ℚ := Risch.GC.ofList (cs.map (Int.cast : ℤ → ℚ))

def Cell : Curve := ⟨2, [oz [-1, 0, 0, -1], 0]⟩
def Ccusp : Curve := ⟨2, [oz [0, 0, 0, -1], 0]⟩
def Cnode : Curve := ⟨2, [oz [0, 0, -1, -1], 0]⟩
def Cr4 : Curve := ⟨3, [oz [-1, 0, 0, 0, 0, 0, 0, -1], oz [0, 1], 0]⟩
def Cbad7 : Curve := ⟨2, [oz [0, 49, 0, -1], 0]⟩
/-- `y² = −7x³ − 1`: `F`'s leading coefficient vanishes mod `7`. -/
def C7 : Curve := ⟨2, [oz [-1, 0, 0, -7], 0]⟩

def good (q : ℕ) [Fact q.Prime] (C : Curve) (δfix : List ℤ → List ℤ := id) : Bool :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc Bi mci δ => goodRedC q C B mc Bi mci (δfix δ)
  | _ => false

def search (C : Curve) : Option ℕ :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc Bi mci δ => primeSearchC C B mc Bi mci δ
  | _ => none

/-- `badBound` of the curve `C'` with `C`'s certificates. -/
def bbWith (C' C : Curve) : Option ℕ :=
  match Risch.GC.R2.absIrrDecide C with
  | .accept B mc Bi mci _ => some (badBound C' B mc Bi mci)
  | _ => none

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- value guards (M1, M6, M7, M8)
#guard redRat 7 (1 / 7) == none && redRat 7 (1 / 2) == some 4
#guard (redP 5 (oz [3, 1])).map (fun a => (a.coeff 0, a.coeff 1, a.natDegree)) == some (3, 1, 1)
#guard searchFrom (· == 3) 5 0 == some 3 && searchFrom (· == 9) 5 0 == none
#guard match Risch.GC.R2.absIrrDecide Cell with
  | .accept _ mc _ _ _ => (redMC 5 mc).map (·.e) == some mc.e
  | _ => false

-- bad primes are rejected (not p-integral, or the reduced check fails), good ones accepted
#guard !good 2 Cell && !good 3 Cell && good 5 Cell && good 7 Cell && good 11 Cell
#guard !good 2 Ccusp && good 3 Ccusp && good 5 Ccusp
#guard !good 2 Cnode && good 3 Cnode
#guard !good 3 Cr4 && good 5 Cr4 && good 11 Cr4
#guard good 5 Cbad7 && !good 7 Cbad7

-- forgery: δ₁ raised by one is rejected at a good prime
#guard !good 11 Cell (·.modify 1 (· + 1)) && !good 11 Ccusp (·.modify 1 (· + 1)) && !good 11 Cr4 (·.modify 1 (· + 1))

-- D3 v2: with Cell's certificates, `7 ∣ badBound` exactly when `7 ∣ lc(low₀)` (M9)
#guard bbWith Cell Cell == some 12288
#guard (bbWith C7 Cell).map (· % 7) == some 0 && (bbWith Cell Cell).map (· % 7) == some 3

-- the prime search: the least odd good prime (small bounds only)
#guard search Cell == some 5
#guard search Ccusp == some 3
#guard search Cnode == some 3

end Adr65C5aTests
