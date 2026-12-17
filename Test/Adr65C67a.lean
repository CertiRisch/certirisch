import Risch.GC.C6.Search
import Risch.GC.R2Decide

/-!
# ADR 0065 C6-7a tests (§22.3, §22.6)

On C1's certificate for `Ce1` (§11's test curve):
* S4 on real data: `goodRedCK (Rp q)` equals C5a's `goodRedC q` at `q` = 3, 5, 7, 11, with both outcomes present;
* the trivial-witness probe: a junk "prime" (`isInt` accepts everything, `res ≡ 1`) gives `goodRedCK = false`;
* D3 over K0's ℚ service `degOnePrimeQ`: `goodAt` at an index agrees with C5a's `goodRedC` at the service's prime.
-/

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.R2 Risch.GC.AC Risch.GC.C6

namespace Adr65C67aTest

def Ce1 : Curve := ⟨3, [ofList [(-1 : ℚ), 0, 0, 0, 0, 0, 0, -1], ofList [(0 : ℚ), 1], 0]⟩

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def agree (q : ℕ) [Fact q.Prime] (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ =>
      (haveI : Fact (Risch.K0.G5C.Rp q).p.Prime := ‹_›; goodRedCK (Risch.K0.G5C.Rp q) C B mc Bi mci δ) ==
        Risch.GC.C5.goodRedC q C B mc Bi mci δ
  | _ => false

def goodQ (q : ℕ) [Fact q.Prime] (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => Risch.GC.C5.goodRedC q C B mc Bi mci δ
  | _ => false

/-- A "prime" without `Realizes`. -/
def junk : DegOnePrime ℚ := ⟨5, fun _ => true, fun _ => 1⟩
instance : Fact (junk.p).Prime := ⟨by decide⟩

def junkGood (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => goodRedCK junk C B mc Bi mci δ
  | _ => true

/-- `goodAt` over `degOnePrimeQ` (modulus 1) at index `b`, against C5a at the service's prime. -/
def atAgree (b : ℕ) (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ =>
      let p := (degOnePrimeQ.find b 1).p
      haveI : Fact p.Prime := ⟨degOnePrimeQ.prime b 1⟩
      goodAt degOnePrimeQ 1 C B mc Bi mci δ b == (p != 2 && Risch.GC.C5.goodRedC p C B mc Bi mci δ)
  | _ => false

-- S4 at good and bad primes
#guard agree 3 Ce1 && agree 5 Ce1 && agree 7 Ce1 && agree 11 Ce1
#guard goodQ 5 Ce1 || goodQ 7 Ce1 || goodQ 11 Ce1
#guard !(goodQ 3 Ce1 && goodQ 5 Ce1 && goodQ 7 Ce1 && goodQ 11 Ce1)
-- the trivial-witness probe
#guard !junkGood Ce1
-- D3 over the ℚ service
#guard atAgree 1 Ce1 && atAgree 4 Ce1 && atAgree 10 Ce1

end Adr65C67aTest
