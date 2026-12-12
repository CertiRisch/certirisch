import Risch.AlgC.M4.P7.PrimeCofP
import Risch.NumField.ServiceNF
import Risch.G5.K.ServiceQ

/-!
# ADR 0062 §2.29.23 (f): the prime searches without re-tests (compiled code only)

`primeP D … hex = D.find (Nat.find hex) 1`, and P7/P8's other prime searches have the same shape: `Nat.find` runs over
the bound `B = 0, 1, 2, …` and tests `D.find B 1`, the least service prime past `B`. Every `B` between two consecutive
service primes tests the same prime again (Q1 `y dx/x`: 113 runs of the tests to reach `p = 113`).

`jumpFind` tests `D.find B n` and, on failure, jumps to `B = (D.find B n).p`. It equals `Nat.find hex`
(`jumpFind_eq`) whenever `D` is **stepwise** at `n`: `find` is constant from `B` up to just below the prime it returns.
That holds for `degOnePrimeNF P` (`stepwise_NF`) and `degOnePrimeQ` (`stepwise_Q`), not for an arbitrary system
(`DegOnePrimeSystem.least` gives only `.p`), so the `@[csimp]` lemmas are stated for the definitions that fix the
system (`primeExtP`, `primeRatP`, `primeRBP`), next to them.
-/

namespace Risch.AlgC.M4.P7

open Risch.GC Risch.GC.K Risch.G5.K

section Jump

variable {K : Type} [Field K]

/-- `find` is constant from `B` up to just below the prime it returns. -/
def Stepwise (D : DegOnePrimeSystem K) (n : ℕ) : Prop :=
  ∀ B B', B ≤ B' → B' < (D.find B n).p → D.find B' n = D.find B n

lemma jump_le (D : DegOnePrimeSystem K) (n : ℕ) (T : DegOnePrime K → Bool) (hex : ∃ B, T (D.find B n) = true)
    (hD : Stepwise D n) (B : ℕ) (hB : B ≤ Nat.find hex) (hT : ¬T (D.find B n) = true) :
    (D.find B n).p ≤ Nat.find hex := by
  by_contra hlt
  push Not at hlt
  exact hT (by rw [← hD B _ hB hlt]; exact Nat.find_spec hex)

/-- The search from `B`: test `find B n`; on failure, jump to its prime. -/
def jumpFrom (D : DegOnePrimeSystem K) (n : ℕ) (T : DegOnePrime K → Bool) (hex : ∃ B, T (D.find B n) = true)
    (hD : Stepwise D n) (B : ℕ) (hB : B ≤ Nat.find hex) : ℕ :=
  if hT : T (D.find B n) = true then B
  else jumpFrom D n T hex hD (D.find B n).p (jump_le D n T hex hD B hB hT)
termination_by Nat.find hex + 1 - B
decreasing_by have := D.gt B n; omega

theorem jumpFrom_eq (D : DegOnePrimeSystem K) (n : ℕ) (T : DegOnePrime K → Bool) (hex : ∃ B, T (D.find B n) = true)
    (hD : Stepwise D n) (B : ℕ) (hB : B ≤ Nat.find hex) : jumpFrom D n T hex hD B hB = Nat.find hex := by
  induction B, hB using jumpFrom.induct D n T hex hD with
  | case1 B hB hT =>
    rw [jumpFrom]; simp only [hT, ↓reduceDIte]
    exact le_antisymm hB (Nat.find_min' hex hT)
  | case2 B hB hT ih =>
    rw [jumpFrom]; simp only [hT]
    exact ih

/-- **The jump search** from `B = 0`. -/
def jumpFind (D : DegOnePrimeSystem K) (n : ℕ) (T : DegOnePrime K → Bool) (hex : ∃ B, T (D.find B n) = true)
    (hD : Stepwise D n) : ℕ :=
  jumpFrom D n T hex hD 0 (Nat.zero_le _)

theorem jumpFind_eq (D : DegOnePrimeSystem K) (n : ℕ) (T : DegOnePrime K → Bool) (hex : ∃ B, T (D.find B n) = true)
    (hD : Stepwise D n) : jumpFind D n T hex hD = Nat.find hex :=
  jumpFrom_eq D n T hex hD 0 _

end Jump

/-- The least `p > B'` with `Q p` is the least `p > B` with `Q p`, when `B ≤ B'` is below the latter. -/
lemma find_gt_shift {Q : ℕ → Prop} [DecidablePred Q] (h : ∀ B, ∃ p, B < p ∧ Q p) (B B' : ℕ) (hBB : B ≤ B')
    (hlt : B' < Nat.find (h B)) : Nat.find (h B') = Nat.find (h B) := by
  rw [Nat.find_eq_iff]
  refine ⟨⟨hlt, (Nat.find_spec (h B)).2⟩, fun m hm hQ => ?_⟩
  exact Nat.find_min (h B) hm ⟨by omega, hQ.2⟩

/-- `degOnePrimeNF P` is stepwise. -/
theorem stepwise_NF (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (n : ℕ) :
    Stepwise (degOnePrimeNF P) n := fun B B' hBB hlt => by
  show nfAt P (Nat.find (exists_degOnePrimeNF P B' n)) = nfAt P (Nat.find (exists_degOnePrimeNF P B n))
  rw [find_gt_shift (fun B => exists_degOnePrimeNF P B n) B B' hBB hlt]

/-- `degOnePrimeQ` is stepwise. -/
theorem stepwise_Q (n : ℕ) : Stepwise degOnePrimeQ n := fun B B' hBB hlt => by
  show (⟨findPrime B' n, _, _⟩ : DegOnePrime ℚ) = ⟨findPrime B n, _, _⟩
  have h : findPrime B' n = findPrime B n :=
    find_gt_shift (Q := fun p => p.Prime ∧ p % max n 1 = 1 % max n 1) (fun B => exists_prime_gt_mod B n) B B' hBB hlt
  unfold findPrime at h ⊢
  rw [h]

section PrimeP

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- `primeP` by the jump search, for a stepwise system. -/
def primePJ (D : DegOnePrimeSystem K) (hD : Stepwise D 1) (C : Curve K) (s : WSuppK K W) (xA yA : K)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) : DegOnePrime K :=
  D.find (jumpFind D 1 (fun R => primeTestsP R C s xA yA) hex hD) 1

theorem primeP_eq_J (D : DegOnePrimeSystem K) (hD : Stepwise D 1) (C : Curve K) (s : WSuppK K W) (xA yA : K)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) : primeP D C s xA yA hex = primePJ D hD C s xA yA hex := by
  rw [primeP, primePJ, jumpFind_eq]

end PrimeP

end Risch.AlgC.M4.P7
