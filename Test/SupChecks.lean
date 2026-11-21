import Risch


/-! # ADR 0019 S1: Appendix B (signed off as draft v2, 2026-11-11), verbatim

Every exit of `rischSup` with an honest input, the forgeries (rule 9b), the degenerate rows
(checklist item 2), and path tests on real Rubi entries. Certificates are written by hand
(stand-ins, checklist item 6); S4's producer computes them. -/

namespace Risch.Super.Tests

open Risch Risch.G0 Risch.Hyp Risch.Super

local notation "X" => Lvl.x 0

def kind {inp : SupInput} : SupResult inp → String
  | .integral .. => "integral"
  | .notElementary _ k _ => s!"notElementary {k}"
  | .refused r => s!"refused {repr r}"

def R (r : SupRefuse) : String := s!"refused {repr r}"

/-- The run with the stored components computed by `toS` (an honest front end). -/
def run (n : ℕ) (T : Lvl 0) (s : XYExpr) (c : SupCert) : String :=
  kind (rischSup (fun _ => some c) ⟨n, T, s, ((toS n T s).getD [])⟩)

/-- The run with stored components given explicitly (a forged front end). -/
def runA (n : ℕ) (T : Lvl 0) (s : XYExpr) (a : List (Lvl 0)) (c : SupCert) : String :=
  kind (rischSup (fun _ => some c) ⟨n, T, s, a⟩)

-- curves and Bézout pairs s·T + t·T′ = 1
def T2 : Lvl 0 := 3 * X ^ 2 + 2           -- y⁴ = 3x² + 2 (genus 1), Rubi 1.1.2.2's 56 entries
def bz2 : Lvl 0 × Lvl 0 := (1 / 2, -X / 4)
def T3 : Lvl 0 := X ^ 3 + 1               -- y³ = x³ + 1 (genus 1)
def bz3 : Lvl 0 × Lvl 0 := (1, -X / 3)
def Q2 : Lvl 0 := X ^ 2 + 1               -- y³ = x² + 1 (genus 1)
def bzq : Lvl 0 × Lvl 0 := (1, -X / 2)

def cert (bz : Lvl 0 × Lvl 0) (w : List CompWit) : SupCert := ⟨bz.1, bz.2, w⟩
/-- `k − 1` default witnesses, then `w` at component `k`. -/
def at_ (k : ℕ) (w : CompWit) : List CompWit := List.replicate (k - 1) ⟨0, .sol 0⟩ ++ [w]

-- sources
def sInvY : XYExpr := .inv .y                                   -- 1/y
def sXInvY : XYExpr := .mul .x (.inv .y)                        -- x/y
def sX2InvY : XYExpr := .mul (.pow .x 2) (.inv .y)              -- x²/y
def sInvY2 : XYExpr := .inv (.pow .y 2)                         -- 1/y²
def sX2Y : XYExpr := .mul (.pow .x 2) .y                        -- x²·y

/-! ## Sanity of E1′ (`toS`): the basis and the wrap-around -/

#guard toS 4 T2 .y == some [0, 1, 0, 0]
#guard toS 4 T2 (.pow .y 4) == some [T2, 0, 0, 0]                       -- y⁴ = T
#guard toS 4 T2 (.pow .y 5) == some [0, T2, 0, 0]
#guard toS 4 T2 sInvY == some [0, 0, 0, 1 / T2]                         -- 1/y = y³/T
#guard toS 3 T3 sInvY2 == some [0, 1 / T3, 0]                           -- 1/y² = y/T
#guard toS 4 T2 (.mul .y (.inv .y)) == some [1, 0, 0, 0]
#guard toS 4 T2 (.inv (.add .y (.rat 1))) == none                       -- non-monomial: refused
#guard toS 4 T2 (.inv (.add .y (.neg .y))) == none                      -- inverse of 0
#guard toS 4 T2 (.gen 0) == none

/-! ## Honest inputs: every answer -/

-- ∫ dx/(3x²+2)^{1/4} (Rubi 1.1.2.2 line 1182, special): component 3, c = 1, N = −1, λ = [1]
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .incons [1]⟩)) == "notElementary 3"
-- ∫ x dx/(3x²+2)^{1/4}: b = 2/9 (`((2/9)·y³)′ = x·y³/T`)
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .sol (2/9)⟩)) == "integral"
-- path test (Rubi 1.1.2.2 line 1181, special): ∫ x² dx/(3x²+2)^{1/4}; columns 18x, 30x²+8;
-- right side 4x²; λ = (−30, 0, 8)
#guard run 4 T2 sX2InvY (cert bz2 (at_ 3 ⟨0, .incons [-30, 0, 8]⟩)) == "notElementary 3"
-- path test (Rubi 1.3.2 line 1691, elementary): ∫ (3 + x)/(x² + 6x)^{1/3} = (3/4)(x² + 6x)^{2/3}:
-- 1/y = y²/T, component 2, c = 3 + x, N = 0, b = 3/4; Bézout s = −1/9, t = (x + 3)/18
def T6 : Lvl 0 := X ^ 2 + 6 * X
#guard run 3 T6 (.mul (.add (.rat 3) .x) (.inv .y))
  (cert (-1 / 9, (X + 3) / 18) (at_ 2 ⟨0, .sol (3/4)⟩)) == "integral"
-- ∫ dx/(x²+1)^{2/3} on y³ = x² + 1: 1/y² = y/T, component 1, refuted (Chebyshev agrees)
#guard run 3 Q2 sInvY2 (cert bzq (at_ 1 ⟨0, .incons [1]⟩)) == "notElementary 1"
-- ∫ x²·(x³+1)^{1/3} = (x³+1)^{4/3}/4: component 1 with 3 | 1·3, integral needs no residue check
#guard run 3 T3 sX2Y (cert bz3 (at_ 1 ⟨0, .sol (T3 / 4)⟩)) == "integral"
-- ∫ (x³+1)^{1/3} (not elementary, Chebyshev), but 3 | 1·3: a refutation is refused
#guard run 3 T3 .y (cert bz3 (at_ 1 ⟨0, .incons [2, 0, 0, -1]⟩)) == R .residueAtInfinity
-- the Hermite part: (y/x)′ on y⁴ = T2 is (3/(2T))·y − y/x²; h = 1/x leaves c = 0
def sDyx4 : XYExpr := .add (.mul (.rat (3/2)) (.mul .y (.inv (.add (.mul (.rat 3) (.pow .x 2)) (.rat 2)))))
                          (.neg (.mul .y (.inv (.pow .x 2))))
#guard run 4 T2 sDyx4 (cert bz2 (at_ 1 ⟨1 / X, .sol 0⟩)) == "integral"
-- … and without it, the remainder is not a polynomial
#guard run 4 T2 sDyx4 (cert bz2 (at_ 1 ⟨0, .sol 0⟩)) == R .hermiteRejected
-- a finite residue: ∫ dx/(x·(x³+1)^{1/3}) (residues ζʲ at the places over 0): no Hermite part works
#guard run 3 T3 (.inv (.mul .x .y)) (cert bz3 (at_ 2 ⟨0, .incons [1]⟩)) == R .hermiteRejected
#guard run 3 T3 (.inv (.mul .x .y)) (cert bz3 (at_ 2 ⟨1 / X, .incons [1]⟩)) == R .hermiteRejected
-- no certificate
#guard kind (rischSup (fun _ => none) ⟨4, T2, sInvY, [0, 0, 0, 1 / T2]⟩) == R .noCertificate

/-! ## H4′ in the run: one refuted component decides, whatever the others are -/

-- 1/y + 1/(x·y²) on y⁴ = T2: component 2 (1/(x·T)·y²) has a finite residue, component 3 is refuted
def sMix : XYExpr := .add sInvY (.inv (.mul .x (.pow .y 2)))
#guard run 4 T2 sMix (cert bz2 [⟨0, .sol 0⟩, ⟨0, .sol 0⟩, ⟨0, .incons [1]⟩]) == "notElementary 3"
-- … and an integral component plus a refused one is refused, not integral
def sMix2 : XYExpr := .add sXInvY (.inv (.mul .x (.pow .y 2)))
#guard run 4 T2 sMix2 (cert bz2 [⟨0, .sol 0⟩, ⟨0, .sol 0⟩, ⟨0, .sol (2/9)⟩]) == R .hermiteRejected

/-! ## Forgeries (rule 9b) -/

-- the curve
#guard run 4 T2 sInvY (cert (1, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve          -- wrong Bézout
#guard run 2 T2 sInvY (cert bz2 (at_ 1 ⟨0, .incons [1]⟩)) == R .notCurve              -- n = 2 (stage 2a)
#guard run 4 (X ^ 2 * (X + 1)) sInvY (cert (1, -X / 3) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
#guard run 4 (1 / X ^ 3) sInvY (cert (X ^ 3, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
-- a "Bézout pair" with non-polynomial entries for a non-squarefree T (ADR 0011's probe p1)
-- a genuine identity s·T + t·T′ = 1 with s = 1/T, t = 0 for the non-squarefree T = x²(x+1)
#guard decide ((1 / (X ^ 2 * (X + 1))) * (X ^ 2 * (X + 1)) + 0 * D0 (X ^ 2 * (X + 1)) = 1)
#guard run 4 (X ^ 2 * (X + 1)) sInvY (cert (1 / (X ^ 2 * (X + 1)), 0) (at_ 3 ⟨0, .incons [1]⟩))
  == R .notCurve
-- the source
#guard runA 4 T2 sInvY [0, 0, 0, 2 / T2] (cert bz2 (at_ 3 ⟨0, .incons [1]⟩)) == R .sourceMismatch
#guard runA 4 T2 sInvY [0, 0, 1 / T2] (cert bz2 (at_ 3 ⟨0, .incons [1]⟩)) == R .sourceMismatch  -- short list
#guard runA 4 T2 (.gen 0) [0, 0, 0, 0] (cert bz2 []) == R .sourceMismatch
#guard runA 4 T2 (.inv (.add .y (.rat 1))) [0, 0, 0, 0] (cert bz2 []) == R .sourceMismatch
-- the system
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .sol 1⟩)) == R .linRejected               -- wrong b
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .sol (1 / X)⟩)) == R .linRejected         -- b not a polynomial
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .incons [0, 1]⟩)) == R .linRejected       -- solvable: no λ works
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .incons [0]⟩)) == R .linRejected           -- λ kills the right side
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .incons []⟩)) == R .linRejected            -- empty λ
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .sol 0⟩)) == R .linRejected                -- b = 0 but c ≠ 0
-- a witness for the wrong component index is a default witness for the right one
#guard run 4 T2 sInvY (cert bz2 (at_ 1 ⟨0, .incons [1]⟩)) == R .linRejected
-- the Hermite part moving residues: a nonzero h on an honest refutation keeps c polynomial or not
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨X, .incons [1]⟩)) != "integral"

/-! ## Degenerate settings (checklist item 2) -/

-- the zero integrand: every component 0, default witnesses: integral (antiderivative 0)
#guard run 4 T2 (.rat 0) (cert bz2 []) == "integral"
-- a rational integrand (only component 0): integral; its complete certificate integrates the
-- rational part (`fullCert`'s base `∫x² = x³/3`; ADR 0019 amendment F)
#guard run 4 T2 (.mul .x .x) (cert bz2 []) == "integral"
-- y⁴ itself is rational: y⁴ = T
#guard run 4 T2 (.pow .y 4) (cert bz2 []) == "integral"
-- T constant, T of degree 1 (genus 0: G0-Q), T = 0
#guard run 4 2 sInvY (cert (1 / 2, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
#guard run 4 (X + 1) sInvY (cert (1, -X) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
#guard run 4 0 sInvY (cert (0, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
-- n = 0, 1
#guard run 0 T2 (.rat 1) (cert bz2 []) == R .notCurve
#guard run 1 T2 (.rat 1) (cert bz2 []) == R .notCurve
-- a negative degree bound with b = 0 and c = 0
#guard run 4 T2 (.mul (.rat 0) sInvY) (cert bz2 (at_ 3 ⟨0, .sol 0⟩)) == "integral"
-- a component with gcd(k, n) > 1: k = 2 on y⁴ = T2 is √T2 (genus 0 component), 4 | 2·2:
-- ∫ dx/√(3x²+2) is elementary with a log at infinity: a refutation must be refused
#guard run 4 T2 (.inv (.pow .y 2)) (cert bz2 (at_ 2 ⟨0, .incons [1]⟩)) == R .residueAtInfinity
-- … and x/√(3x²+2) = (√(3x²+2)/3)′ is integral: b = 1/3 at k = 2
#guard run 4 T2 (.mul .x (.inv (.pow .y 2))) (cert bz2 (at_ 2 ⟨0, .sol (1/3)⟩)) == "integral"
-- n = 6 (Rubi has one entry): y⁶ = T2, 1/y = y⁵/T, k = 5, 6 ∤ 10: refutable
#guard run 6 T2 sInvY (cert bz2 (at_ 5 ⟨0, .incons [1]⟩)) == "notElementary 5"

/-! ## infFree -/

#guard infFree ⟨4, T2, .x, []⟩ 3 == true      -- 4 ∤ 6
#guard infFree ⟨4, T2, .x, []⟩ 2 == false     -- 4 | 4
#guard infFree ⟨3, T3, .x, []⟩ 1 == false     -- 3 | 3
#guard infFree ⟨3, Q2, .x, []⟩ 2 == true      -- 3 ∤ 4

/-! ## Reviewer's KEEP guards (review 2026-11-11, M-1 to M-3; mutants M9, M10, M11 change answers
and survived draft v1's guards). Copied from `~/scratch/review-adr19/Tests-keep.lean`. -/

-- KEEP (M9, `isPoly c.t`): T = x² (not squarefree) with the genuine identity 0·T + (1/(2x))·T′ = 1
#guard run 4 (X ^ 2) (.mul .y (.inv (.pow .x 2))) (cert (0, 1 / (2 * X)) (at_ 1 ⟨0, .incons [1]⟩))
  == R .notCurve
-- KEEP (M11, `isPoly inp.T`): T = (x²+1)/x with polynomial s = x³/2, t = −x⁴/2 − x²
#guard decide ((X ^ 3 / 2) * ((X ^ 2 + 1) / X) + (-X ^ 4 / 2 - X ^ 2) * D0 ((X ^ 2 + 1) / X) = 1)
#guard run 3 ((X ^ 2 + 1) / X) (.rat 0) (cert (X ^ 3 / 2, -X ^ 4 / 2 - X ^ 2) []) == R .notCurve
-- KEEP (M10, the k/n in c_k): (x·y²)′ on y³ = x² + 1, a Hermite part at k = 2 with k ≠ 1
def sDxy2 : XYExpr :=
  .mul (.add (.rat 1) (.mul (.rat (4/3)) (.mul (.pow .x 2) (.inv (.add (.pow .x 2) (.rat 1))))))
    (.pow .y 2)
#guard run 3 Q2 sDxy2 (cert bzq [⟨0, .sol 0⟩, ⟨X, .sol 0⟩]) == "integral"
#guard run 3 Q2 sDxy2 (cert bzq [⟨0, .sol 0⟩, ⟨X, .incons [7, 0, -3]⟩]) == R .linRejected

end Risch.Super.Tests

namespace Risch.Super.Controls

/-! ## H1′a's hypotheses are needed (statement-level controls) -/

open Polynomial in
/-- `T = x²` (not squarefree): `Y² − x²` factors. -/
example : ¬ Irreducible (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) := by
  intro h
  set r := algebraMap ℚ[X] (RatFunc ℚ) X
  have e : (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) =
      (X - C r) * (X + C r) := by rw [map_pow, C_pow]; ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;>
    · have := natDegree_eq_zero_of_isUnit h1
      simp at this

open Polynomial in
/-- `T = 4` (degree 0, squarefree as a unit): `Y² − 4` factors. -/
example : ¬ Irreducible (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) 4) : (RatFunc ℚ)[X]) := by
  intro h
  have e : (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) 4) : (RatFunc ℚ)[X]) =
      (X - C 2) * (X + C 2) := by
    rw [show (4 : ℚ[X]) = 2 ^ 2 by norm_num, map_pow, C_pow, map_ofNat]; ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;>
    · have := natDegree_eq_zero_of_isUnit h1
      simp at this

open Polynomial in
/-- `n = 4`, `T = x²` (not squarefree; review N-2): `Y⁴ − x² = (Y² − x)(Y² + x)` factors. -/
example : ¬ Irreducible (X ^ 4 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) := by
  intro h
  set r := algebraMap ℚ[X] (RatFunc ℚ) X
  have e : (X ^ 4 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) =
      (X ^ 2 - C r) * (X ^ 2 + C r) := by rw [map_pow, C_pow]; ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;>
    · have := natDegree_eq_zero_of_isUnit h1
      simp [natDegree_sub_C, natDegree_add_C] at this

end Risch.Super.Controls
