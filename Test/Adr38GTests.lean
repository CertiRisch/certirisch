import Risch.G5.WFinal
import Risch.NumField.Field

/-!
# ADR 0038 amendment G (milestone W): permanent tests

* The draft's statement-level control `ctl_checkIrrZ_reducible` (G-S1 is false without
  irreducibility), verbatim.
* Appendix B (v2), verbatim: the one-prime lifted shape W1 constructs passes `checkIrrZ` (ADR 0033's
  `z⁴ + 1`, `x⁴ − 10x² + 1` (the minimal polynomial of `√2 + √3`, a Swinnerton-Dyer quartic),
  `x⁴ − 16x² + 4`); `X^{q²} ≡ X mod (z⁴ + 1)` for `q = 3, 5, 7` (no Rabin witness certifies it); the
  reducible-quadratic forgery fails only at the exhaustion; a `D = 2` certificate.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly

/-- **Control for G-S1's `hirr`:** without it G-S1 is false (`z²` would be certified irreducible,
against ADR 0033's S1). -/
lemma ctl_checkIrrZ_reducible :
    ¬ ∀ m : PQ, (CPolynomial.toPoly m).Monic → ∃ c, Risch.NumField.checkIrrZ m c = true := by
  intro h
  have hX : CPolynomial.toPoly (pX * pX) = X * X := by
    rw [CPolynomial.toPoly_mul, Risch.NumField.toPoly_pX]
  obtain ⟨c, hc⟩ := h (pX * pX) (by rw [hX]; exact monic_X.mul monic_X)
  have := Risch.NumField.irreducible_of_checkIrrZ _ c hc
  rw [hX] at this
  exact (this.isUnit_or_isUnit rfl).elim Polynomial.not_isUnit_X Polynomial.not_isUnit_X

end Risch.G5

/-! # ADR 0038 amendment G tests (v2): the one-prime shape W1 constructs

W1's construction (`~/scratch/w1-scope/SCOPE.md`, steps 3–7) produces certificates with one pattern
prime, lifted (`pats = [pc]`, `k ≥ 1`). ADR 0033's corpus certificates of that shape pass `checkIrrZ`
(honest-input controls for G-S1; the certificates are `Test/Adr33Checks.lean`'s, verbatim). -/

namespace Risch.G5.TestsG
open Risch.GC Risch.NumField

def m_z4p1 : PQ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_z4p1 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
def m_sd2 : PQ := ofList [(1 : ℚ), (0 : ℚ), (-10 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_sd2 : ZCert := ⟨1, [⟨5, [[2, 0, 1], [3, 0, 1]], [[([0, 4], [3])], [([0, 1], [2])]]⟩], 3, [[27, 0, 1], [88, 0, 1]]⟩
def m_q35 : PQ := ofList [(4 : ℚ), (0 : ℚ), (-16 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_q35 : ZCert := ⟨1, [⟨7, [[1, 0, 1], [4, 0, 1]], [[([0, 4], [1])], [([0, 1], [2])]]⟩], 3, [[302, 0, 1], [25, 0, 1]]⟩

-- one pattern prime, lifted: the shape W1 constructs
#guard [c_z4p1, c_sd2, c_q35].all fun c => c.pats.length == 1 && 1 ≤ c.k && c.lifts.length == (c.pats.headD default).facs.length
#guard checkIrrZ m_z4p1 c_z4p1 && checkIrrZ m_sd2 c_sd2 && checkIrrZ m_q35 c_q35
-- a reducible polynomial gets no certificate of that shape (the lifted factors divide it)
#guard !checkIrrZ (ofList [(-1 : ℚ), (0 : ℚ), (1 : ℚ)]) ⟨1, [⟨3, [[2, 1], [1, 1]], [[], []]⟩], 1, [[2, 1], [1, 1]]⟩

-- v2 (review L-3, nits): the review's `a/TestsRev.lean` checks, verbatim (its `#eval` dropped). The
-- v1 guard "`checkIrrQ` cannot certify `z⁴ + 1` mod 2, 3, 5, 7" was vacuous (empty Rabin witnesses
-- fail for every quartic) and is replaced by `frobFix`: `X^{q²} ≡ X mod (z⁴ + 1)` defeats every
-- Rabin witness for q = 3, 5, 7.
open CompPoly

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- (1) the `checkIrrQ` test is vacuous: empty Rabin witnesses fail for every quartic,
-- e.g. z⁴ + z + 1, irreducible mod 2, which passes with its honest witness
def m_irr2 : PQ := ofList [(1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
#guard !checkIrrQ m_irr2 ⟨2, []⟩
#guard checkIrrQ m_irr2 ⟨2, [([1], [0])]⟩
-- (2) a non-vacuous replacement: X^{q²} ≡ X mod (z⁴ + 1) for q = 3, 5, 7 (all roots in F_{q²}),
-- so Rabin's Bézout equation s·0 + t·g = 1 has no solution for ANY witness; and q = 2 fails the
-- first conjunct (z⁴ + 1 ≡ (z + 1)⁴ mod 2)
def frobFix (q : ℕ) [Fact q.Prime] (m : PQ) (k : ℕ) : Bool :=
  frob q (redQ q m) k == CPolynomial.X % redQ q m
#guard frobFix 3 m_z4p1 2 && frobFix 5 m_z4p1 2 && frobFix 7 m_z4p1 2
#guard !frobFix 2 m_z4p1 4
-- the same probe is not trivially true: for z⁴ + z + 1 mod 2 it is false at k = 2
#guard !frobFix 2 m_irr2 2

-- (3) the reducible-quadratic forgery fails only at the exhaustion (near an honest certificate)
def fz2 : List ℤ := (scaled (ofList [(-1 : ℚ), (0 : ℚ), (1 : ℚ)]) 1).map (·.num)
def pc2 : ModFac := ⟨3, [[2, 1], [1, 1]], [[], []]⟩
#guard checkModFac fz2 pc2 == some [1, 1]
-- every conjunct of checkLift except the exhaustion holds
#guard (haveI : Fact (1 < 3) := ⟨by norm_num⟩;
  let ls := [[2, 1], [1, 1]].map (polyZ 3)
  ls.all (fun g => g.leadingCoeff == 1) && ls.prod == polyZ 3 fz2 &&
  4 * (Nat.choose 1 0) ^ 2 * ((fz2.map fun a => a.natAbs ^ 2).sum) < 3 ^ 2)
-- the candidate for S = [0] is z − 1, a divisor: remainder zero
#guard (haveI : Fact (1 < 3) := ⟨by norm_num⟩;
  remMonic fz2 (candidate 3 ([[2, 1], [1, 1]].map (polyZ 3)) [0])).all (· == 0)
#guard !checkLift fz2 2 [1] pc2 1 [[2, 1], [1, 1]]
-- (4) the scaling step (D > 1), untested by the corpus certificates (all D = 1): z² − 1/2, D = 2,
-- fz = z² − 2, one pattern prime 7 (2 = 3² mod 7), lifted at k = 1; and D = 1 is refused
def m_half : PQ := ofList [(-1/2 : ℚ), (0 : ℚ), (1 : ℚ)]
def c_half : ZCert := ⟨2, [⟨7, [[4, 1], [3, 1]], [[], []]⟩], 1, [[4, 1], [3, 1]]⟩
#guard checkIrrZ m_half c_half
#guard !checkIrrZ m_half { c_half with D := 1 }

end Risch.G5.TestsG
