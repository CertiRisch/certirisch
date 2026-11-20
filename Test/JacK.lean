import Risch.JacK.Defs

/-!
# ADR 0027's tests (Appendix B, signed off with K0–K5), against the library

Appendix B of ADR 0027 (draft v2, signed off 2026-11-14 with K0–K5), verbatim except for this header:
the kernel shapes accepted, the non-kernel multiples refused, the forgeries of rule 9b (the review's
included), degenerate inputs, the three end-to-end runs of `rischK`, and the controls for T7, T8 and
T19. In the draft they compiled appended to `Draft.lean`; here they compile against `Risch.JacK`,
whose definitions are the draft's K1–K13 verbatim. Stage K0.
-/
namespace Risch.JacK.Tests

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac Risch.JacK CompPoly

local notation "X" => Lvl.x 0

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 19) := ⟨by decide⟩
instance : Fact (¬ IsSquare (-2 : ℚ)) := QF.fact_not_isSquare (by decide)

abbrev Q2 := QF (-2)

/-- The rational embedding at `p` (rational data: `s`, `k`, `sk` are irrelevant). -/
abbrev eR (p : ℕ) : PEmb := ⟨p, 0, 1, 0⟩

/-- `n·D` over `ℚ(√−2)` on `y² = P` (Cantor, ADR 0023 J3). -/
def mulQ (P : Lvl 0) (D : MP Q2) (n : ℕ) : MP Q2 := cnsmul (genus P) (polyQF (-2) P) D n

/-- The criterion with the producer's witnesses. -/
def kc (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) : Bool :=
  haveI : Fact (Nat.Prime (eR p).p) := ‹_›
  kcheck P (eR p) Y (kprod P (eR p) Y)

def kw (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) : KWit :=
  haveI : Fact (Nat.Prime (eR p).p) := ‹_›
  kprod P (eR p) Y

def kcw (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) (w : KWit) : Bool :=
  haveI : Fact (Nat.Prime (eR p).p) := ‹_›
  kcheck P (eR p) Y w

/-- No nonzero `k·D`, `1 ≤ k < m`, passes (they are not in the kernel). -/
def noneBelow (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (D : MP Q2) (m : ℕ) : Bool :=
  (List.range' 1 (m - 1)).all fun k =>
    let Y := mulQ P D k
    Y.u.natDegree = 0 || !kc P p Y

def pt (a b : ℚ) : MP Q2 := ⟨CPolynomial.X - CPolynomial.C ((a : ℚ) : Q2), CPolynomial.C ((b : ℚ) : Q2)⟩

/-! ## The four kernel shapes (the spike's TC7 examples), accepted -/

def PPair : Lvl 0 := X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 4
def PInf : Lvl 0 := X ^ 5 + 3 * X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 2 * X + 1
def PW : Lvl 0 := X ^ 5 + X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 - 3 * X + 1
def P3 : Lvl 0 := X ^ 7 - 2 * X ^ 6 - X ^ 5 - X ^ 3 + 2 * X + 1

#guard genus PPair == 2 && genus P3 == 3
-- the orders mod p (the library's `ordMod`, fuel `ordFuelK`)
#guard ordMod 7 2 (pbarPoly 7 PPair) ⟨CPolynomial.X, CPolynomial.C 2⟩ (ordFuelK 7 2) == some 7
#guard ordMod 7 2 (pbarPoly 7 PInf) ⟨CPolynomial.X, 1⟩ (ordFuelK 7 2) == some 11
#guard ordMod 5 2 (pbarPoly 5 PW) ⟨CPolynomial.X, 1⟩ (ordFuelK 5 2) == some 5
#guard ordMod 7 3 (pbarPoly 7 P3) ⟨CPolynomial.X, 1⟩ (ordFuelK 7 3) == some 16

-- a pair at the centre 6 (p = 7)
#guard kc PPair 7 (mulQ PPair (pt 0 2) 7)
#guard (kw PPair 7 (mulQ PPair (pt 0 2) 7)).cen == [(6, 2)]
-- the disc at ∞ only (p = 7)
#guard kc PInf 7 (mulQ PInf (pt 0 1) 11)
#guard (kw PInf 7 (mulQ PInf (pt 0 1) 11)).cen == []
-- a Weierstrass pair (p = 5, centre 4, a root of P̄)
#guard kc PW 5 (mulQ PW (pt 0 1) 5)
#guard (kw PW 5 (mulQ PW (pt 0 1) 5)).cen == [(4, 2)]
-- genus 3: a pair at 4 and one point at ∞ (p = 7)
#guard kc P3 7 (mulQ P3 (pt 0 1) 16)
#guard (kw P3 7 (mulQ P3 (pt 0 1) 16)).cen == [(4, 2)]
-- 2m·D is in the kernel too
#guard kc PPair 7 (mulQ PPair (pt 0 2) 14)

/-! ## Non-kernel elements refused: every nonzero `k·D`, `1 ≤ k < m` -/

#guard noneBelow PPair 7 (pt 0 2) 7
#guard noneBelow PInf 7 (pt 0 1) 11
#guard noneBelow PW 5 (pt 0 1) 5
#guard noneBelow P3 7 (pt 0 1) 16

/-! ## Forged witnesses (rule 9b) -/

def XP : MP Q2 := mulQ PPair (pt 0 2) 7
def wP : KWit := kw PPair 7 XP
def Y3 : MP Q2 := mulQ PPair (pt 0 2) 3
def w3 : KWit := kw PPair 7 Y3

#guard kcw PPair 7 XP wP && !kcw PPair 7 Y3 w3
-- forged traces: q = 0 (every trace 0) and q·p (every trace ≡ 0): refused by the Bézout check
#guard !kcw PPair 7 Y3 { w3 with q := [] }
#guard !kcw PPair 7 Y3 { w3 with q := w3.q.map fun ab => (7 * ab.1, 7 * ab.2) }
-- a non-canonical but valid q (q + u): accepted (the trace sees q mod u only)
#guard kcw PPair 7 XP { wP with q := (coeffs (qPoly (-2) wP.q + XP.u)).map fun z => (z.re, z.im) }
-- wrong centre, wrong multiplicity, an extra centre of multiplicity 0, a duplicate residue
#guard !kcw PPair 7 XP { wP with cen := [(5, 2)] }
#guard !kcw PPair 7 XP { wP with cen := [(6, 1)] }
#guard !kcw PPair 7 XP { wP with cen := [(6, 2), (3, 0)] }
#guard !kcw PPair 7 XP { wP with cen := [(6, 1), (13, 1)] }
-- the same centre written as 6 + 7: accepted
#guard kcw PPair 7 XP { wP with cen := [(13, 2)] }
-- an empty centre list on a pair (pretending the points are at ∞): refused
#guard !kcw PPair 7 XP { wP with cen := [] }
-- a forged squarefree witness
#guard !kcw PPair 7 XP { wP with sqS := [] }
-- odd Weierstrass multiplicity (3D on PInf at p = 7: centres 2, and 3 a root of P̄): refused,
-- with the honest witnesses and with a forged even claim
#guard (kw PInf 7 (mulQ PInf (pt 0 1) 3)).cen == [(2, 1), (3, 1)]
#guard !kc PInf 7 (mulQ PInf (pt 0 1) 3)
#guard !kcw PInf 7 (mulQ PInf (pt 0 1) 3) { kw PInf 7 (mulQ PInf (pt 0 1) 3) with cen := [(3, 2)] }
-- a Weierstrass pair split into two claims at the same residue
#guard !kcw PW 5 (mulQ PW (pt 0 1) 5) { kw PW 5 (mulQ PW (pt 0 1) 5) with cen := [(4, 1), (9, 1)] }

/-! ## The review's forgeries (H-1), permanent tests -/

-- forgery 1: X = div(x³ + 7y) + 6∞ on PPair, principal, semi-reduced, degree 6 > g = 2, balanced
-- at the centre 0 at p = 7 (the prototype accepted it)
def XF : MP Q2 := ⟨ofList ([-196, 0, 0, -98, -147, -49, 1].map fun q : ℚ => (q : Q2)),
  ofList ([0, 0, 0, -1/7].map fun q : ℚ => (q : Q2))⟩
#guard XF.u.leadingCoeff == 1 && (polyQF (-2) PPair - XF.v * XF.v) % XF.u == 0
#guard !validRed (polyQF (-2) PPair) XF
#guard !kc PPair 7 XF
-- forgery 2: three points on one branch over 0 on y² = 1 + x(x−3)(x−6)(x⁴+1) (genus 3), at p = 3:
-- the prototype accepted it when told g = 2; here g is computed from deg P = 7, and p ≤ g refuses
def PG : Lvl 0 := X ^ 7 - 9 * X ^ 6 + 18 * X ^ 5 + X ^ 3 - 9 * X ^ 2 + 18 * X + 1
def XG : MP Q2 := ⟨ofList ([0, 18, -9, 1].map fun q : ℚ => (q : Q2)), 1⟩
#guard genus PG == 3 && validRed (polyQF (-2) PG) XG
#guard !kc PG 3 XG
-- and its p = 7 status is decided by the criterion on the same data (not in the kernel there)
#guard !kc PG 7 XG

/-! ## Degenerate inputs -/

-- X = 0, a non-monic u, deg v ≥ deg u, u ∤ f − v², deg P even: refused
#guard !kc PPair 7 MP.zero
#guard !kc PPair 7 { XP with u := CPolynomial.C (2 : Q2) * XP.u }
#guard !kc PPair 7 { XP with v := XP.v + XP.u }
#guard !kc PPair 7 { XP with v := XP.v + 1 }
#guard !validRed (polyQF (-2) (X ^ 6 + 1)) (pt 0 1)
-- p = 2, p dividing lc(P), a prime of bad reduction (P̄ not squarefree)
#guard !kc PPair 2 XP
#guard !kc (5 * X ^ 5 + 1) 5 (pt 0 1)
#guard !kc (X ^ 5 + 6 * X + 1) 3 (mulQ (X ^ 5 + 6 * X + 1) (pt 0 1) 4)

/-! ## The run, end to end (path tests) -/

-- the inputs (ADR 0023 Appendix B's path test, and an order-5 torsion divisor)
def inp (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

def sP : Lvl 0 := (1600/2869 : ℚ) * X ^ 3 + (2000/2869 : ℚ) * X ^ 2 + (2500/2869 : ℚ) * X + (3125/2869 : ℚ)
def tP : Lvl 0 := (-320/2869 : ℚ) * X ^ 4 + (-400/2869 : ℚ) * X ^ 3 + (-500/2869 : ℚ) * X ^ 2 +
  (-625/2869 : ℚ) * X + (256/2869 : ℚ)
def res0 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def i0 : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat (-1))) .y))
-- y² = x⁵ + 1, ∫ dx/(x y): D = 2((0, 1) − ∞), of order 5
def resT : TorCert := ⟨⟨1, (-1/5 : ℚ) * X, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
-- the irrational point (−2, √−29) (ADR 0023's iIrr): D over ℚ(√−29)
def iIrr : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat 2)) .y))
def rIrr : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -29, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/29⟩, ⟨0, 0, 0⟩⟩

def kindK {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} : KResult K i → String
  | .jac (.base _) => "base"
  | .jac (.notElementaryJac ..) => "notElementaryJac"
  | .jac (.refused _ w) => s!"jac refused {repr w}"
  | .notElementaryK c _ => s!"notElementaryK p={c.e.p} s={c.e.s} k={c.e.k} m={c.m}"
  | .refused _ w => s!"refused {repr w}"

def runK (i : HypInput) (r : Option TorCert) (b : SearchBounds) (bK : KBounds) : String :=
  kindK (rischK (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => r) b bK i)

#guard checkRes i0 res0 && checkRes iT resT && checkRes iIrr rIrr
-- ADR 0023's search skipped (maxP = 0): the kernel test answers at p = 3, m = 29
#guard runK i0 (some res0) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "notElementaryK p=3 s=0 k=1 m=29"
-- ADR 0023's search succeeds first: its answer is kept (T13)
#guard runK i0 (some res0) ⟨3, 2, 60⟩ ⟨10, 3⟩ == "notElementaryJac"
-- torsion: ADR 0023's enumeration finds n = 5 first; with maxN = 1 the kernel test answers m = 5
#guard runK iT (some resT) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "jac refused Risch.Jac.JacRefuse.torsion 5"
#guard runK iT (some resT) ⟨0, 0, 1⟩ ⟨10, 3⟩ == "refused Risch.JacK.KRefuse.torsionK 5"
-- irrational residue data: p = 3 splits in ℚ(√−29) (s = 1 first)
#guard runK iIrr (some rIrr) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "notElementaryK p=3 s=1 k=1 m=29"
-- the bounds: no prime (maxP = 2) refuses; no residue witnesses and bad ones as ADR 0023
#guard runK i0 (some res0) ⟨0, 0, 60⟩ ⟨2, 3⟩ ==
  "refused Risch.JacK.KRefuse.noPrime { maxP := 0, maxK := 0, maxN := 60 } { maxP := 2, maxK := 3 }"
#guard runK i0 none ⟨0, 0, 60⟩ ⟨10, 3⟩ == "jac refused Risch.Jac.JacRefuse.noResidue"
#guard runK i0 (some { res0 with e := 0 }) ⟨0, 0, 60⟩ ⟨10, 3⟩ == "jac refused Risch.Jac.JacRefuse.badResidue"

/-! ## Forged certificates at the checker (rule 9b) -/

instance : Fact (¬ IsSquare res0.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare rIrr.d) := QF.fact_not_isSquare (by decide)

def cOK : KCert := (searchK ⟨10, 3⟩ i0 res0).getD ⟨res0, eR 0, 0, ⟨[], [], [], []⟩⟩
def cIrr : KCert := (searchK ⟨10, 3⟩ iIrr rIrr).getD ⟨rIrr, eR 0, 0, ⟨[], [], [], []⟩⟩
#guard checkK i0 cOK && checkK iIrr cIrr && !checkKTor i0 cOK
-- m = 0, m = 1 (X = D: not in the kernel), a wrong m (28)
#guard !checkK i0 { cOK with m := 0 } && !checkK i0 { cOK with m := 1 } && !checkK i0 { cOK with m := 28 }
-- a composite p, p = 2
#guard !checkK i0 { cOK with e := { cOK.e with p := 9 } }
#guard !checkK i0 { cOK with e := { cOK.e with p := 2 } }
-- irrational data: the other square root's s with this sk, a precision claim beyond the Hensel
-- lift, k = 0, an sk that is not a root
#guard !checkK iIrr { cIrr with e := { cIrr.e with s := 2 } }
#guard !checkK iIrr { cIrr with e := { cIrr.e with k := 5 } }
#guard !checkK iIrr { cIrr with e := { cIrr.e with k := 0 } }
#guard !checkK iIrr { cIrr with e := { cIrr.e with sk := cIrr.e.sk + 1 } }
-- genus 4 is outside the run's scope (deg P = 9); `checkK` itself has no genus conjunct (v1.1)
#guard !inScopeK (inp (X ^ 9 + 1) (.inv (.mul .x .y)))
-- the torsion certificate on non-torsion data, and the non-torsion one on torsion data
#guard !checkKTor i0 { cOK with m := 29 }
#guard checkKTor iT ⟨resT, eR 3, 5, ⟨[], [], [], []⟩⟩ && !checkKTor iT ⟨resT, eR 3, 4, ⟨[], [], [], []⟩⟩

/-! ## Targeted controls (each check alone refuses a forgery; found for the mutation table) -/

/-- The producer's `q` recomputed for a (possibly forged) centre list. -/
def kwq (P : Lvl 0) (p : ℕ) [Fact (Nat.Prime p)] (Y : MP Q2) (cen : List (ℕ × ℕ)) : KWit :=
  let w := kw P p Y
  let a := freeRes p cen
  let q := (bezout1 ((CPolynomial.X - CPolynomial.C (((a : ℚ)) : Q2)) ^ (cen.length + genus P))
    Y.u).1 % Y.u
  { w with cen := cen, q := (coeffs q).map fun z => (z.re, z.im) }

-- odd Weierstrass multiplicity alone: 8D on P3 at p = 7 has the single centre 2 (a root of P̄) of
-- multiplicity 3 and no other finite centre (no trace is computed)
#guard (kw P3 7 (mulQ P3 (pt 0 1) 8)).cen == [(2, 3)]
#guard !kc P3 7 (mulQ P3 (pt 0 1) 8)
-- a duplicated centre hides an unbalanced double point (2D on PW at p = 5, one branch over 0):
-- claimed as [(0, 1), (5, 1)] with q recomputed for that claim, every trace gains the factor x
#guard !kcw PW 5 (mulQ PW (pt 0 1) 2) (kwq PW 5 (mulQ PW (pt 0 1) 2) [(0, 1), (5, 1)])
-- an extra centre of multiplicity 0 with q recomputed: refused by the multiplicity check (it would be
-- harmless: no points there, so the trace check still refuses the non-kernel 3D)
#guard kcw PPair 7 XP (kwq PPair 7 XP [(6, 2), (3, 0)]) == false
#guard !kcw PPair 7 Y3 (kwq PPair 7 Y3 ((kw PPair 7 Y3).cen ++ [(3, 0)]))
-- the certificate with residue witnesses that fail checkRes (the same D): refused
#guard !checkK i0 { cOK with res := { res0 with e := 0 } }
-- the torsion certificate with m = 0, and with failing residue witnesses
#guard !checkKTor iT ⟨resT, eR 3, 0, ⟨[], [], [], []⟩⟩
#guard !checkKTor iT ⟨{ resT with e := 0 }, eR 3, 5, ⟨[], [], [], []⟩⟩
-- genus 4 (y² = x⁹ + 1, the order-9 point (0, 1)): out of scope for the run
def resT9 : TorCert := ⟨⟨1, (-1/9 : ℚ) * X, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT9 : HypInput := inp (X ^ 9 + 1) (.inv (.mul .x .y))
#guard checkRes iT9 resT9 && !inScopeK iT9
#guard runK iT9 (some resT9) ⟨0, 0, 1⟩ ⟨10, 3⟩ ==
  "refused Risch.JacK.KRefuse.outOfScope { maxP := 0, maxK := 0, maxN := 1 }"
-- a bad prime: x⁵ − x + 1 at p = 19 (19 ∣ disc = 2869): the producer's squarefree witness fails
#guard !kc (X ^ 5 - X + 1) 19 (mulQ (X ^ 5 - X + 1) (pt 1 1) 2)

/-! ## Mutation control: the trace is load-bearing -/

-- 2D on PW at p = 5 is a double point at the non-Weierstrass centre 0, both points on one branch
-- (not in the kernel): with every check but the trace it would pass (the centres and the
-- Bézout check pass)
#guard (kw PW 5 (mulQ PW (pt 0 1) 2)).cen == [(0, 2)]
#guard !kc PW 5 (mulQ PW (pt 0 1) 2)

/-! ## The ADR 0027 review's forgeries and controls (v2, review M-1 and M-2; permanent tests)

Verbatim from the reviewer's `~/scratch/review-adr27/lean/Forge27.lean`, except its first item, the
T5 counterexample at `g = 0`. That item cannot be stated against v2's T5 (`hg : 1 ≤ g`); it is
recorded in the statement-level controls. -/

namespace Review

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac Risch.JacK Risch.JacK.Tests CompPoly

/-! ## M2 (`u` monic): reachable. `X = (2(x + 1), 2)` on `PPair` at `p = 7`: the point `(−1, 2)`
(centre 6, `P̄(6) = 4 ≠ 0`), `u` scaled by the unit 2. `CPolynomial`'s `%` by a non-monic `u` is
the field remainder scaled by `lc(u)⁻¹` (`Raw.mod`), so the Bézout check asks `x³q ≡ 2 (mod x + 1)`;
`q = −2 − u = −2x − 4` meets it, and the shift by `u` makes `tr` (which reads `u` as monic) exactly `0`. -/

def XM2 : MP Q2 := ⟨CPolynomial.C (2 : Q2) * (CPolynomial.X + 1), CPolynomial.C (2 : Q2)⟩
def wM2 : KWit := { Tests.wP with cen := [(6, 1)], q := [(-4, 0), (-2, 0)] }
-- every conjunct of kcheck but `u` monic holds:
#guard (polyQF (-2) PPair - XM2.v * XM2.v) % XM2.u == 0
#guard (((CPolynomial.X - CPolynomial.C ((0 : ℚ) : Q2)) ^ 3 * qPoly (-2) wM2.q) % XM2.u) == 1
#guard tr XM2.u (XM2.v * qPoly (-2) wM2.q) == 0
instance : Fact (Nat.Prime (eR 7).p) := ⟨by decide⟩
#guard finPart (eR 7) XM2.u == some (1, CPolynomial.X - CPolynomial.C (6 : ZMod 7))
-- the original refuses (only because `u` is not monic)
#guard !kcw PPair 7 XM2 wM2

/-! ## M5 (`u ∣ P − v²`): reachable. `u = (x + 1)(x − 1/7)` (one finite root at centre 6, one root in
the disc at `∞`), `v` the line through `(−1, 2)` and `(1/7, 2/343)`: the `∞`-root's term cancels the
finite one, so the trace is exactly `0`. Not on the curve at `1/7`. -/

def uM5 : Poly Q2 := (CPolynomial.X + 1) * (CPolynomial.X - CPolynomial.C ((1/7 : ℚ) : Q2))
-- v = a + b x with v(−1) = 2, v(1/7) = 2/343: b = (2/343 − 2)/(1/7 + 1), a = 2 + b
def bM5 : ℚ := (2/343 - 2) / (1/7 + 1)
def XM5 : MP Q2 := ⟨uM5, CPolynomial.C (((2 + bM5 : ℚ)) : Q2) + CPolynomial.C ((bM5 : ℚ) : Q2) * CPolynomial.X⟩
def wM5 : KWit := kw PPair 7 XM5
#guard wM5.cen == [(6, 1)]
#guard (polyQF (-2) PPair - XM5.v * XM5.v) % XM5.u != 0
#guard tr XM5.u (XM5.v * qPoly (-2) wM5.q) == 0
#guard !kc PPair 7 XM5

/-! ## M22 (`redEmb`'s precision): reachable. The point `(−3, 5√−2)` on `PPair` (`P(−3) = −50`),
at `p = 7` with `k = 0`, `sk = 0`: `|σ(√−2) − 0| = 1 ≤ 7⁰` for both `σ` (EmbAgrees holds). The trace
`T = 5√−2 · (−3)^{−3}` has `v₇(T.im) = 0`, so its reduction is unreadable at `k = 0`; without the
precision conjunct `embQ T = 0` reads as `0`. -/

def XM22 : MP Q2 := ⟨CPolynomial.X + 3, CPolynomial.C (⟨0, 5⟩ : Q2)⟩
def eM22 : PEmb := ⟨7, 0, 0, 0⟩
instance : Fact (Nat.Prime eM22.p) := ⟨by decide⟩
def wM22 : KWit := kprod PPair eM22 XM22
#guard (polyQF (-2) PPair - XM22.v * XM22.v) % XM22.u == 0 && XM22.u.natDegree == 1
#guard wM22.cen == [(4, 1)] && !ratMP XM22
#guard !kcheck PPair eM22 XM22 wM22

/-! ## M29 (`pembOK`: `p ∤ d`): reachable at the checker. A forged certificate for `iIrr` at its
ramified prime 29 (`s = sk = 0`, `k = 1`, `m = 1`). The run never gets there (`sqrtsFor 29 = []`, and
`D`'s `v` is not `29`-integral), but `checkK` takes any certificate: `X = D = 2(Q − ∞)` with `Q`
reducing to the Weierstrass point `(−2, 0)`, so `D̄ = 0`, and every check but `p ∤ d` passes. -/

instance : Fact (Nat.Prime 29) := ⟨by decide⟩
#guard sqrtsFor 29 iIrr rIrr == [] && (redMP 29 0 (resDiv iIrr.P rIrr)).isNone
def eR29 : PEmb := ⟨29, 0, 1, 0⟩
instance : Fact (Nat.Prime eR29.p) := ⟨by decide⟩
instance : Fact (¬ IsSquare (⟨rIrr, eR29, 1, ⟨[], [], [], []⟩⟩ : KCert).res.d) :=
  QF.fact_not_isSquare (by decide)
def cR29 : KCert := ⟨rIrr, eR29, 1, kprod iIrr.P eR29 (XK iIrr ⟨rIrr, eR29, 1, ⟨[], [], [], []⟩⟩)⟩
instance : Fact (¬ IsSquare cR29.res.d) := QF.fact_not_isSquare (by decide)
#guard cR29.w.cen == [(27, 2)]
#guard kcheck iIrr.P eR29 (XK iIrr cR29) cR29.w
#guard !checkK iIrr cR29

/-! ## A T7 control for `deg u ≤ g` (forgery 1 satisfies the pattern, so it controls T8/T9, not T7).
`P = 1 + x(x − 3)(x − 6)(x² + 1)` (genus 2, good at 3), `X = (x(x − 3)(x − 6), 1)`: three points on
one branch over `x̄ = 0`, so not in the pattern; `σ = 3 ≡ 0 (mod 3)`, so the trace reads `0`. Only
`deg u ≤ g` refuses it (mutant M3 accepts it: a T7 counterexample). -/

def P2c : Lvl 0 := X ^ 5 - 9 * X ^ 4 + 19 * X ^ 3 - 9 * X ^ 2 + 18 * X + 1
def X2c : MP Q2 := ⟨ofList ([0, 18, -9, 1].map fun q : ℚ => (q : Q2)), 1⟩
#guard genus P2c == 2 && (polyQF (-2) P2c - X2c.v * X2c.v) % X2c.u == 0
#guard (kw P2c 3 X2c).cen == [(0, 3)]
#guard tr X2c.u (X2c.v * qPoly (-2) (kw P2c 3 X2c).q) != 0
#guard (haveI : Fact (Nat.Prime (eR 3).p) := ⟨by decide⟩;
  redEmb (eR 3) (tr X2c.u (X2c.v * qPoly (-2) (kw P2c 3 X2c).q))) == some 0
#guard !kc P2c 3 X2c

/-! ## A genus-2 control for T8's `p ≠ 2` (the ADR cites a genus-1 example): on `iT`'s curve
`y² = x⁵ + 1` (`checkRes iT resT` passes), `X = (0, 1) − ∞` is valid, rational, of degree 1, and
`5X = div(y − 1)`. At `p = 2` the Lean `GoodRed` holds (`x⁵ + 1` is integral, monic, of odd degree, and
squarefree mod 2: `(x + 1)(x⁴ + x³ + x² + x + 1)`), and the pattern holds: `ȳ = −ȳ` in
characteristic 2, so both branch counts are 1. -/

#guard (mulQ (X ^ 5 + 1) (pt 0 1) 5).u == 1
#guard validRed (polyQF (-2) (X ^ 5 + 1)) (pt 0 1) && ratMP (pt 0 1)
#guard (haveI : Fact (Nat.Prime 2) := ⟨by decide⟩;
  (bezout1 (pbarPoly 2 (X ^ 5 + 1)) (CPolynomial.derivative (pbarPoly 2 (X ^ 5 + 1)))).1 *
    pbarPoly 2 (X ^ 5 + 1) +
  (bezout1 (pbarPoly 2 (X ^ 5 + 1)) (CPolynomial.derivative (pbarPoly 2 (X ^ 5 + 1)))).2 *
    CPolynomial.derivative (pbarPoly 2 (X ^ 5 + 1)) == 1)

/-! ## A control for T19's `p > g` (v2, review M-2): a genuine kernel element at `p = 3` in genus 3
(`P3`, `m = 20`, `X = 20·D`: one point at `∞` and a Weierstrass pair; spike classifier) is refused by
`g < p`, so T19 needs `p > g` in `Eligible`. -/

#guard ordMod 3 3 (pbarPoly 3 P3) ⟨CPolynomial.X, 1⟩ (ordFuelK 3 3) == some 20
#guard validRed (polyQF (-2) P3) (mulQ P3 (pt 0 1) 20) && (mulQ P3 (pt 0 1) 20).u.natDegree == 3
#guard !kc P3 3 (mulQ P3 (pt 0 1) 20)

end Review

end Risch.JacK.Tests
