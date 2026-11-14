import Risch

/-!
# ADR 0023's signed-off tests (Appendix B), against the library

Appendix B of ADR 0023 (signed off 2026-11-12, v3 final), verbatim except for this header and the
two parts' headers: part 1 (`~/scratch/adr23/TestsCantor.lean`, Cantor sanity against PARI/GP)
and part 2 (`~/scratch/adr23/Tests.lean`: the path test, the run and its characterized refusals,
the forgeries of rule 9b, degenerate witnesses, the torsion control, admissibility units, genus 3).
In the draft they compiled appended to `Draft.lean`; here they compile against `Risch.Jac`, whose
definitions are the draft's J1–J12 verbatim. Stage J5i.
-/

/-! ## Part 1: Cantor sanity (Appendix B, `TestsCantor.lean`) -/

namespace Risch.Jac.TestsCantor

open Risch Risch.Jac CompPoly

def cX : Poly ℚ := CPolynomial.X
def cC (q : ℚ) : Poly ℚ := CPolynomial.C q

/-! ## Cantor sanity over `ℚ` (PARI/GP: `exp/t4lib.gp`) -/

def P5 : Poly ℚ := cX ^ 5 - cX + 1
def D1 : MP ℚ := ⟨cX - 1, 1⟩
-- 2·((1,1) − ∞) = (x² − 2x + 1, 2x − 1)
#guard (cnsmul 2 P5 D1 2).u == cX ^ 2 - 2 * cX + 1
#guard (cnsmul 2 P5 D1 2).v == 2 * cX - 1
-- D1 + ι D1 = 0, and D1 − D1 = 0
#guard (cadd 2 P5 D1 D1.neg).u == 1
-- associativity on a sample: 3·D1 = D1 + 2·D1
#guard (cnsmul 2 P5 D1 3).u == (cadd 2 P5 D1 (cnsmul 2 P5 D1 2)).u
#guard (cnsmul 2 P5 D1 3).v == (cadd 2 P5 D1 (cnsmul 2 P5 D1 2)).v
-- validity of a computed multiple: `u ∣ P − v²`, `u` monic, `deg u ≤ g`
#guard ((P5 - (cnsmul 2 P5 D1 7).v * (cnsmul 2 P5 D1 7).v) % (cnsmul 2 P5 D1 7).u) == 0
#guard (cnsmul 2 P5 D1 7).u.leadingCoeff == 1
#guard decide ((cnsmul 2 P5 D1 7).u.natDegree ≤ 2)
-- KEEP (mutation M32): `n < 0` goes through `ι`: `(−2)·D1 = ι(2·D1)`
#guard (czsmul 2 P5 D1 (-2)).u == (cnsmul 2 P5 D1 2).u
#guard (czsmul 2 P5 D1 (-2)).v == -(cnsmul 2 P5 D1 2).v
-- the order mod 3 is 29 (t4)
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
def P5b : Poly (ZMod 3) := CPolynomial.X ^ 5 - CPolynomial.X + 1
#guard ordMod 3 2 P5b ⟨CPolynomial.X - 1, 1⟩ 800 == some 29
-- v2, M-5: `ordMod` iterates (one `cadd` per step, early exit); at `p = 23`, v1's cap
-- `23^6 ≈ 1.5·10⁸` would have built that many list cells; the fuel is now the Weil-type bound
instance : Fact (Nat.Prime 23) := ⟨by decide⟩
def P5c : Poly (ZMod 23) := CPolynomial.X ^ 5 - CPolynomial.X + 1
#guard ordFuel 23 2 == 1296
#guard (ordMod 23 2 P5c ⟨CPolynomial.X - 1, 1⟩ (ordFuel 23 2)).isSome
-- `citer` and `firstZero` agree with `cnsmul` on a sample, and `firstZero` finds the order
#guard (citer 2 P5b ⟨CPolynomial.X - 1, 1⟩ 7).u == (cnsmul 2 P5b ⟨CPolynomial.X - 1, 1⟩ 7).u
#guard (citer 2 P5b ⟨CPolynomial.X - 1, 1⟩ 29).u == 1
#guard firstZero 2 P5b ⟨CPolynomial.X - 1, 1⟩ 28 0 MP.zero == none

end Risch.Jac.TestsCantor

/-! # ADR 0023 draft v3 tests (Appendix B): compiled appended to `Draft.lean`

Cantor sanity (against PARI/GP), the path test (a genus-2 input end to end), the run and its
characterized refusal, forgeries (rule 9b), degenerate witnesses (checklist item 2), the torsion
control, and admissibility units. -/

namespace Risch.Jac.Tests

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "X" => Lvl.x 0

/-- The input with the stored integrand computed by `toH` (an honest front end). -/
def inp (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

instance : Fact (¬ IsSquare (-2 : ℚ)) := QF.fact_not_isSquare (by decide)

abbrev Q2 := QF (-2)
def qX : Poly Q2 := CPolynomial.X
def qC (q : ℚ) : Poly Q2 := CPolynomial.C ((q : ℚ) : Q2)



/-! ## The path test: `1/((x − 1)·sqrt(x⁵ − x + 1))` (genus 2), end to end -/

-- the curve's Bézout pair (PARI/GP `gcdext(f, f')`)
def sP : Lvl 0 := (1600/2869 : ℚ) * X ^ 3 + (2000/2869 : ℚ) * X ^ 2 + (2500/2869 : ℚ) * X + (3125/2869 : ℚ)
def tP : Lvl 0 := (-320/2869 : ℚ) * X ^ 4 + (-400/2869 : ℚ) * X ^ 3 + (-500/2869 : ℚ) * X ^ 2 +
  (-625/2869 : ℚ) * X + (256/2869 : ℚ)
def res0 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def i0 : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat (-1))) .y))
def c0 : JacCert := ⟨res0, ⟨3, 1, 2, 29, 0⟩⟩
instance : Fact (¬ IsSquare res0.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c0.res.d) := QF.fact_not_isSquare (by decide)
#guard checkCurve i0 res0.base
#guard checkSrcH i0
#guard checkDivisor i0 res0
#guard checkJac i0 c0
-- the residue divisor is `2·((1,1) − ∞)` (over `ℚ(√−2)`, rational)
#guard (resDiv i0.P res0).u.natDegree == 2
#guard (resDiv i0.P res0).u.coeff 1 == (((-2 : ℚ) : QF res0.d))
#guard (resDiv i0.P res0).u.coeff 0 == (((1 : ℚ) : QF res0.d))
-- the base divisor at `k = 2` is `(x² − 9x + 8, 26x − 27)` (PARI/GP)
#guard (baseB i0 c0).u.coeff 1 == (((-9 : ℚ) : QF c0.res.d))
#guard (baseB i0 c0).u.coeff 0 == (((8 : ℚ) : QF c0.res.d))
#guard (baseB i0 c0).v.coeff 1 == (((26 : ℚ) : QF c0.res.d))
#guard (baseB i0 c0).v.coeff 0 == (((-27 : ℚ) : QF c0.res.d))

/-! ## The run: `rischJac` with only the residue producer (v2: the run computes every `s`) -/

def kindJ {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    JacResult K i → String
  | .base _ => "base"
  | .notElementaryJac .. => "notElementaryJac"
  | .refused _ w => s!"refused {repr w}"

def runJ (i : HypInput) (r : Option TorCert) (b : SearchBounds) : String :=
  kindJ (rischJac (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => r) b i)

#guard runJ i0 (some res0) ⟨3, 2, 60⟩ == "notElementaryJac"
-- the characterized `unknown`: bounds too small (k ≤ 1), no residue witness
#guard runJ i0 (some res0) ⟨3, 1, 60⟩ == "refused Risch.Jac.JacRefuse.noCertificate { maxP := 3, maxK := 1, maxN := 60 }"
#guard runJ i0 none ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.noResidue"
-- residue witnesses that fail `checkRes` are refused before `D` is cited (rule 9c)
#guard runJ i0 (some { res0 with e := 0 }) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
#guard runJ i0 (some ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, 4, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- the honest `D` is not torsion of order `≤ 60`
#guard (torsionOrder i0 res0 60).isNone
-- the search's certificate is `c0`'s (p = 3, k = 2, m = 29, shift 0)
#guard (searchJac ⟨3, 2, 60⟩ i0 res0).map (fun c => (c.jp.p, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 2, 29, 0)

/-! ## v2, M-1: every square root of `d` mod `p` is computed by the run -/

-- both degree-1 primes above a split `p`; nothing for `p = 2`, an inert, a ramified `p`, or a
-- non-integral `d`
#guard sqrtsMod 3 (-2) == [1, 2]
#guard sqrtsMod 5 (-2) == []
#guard sqrtsMod 3 (-6) == []
#guard sqrtsMod 2 (-7) == []
#guard sqrtsMod 3 (1/3) == []
-- v3 (M-1′ (a)): for **rational** residue data `d` plays no role. `resM1` differs from `res0` only in
-- `d = −1` (3 inert, where v2 found nothing); both are canonical, and the search finds the same
-- certificate (every odd prime, `s = 0`). The re-review's pair `res0` / `resM1` now agrees.
def resM1 : TorCert := ⟨res0.base, 0, 1, -1, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare resM1.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 resM1 && ratRes i0 resM1 && ratRes i0 res0
#guard (searchJac ⟨3, 2, 60⟩ i0 resM1).map (fun c => (c.jp.p, c.jp.s, c.jp.k, c.jp.m, c.jp.shift)) ==
  (searchJac ⟨3, 2, 60⟩ i0 res0).map (fun c => (c.jp.p, c.jp.s, c.jp.k, c.jp.m, c.jp.shift))
#guard runJ i0 (some resM1) ⟨3, 2, 60⟩ == "notElementaryJac"
#guard sqrtsFor 3 i0 resM1 == [0] && sqrtsFor 2 i0 resM1 == []
-- an **irrational** residue point `(−2, √−29)` on `y² = x⁵ − x + 1`: the two primes above 3
-- (`s = 1`, `s = 2`) both certify, with the same `(k, m)` (Galois conjugation maps `D` to `−D = ιD`,
-- so the two reductions are `ι`-images: the ADR's note on M-1)
def iIrr : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat 2)) .y))
def rIrr : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -29, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/29⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare rIrr.d) := QF.fact_not_isSquare (by decide)
def cIrr (s : ℕ) : JacCert := ⟨rIrr, ⟨3, s, 2, 29, 0⟩⟩
instance (s : ℕ) : Fact (¬ IsSquare (cIrr s).res.d) := inferInstanceAs (Fact (¬ IsSquare rIrr.d))
#guard checkRes iIrr rIrr && checkJac iIrr (cIrr 1) && checkJac iIrr (cIrr 2) && !checkJac iIrr (cIrr 0)
#guard (baseB iIrr (cIrr 1)).v.coeff 0 != (((baseB iIrr (cIrr 1)).v.coeff 0).re : QF rIrr.d)

/-! ## v3, M-1′: canonical residue witnesses (the re-review's producer-choice pairs, now `badResidue`)

`checkDivisor` constrains `d` only up to its square class and `(nᵢ, e)` only up to `(c·nᵢ, e/c)`.
`canonRes` requires `d` a squarefree integer and `gcd(nᵢ) = 1`, so the cited `D` and the searched primes
are the input's. Each pair: the honest witnesses answer; the re-written ones are refused. -/

def res18 : TorCert := ⟨res0.base, 0, 1, -18, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare res18.d) := QF.fact_not_isSquare (by decide)
#guard !checkRes i0 res18 && !canonRes res18
#guard runJ i0 (some res18) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- the same field `ℚ(√−29)` written as `ℚ(√−261)` (`√−261 = 3√−29`), the same points
def rIrr9 : TorCert := ⟨rIrr.base, 0, 1, -261, [⟨⟨-2, 0⟩, ⟨0, 1/3⟩, 1⟩], ⟨0, -1/87⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare rIrr9.d) := QF.fact_not_isSquare (by decide)
#guard checkRes iIrr rIrr && !checkRes iIrr rIrr9
#guard runJ iIrr (some rIrr9) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- the scaling `(n, e) ↦ (c·n, e/c)` (`D ↦ c·D`)
def resS (c : ℤ) : TorCert := { res0 with places := [⟨⟨1, 0⟩, ⟨1, 0⟩, c⟩], e := ⟨1 / c, 0⟩ }
#guard checkRes i0 (resS 1) && !checkRes i0 (resS 2) && !checkRes i0 (resS 3)
#guard runJ i0 (some (resS 2)) ⟨3, 1, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- `d` not an integer (`−1/2`, the field `ℚ(√−2)` again): refused
def resHalf : TorCert := ⟨res0.base, 0, 1, -1/2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
#guard checkDivisor i0 resHalf && !canonRes resHalf && !checkRes i0 resHalf
-- irrational data use `sqrtsMod`: `−29` is a non-residue mod 7, so `p = 7` is skipped; at 3 both roots
#guard sqrtsFor 7 iIrr rIrr == [] && sqrtsFor 3 iIrr rIrr == [1, 2] && !ratRes iIrr rIrr
-- `n = −1` (the sign): canonical, and harmless (`−D` gives `ι`-images)
#guard checkRes i0 (resS (-1)) && runJ i0 (some (resS (-1))) ⟨3, 2, 60⟩ == "notElementaryJac"

/-! ## v3 final (re-review L-2″ (i)): `ratRes` is keyed on the computed `D`

The re-review's input `∫ dx/((x² − 2)·√(x⁵ − 4x + 2))`: places `(±√2, ±√2)` with `n = 1`, `e = 1/4`,
`d = 2`. The points are irrational but `D` is Galois-stable, so its Mumford pair is rational. Before
this change the search tried only primes where 2 splits (not 3, 5, 11, 13); now every odd prime, and
the certificate `(11, 0, 3, 49, 0)` at the inert 11 is checked and searched. -/

def sP2 : Lvl 0 := (-6400/13259 : ℚ) * X ^ 3 + (-4000/13259 : ℚ) * X ^ 2 + (-2500/13259 : ℚ) * X + (-3125/26518 : ℚ)
def tP2 : Lvl 0 := (1280/13259 : ℚ) * X ^ 4 + (800/13259 : ℚ) * X ^ 3 + (500/13259 : ℚ) * X ^ 2 + (625/26518 : ℚ) * X + (-4096/13259 : ℚ)
def iQ2 : HypInput := inp (X ^ 5 - 4 * X + 2) (.inv (.mul (.add (.mul .x .x) (.rat (-2))) .y))
def rQ2 : TorCert := ⟨⟨sP2, tP2, 0, .sol 0⟩, (-1/2 : ℚ) * X ^ 0, (1/4 : ℚ) * X, 2,
  [⟨⟨0, 1⟩, ⟨0, 1⟩, 1⟩, ⟨⟨0, -1⟩, ⟨0, -1⟩, 1⟩], ⟨1/4, 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare rQ2.d) := QF.fact_not_isSquare (by decide +kernel)
def cQ2 : JacCert := ⟨rQ2, ⟨11, 0, 3, 49, 0⟩⟩
instance : Fact (¬ IsSquare cQ2.res.d) := QF.fact_not_isSquare (by decide +kernel)
#guard checkRes iQ2 rQ2 && ratRes iQ2 rQ2 && sqrtsMod 11 rQ2.d == []
#guard sqrtsFor 11 iQ2 rQ2 == [0] && sqrtsFor 3 iQ2 rQ2 == [0]
#guard checkJac iQ2 cQ2
-- the search over `p ≤ 11` (with 3, 5 now tried) finds a certificate
#guard (searchJac ⟨11, 3, 60⟩ iQ2 rQ2).isSome
#guard runJ iQ2 (some rQ2) ⟨11, 3, 60⟩ == "notElementaryJac"

/-! ## v2, M-4: a certificate at a bad-reduction prime (honest input)

`19 ∣ disc(x⁵ − x + 1) = 2869 = 19·151`, so `P̄` has a repeated root mod 19 and the Bézout pair is not
19-integral (v1's dropped conjuncts would reject). The kernel theorem does not need good reduction;
the certificate passes. -/

def c19 : JacCert := ⟨res0, ⟨19, 6, 2, 230, 0⟩⟩
instance : Fact (¬ IsSquare c19.res.d) := QF.fact_not_isSquare (by decide)
#guard !((List.range (pdeg sP + 1)).all fun i => pInt 19 (pcoeff sP i))
#guard checkJac i0 c19

/-! ## v2, M-5: genus 3 under the memory cap (t8's g3-3, `D = 2·[(0, 2) − ∞]`)

`y² = x⁷ − 2x⁶ + 2x⁵ − 2x⁴ + x³ + x² + 2x + 4`; t8 found `p = 3`, `m = 50`, `k = 4` for `(0, 2) − ∞`,
i.e. `(k, m) = (2, 25)` for this `D`. The whole run (the torsion enumeration to 30, the search) -/

def P_g33 : Lvl 0 := (4/1 : ℚ) * X ^ 0 + (2/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 2 + (1/1 : ℚ) * X ^ 3 + (-2/1 : ℚ) * X ^ 4 + (2/1 : ℚ) * X ^ 5 + (-2/1 : ℚ) * X ^ 6 + (1/1 : ℚ) * X ^ 7
def i_g33 : HypInput := inp P_g33 (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_g33 (d : ℚ) : TorCert := ⟨⟨(6370181/26392790 : ℚ) * X ^ 0 + (-588235/5278558 : ℚ) * X ^ 1 + (-19139/2639279 : ℚ) * X ^ 2 + (321217/13196395 : ℚ) * X ^ 3 + (340347/26392790 : ℚ) * X ^ 4 + (-369803/26392790 : ℚ) * X ^ 5, (456033/26392790 : ℚ) * X ^ 0 + (-471932/13196395 : ℚ) * X ^ 1 + (398679/26392790 : ℚ) * X ^ 2 + (16634/13196395 : ℚ) * X ^ 3 + (-36786/13196395 : ℚ) * X ^ 4 + (-12743/5278558 : ℚ) * X ^ 5 + (52829/26392790 : ℚ) * X ^ 6, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(2/1 : ℚ), 0⟩, 1⟩], ⟨(1/2 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare (r_g33 (-2)).d) := QF.fact_not_isSquare (by decide)
#guard genus i_g33.P == 3 && checkRes i_g33 (r_g33 (-2))
#guard (searchJac ⟨3, 2, 30⟩ i_g33 (r_g33 (-2))).map (fun c => (c.jp.p, c.jp.s, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 0, 2, 25, 0)
#guard runJ i_g33 (some (r_g33 (-2))) ⟨3, 2, 30⟩ == "notElementaryJac"

/-! ## Forgeries (rule 9b) and degenerate witnesses (checklist item 2) -/

def withJ (j : JacPrime) : JacCert := ⟨res0, j⟩
-- wrong multiplier `m ± 1`, `m = 0`, a multiple of the true order is fine
#guard !checkJac i0 (withJ ⟨3, 1, 2, 28, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 2, 30, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 2, 0, 0⟩)
#guard checkJac i0 (withJ ⟨3, 1, 2, 58, 0⟩)
-- `k = 0` (B = 0) and `k = 1` (ū_B = (x − 1)² not squarefree)
#guard !checkJac i0 (withJ ⟨3, 1, 0, 29, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 1, 29, 0⟩)
-- p = 2, p not prime, s wrong, shift out of range
#guard !checkJac i0 (withJ ⟨2, 0, 2, 29, 0⟩)
#guard !checkJac i0 (withJ ⟨9, 1, 2, 29, 0⟩)
-- v3: rational residue data, so `s` is irrelevant: `s = 0` (which `s² ≡ d` would reject) is accepted
#guard checkJac i0 (withJ ⟨3, 0, 2, 29, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 2, 29, 1⟩)
-- a wrong place (β = −1: the residue equation fails), `e = 0`, a square `d`
#guard !checkJac i0 ⟨⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨-1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩, ⟨3, 1, 2, 29, 0⟩⟩
#guard !checkJac i0 ⟨⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨0, 0⟩, ⟨0, 0, 0⟩⟩, ⟨3, 1, 2, 29, 0⟩⟩
#guard !checkJac i0 ⟨⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, 4, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩, ⟨3, 1, 2, 29, 0⟩⟩
-- KEEP (mutation M2; rule 9b, a false-claim forgery): `p = 2` on the **order-5** divisor of
-- `1/(x·sqrt(x⁵ + 1))` with `d = −7` (unramified at 2): every conjunct but `p ≠ 2` passes
-- (`B` admissible mod 2, `E ≡ B`, `E ≠ B` at `m = 1`), yet `D` is torsion
def pbarOf (p : ℕ) (P : Lvl 0) : List (ZMod p) := (List.range (pdeg P + 1)).map fun i => modP p (pcoeff P i)
def iT5 : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
def resT7 : TorCert := ⟨⟨1, -X / 5, 0, .sol 0⟩, 0, 1, -7, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def cT2 : JacCert := ⟨resT7, ⟨2, 1, 2, 1, 0⟩⟩
instance : Fact (¬ IsSquare resT7.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare cT2.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes iT5 resT7 && torsionOrder iT5 resT7 60 == some 5
#guard admissible 2 1 (genus iT5.P) (pbarOf 2 iT5.P) (baseB iT5 cT2) &&
  congNe 2 1 (baseE iT5 cT2) (baseB iT5 cT2)
#guard !checkJac iT5 cT2
-- KEEP (mutation M1; an evidence forgery: no false-claim forgery with composite `p` was found,
-- see the ADR): `p = 4` on `i0` with `d = −7`, every conjunct but primality passing
def res7 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -7, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def c4 : JacCert := ⟨res7, ⟨4, 1, 1, 5, 0⟩⟩
instance : Fact (¬ IsSquare res7.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c4.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 res7
#guard admissible 4 1 (genus i0.P) (pbarOf 4 i0.P) (baseB i0 c4) &&
  congNe 4 1 (baseE i0 c4) (baseB i0 c4)
#guard !checkJac i0 c4
-- v3 (M-1′ (a)): `p ∣ d` (`d = −6`, `p = 3`, `s = 0`) on `i0`, whose residue data are rational, is
-- now an **honest** certificate (v2's M4 KEEP forgery): `d` plays no role for rational data
def res3 : TorCert := ⟨res0.base, 0, 1, -6, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def c3 : JacCert := ⟨res3, ⟨3, 0, 2, 29, 0⟩⟩
instance : Fact (¬ IsSquare res3.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c3.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 res3 && checkJac i0 c3
-- KEEP (mutation M5, v3; an evidence forgery on **irrational** data): `iIrr` (`d = −29`) at
-- `p = 19` with `s = 8` (`8² ≡ 7`, but `−29 ≡ 9`; the true roots are 3 and 16): every conjunct but
-- `s² ≡ d` passes
def cM5 : JacCert := ⟨rIrr, ⟨19, 8, 2, 230, 0⟩⟩
instance : Fact (¬ IsSquare cM5.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes iIrr rIrr && !ratRes iIrr rIrr && pInt 19 rIrr.d && modP 19 rIrr.d ≠ 0 &&
  admissible 19 8 (genus iIrr.P) (pbarOf 19 iIrr.P) (baseB iIrr cM5) &&
  congNe 19 8 (baseE iIrr cM5) (baseB iIrr cM5)
#guard !checkJac iIrr cM5
-- KEEP (mutation M7; an evidence forgery): `lc(P) ≡ 0 (mod p)`: `y² = 5x⁵ + x² − x + 1`, `p = 5`,
-- `d = −1`, `s = 2`, `(k, m) = (5, 20)`; `P̄ = x² − x + 1` has even degree, so the kernel theorem's
-- `Odd (deg f̄)` fails; every other conjunct passes
def P_m7c : Lvl 0 := (1/1 : ℚ) * X ^ 0 + (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 2 + (5/1 : ℚ) * X ^ 5
def i_m7c : HypInput := inp P_m7c (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_m7c (d : ℚ) : TorCert := ⟨⟨(18127/18419 : ℚ) * X ^ 0 + (30575/36838 : ℚ) * X ^ 1 + (950/18419 : ℚ) * X ^ 2 + (-16825/36838 : ℚ) * X ^ 3, (-292/18419 : ℚ) * X ^ 0 + (-6847/36838 : ℚ) * X ^ 1 + (-6115/36838 : ℚ) * X ^ 2 + (-190/18419 : ℚ) * X ^ 3 + (3365/36838 : ℚ) * X ^ 4, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def c7 : JacCert := ⟨r_m7c (-1), ⟨5, 2, 5, 20, 0⟩⟩
instance : Fact (¬ IsSquare (r_m7c (-1)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c7.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i_m7c (r_m7c (-1)) && admissible 5 2 (genus i_m7c.P) (pbarOf 5 i_m7c.P) (baseB i_m7c c7) &&
  congNe 5 2 (baseE i_m7c c7) (baseB i_m7c c7)
#guard !checkJac i_m7c c7
-- KEEP (mutation M21; ADR 0020's N8 pattern): the stored integrand is `i0`'s, the source is `0`;
-- every check but `checkSrcH` passes
def iSrc : HypInput := ⟨i0.P, .rat 0, i0.A, i0.B⟩
#guard checkCurve iSrc res0.base && checkDivisor iSrc res0 && !checkSrcH iSrc
#guard !checkJac iSrc c0
-- KEEP (mutation M23; an evidence forgery): genus 1, `y² = x³ − x + 1`, `d = −2`, `p = 3`, `s = 1`,
-- `(k, m) = (1, 7)`: every conjunct but `5 ≤ deg P` passes (genus 1 is ADR 0020's)
def P_g1a : Lvl 0 := (1/1 : ℚ) * X ^ 0 + (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 3
def i_g1a : HypInput := inp P_g1a (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_g1a (d : ℚ) : TorCert := ⟨⟨(27/23 : ℚ) * X ^ 0 + (18/23 : ℚ) * X ^ 1, (4/23 : ℚ) * X ^ 0 + (-9/23 : ℚ) * X ^ 1 + (-6/23 : ℚ) * X ^ 2, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def cg1 : JacCert := ⟨r_g1a (-2), ⟨3, 1, 1, 7, 0⟩⟩
instance : Fact (¬ IsSquare (r_g1a (-2)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare cg1.res.d) := QF.fact_not_isSquare (by decide)
#guard checkCurve i_g1a (r_g1a (-2)).base && checkSrcH i_g1a && checkDivisor i_g1a (r_g1a (-2)) &&
  admissible 3 1 (genus i_g1a.P) (pbarOf 3 i_g1a.P) (baseB i_g1a cg1) &&
  congNe 3 1 (baseE i_g1a cg1) (baseB i_g1a cg1)
#guard !checkJac i_g1a cg1
-- KEEP (mutation M22; an evidence forgery): even degree, `y² = x⁶ + x² − x + 1`, `d = −1`, `p = 5`,
-- `s = 2`, `(k, m) = (3, 9)`: every conjunct but `Odd (deg P)` passes (with two points at `∞`, Cantor's
-- reduced pairs are not unique representatives, so `E ≠ B` would not mean distinct classes)
def P_e6c : Lvl 0 := (1/1 : ℚ) * X ^ 0 + (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 2 + (1/1 : ℚ) * X ^ 6
def i_e6c : HypInput := inp P_e6c (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_e6c (d : ℚ) : TorCert := ⟨⟨(37444/37423 : ℚ) * X ^ 0 + (33216/37423 : ℚ) * X ^ 1 + (-1392/37423 : ℚ) * X ^ 2 + (-23304/37423 : ℚ) * X ^ 3 + (-18492/37423 : ℚ) * X ^ 4, (21/37423 : ℚ) * X ^ 0 + (-4186/37423 : ℚ) * X ^ 1 + (-5536/37423 : ℚ) * X ^ 2 + (232/37423 : ℚ) * X ^ 3 + (3884/37423 : ℚ) * X ^ 4 + (3082/37423 : ℚ) * X ^ 5, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def ce6 : JacCert := ⟨r_e6c (-1), ⟨5, 2, 3, 9, 0⟩⟩
instance : Fact (¬ IsSquare (r_e6c (-1)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare ce6.res.d) := QF.fact_not_isSquare (by decide)
#guard checkCurve i_e6c (r_e6c (-1)).base && checkSrcH i_e6c && checkDivisor i_e6c (r_e6c (-1)) &&
  admissible 5 2 (genus i_e6c.P) (pbarOf 5 i_e6c.P) (baseB i_e6c ce6) &&
  congNe 5 2 (baseE i_e6c ce6) (baseB i_e6c ce6)
#guard !checkJac i_e6c ce6
-- genus 1 (deg 3) is ADR 0020's: refused here
def i1 : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard !checkRes i1 ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [], 0, ⟨0, 0, 0⟩⟩
-- a source mismatch (stored integrand not the source)
def iBad : HypInput := ⟨X ^ 5 - X + 1, .inv (.mul (.add .x (.rat (-1))) .y), 0, 0⟩
#guard !checkJac iBad c0

/-! ## Admissibility and congruence units (over `ℚ(√−2)`, `p = 3`, `s = 1`) -/

def Pbar3 : List (ZMod 3) := [1, -1, 0, 0, 0, 1]
-- admissible: (x − 1)(x − 2) mod 3, not Weierstrass
#guard admissible 3 1 2 Pbar3 ⟨qX ^ 2 - 9 * qX + 8, 26 * qX - 27⟩
-- not squarefree: (x − 1)²
#guard !admissible 3 1 2 Pbar3 ⟨qX ^ 2 - 2 * qX + 1, 2 * qX - 1⟩
-- not split: x² + 1 is irreducible mod 3
#guard !admissible 3 1 2 Pbar3 ⟨qX ^ 2 + 1, 0⟩
-- degree 0, degree 3 > g
#guard !admissible 3 1 2 Pbar3 (⟨1, 0⟩ : MP Q2)
#guard !admissible 3 1 2 Pbar3 ⟨(qX - 1) * (qX - 3) * (qX - 5), 0⟩
-- not p-integral
#guard !admissible 3 1 2 Pbar3 ⟨qX - qC (1/3), 0⟩
-- a root of P̄ (Weierstrass mod 3): P̄ = x⁵ − x + 1 has no root mod 3; use a curve that has one
def PbarW : List (ZMod 3) := [0, 1, 0, 0, 0, 1]   -- x⁵ + x, root 0
#guard !admissible 3 1 2 PbarW ⟨qX - 3, 0⟩
#guard admissible 3 1 2 PbarW ⟨qX - 1, 0⟩
-- congruence: equal, different degree, different mod p, non-integral, equal pairs
-- KEEP (mutation M29): only the `√d`-coefficient is not `p`-integral (`x − √−2/3` against `x`);
-- read as `0` it would match
#guard !congNe 3 1 (⟨qX - CPolynomial.C (⟨0, 1/3⟩ : Q2), qC 1⟩ : MP Q2) ⟨qX, qC 1⟩
#guard congNe 3 1 (⟨qX - 4, qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - 1, qC 1⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX ^ 2 - 4, qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - 5, qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - 4, qC 2⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - qC (1/3), qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
-- an irrational coefficient: `√−2 ↦ s`; `s = 1` and `s = 2` both satisfy `s² ≡ −2 (mod 3)` and
-- give different primes `𝔭` (the two degree-1 primes above 3)
def qS : Poly Q2 := CPolynomial.C (⟨0, 1⟩ : Q2)
#guard congNe 3 1 (⟨qX - qS, qC 1⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 2 (⟨qX - qS, qC 1⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard congNe 3 2 (⟨qX - qS, qC 1⟩ : MP Q2) ⟨qX - 2, qC 1⟩

/-! ## The shift menu: `0` and the rational roots of `P` -/

#guard (shiftMenu (-2) (X ^ 5 - X + 1)).length == 1
#guard (shiftMenu (-2) (X ^ 5 + X)).length == 2
#guard ((shiftMenu (-2) (X ^ 5 + X)).getD 1 MP.zero).u == qX

/-! ## A shifted certificate (KEEP, mutation M31): `1/((x − 1)·sqrt(x⁵ + x⁴ − x))`, `D = 2·[(1, 1) − ∞]`

`P` has the rational root `0`, so the menu is `[0, (x, 0)]`. Within `p ≤ 13`, `k ≤ 1`, only the shift
`T = (x, 0)` gives a certificate: `(p, s, k, m, shift) = (13, 5, 1, 7, 1)`. -/

def P_s7 : Lvl 0 := (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 4 + (1/1 : ℚ) * X ^ 5
def i_s7 : HypInput := inp P_s7 (.inv (.mul (.add .x (.rat (-1/1 : ℚ))) .y))
def r_s7 (d : ℚ) : TorCert := ⟨⟨(3/283 : ℚ) * X ^ 0 + (-4/283 : ℚ) * X ^ 1 + (-1504/283 : ℚ) * X ^ 2 + (-1780/283 : ℚ) * X ^ 3, (-1/1 : ℚ) * X ^ 0 + (-3/283 : ℚ) * X ^ 1 + (4/283 : ℚ) * X ^ 2 + (372/283 : ℚ) * X ^ 3 + (356/283 : ℚ) * X ^ 4, 0, .sol 0⟩, 0, 1, d, [⟨⟨(1/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def cS : JacCert := ⟨r_s7 (-1), ⟨13, 5, 1, 7, 1⟩⟩
instance : Fact (¬ IsSquare (r_s7 (-1)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare cS.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i_s7 (r_s7 (-1)) && (shiftMenu (r_s7 (-1)).d i_s7.P).length == 2
#guard checkJac i_s7 cS
-- v3 (M-1′): the scaled witnesses `(3n, e/3)` (`D ↦ 3D`) are refused
def rS (c : ℤ) : TorCert := { r_s7 (-1) with places := [⟨⟨1, 0⟩, ⟨1, 0⟩, c⟩], e := ⟨1 / c, 0⟩ }
#guard !checkRes i_s7 (rS 3) && runJ i_s7 (some (rS 3)) ⟨13, 1, 30⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- v3: rational residue data, so every odd prime is tried with `s = 0`; still, at every prime `≤ 13`,
-- shift 0 with `k ≤ 1` never certifies, and the search's first certificate uses the shift
#guard [3, 5, 7, 11, 13].all fun p => (List.range 2).all fun k => (List.range 40).all fun m =>
  !checkJac i_s7 ⟨r_s7 (-1), ⟨p, 0, k, m, 0⟩⟩
#guard (searchJac ⟨13, 1, 30⟩ i_s7 (r_s7 (-1))).map (fun c => (c.jp.p, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 1, 11, 1)
#guard kindJ (rischJac (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some (r_s7 (-1))) ⟨13, 1, 30⟩ i_s7) == "notElementaryJac"

/-! ## The torsion control: `1/(x·sqrt(x⁵ + 1))`, residue divisor of order 5: never certified -/

def resT : TorCert := ⟨⟨1, -X / 5, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
instance : Fact (¬ IsSquare resT.d) := QF.fact_not_isSquare (by decide)
#guard checkDivisor iT resT
#guard (cnsmul (genus iT.P) (polyQF (-2) iT.P) (resDiv iT.P resT) 5).u == 1
#guard checkRes iT resT
#guard (searchJac ⟨13, 6, 60⟩ iT resT).isNone
-- the torsion side: the enumeration finds the order, and the run cites it
#guard torsionOrder iT resT 60 == some 5
-- v3 (M-1′): the scaled witnesses `(5n, e/5)` would cite `torsion 1` for `5·D`; refused instead
def resTS (c : ℤ) : TorCert := { resT with places := [⟨⟨0, 0⟩, ⟨1, 0⟩, c⟩], e := ⟨1 / c, 0⟩ }
#guard !checkRes iT (resTS 5) && runJ iT (some (resTS 5)) ⟨13, 6, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
#guard torsionOrder iT resT 4 == none
#guard runJ iT (some resT) ⟨13, 6, 60⟩ == "refused Risch.Jac.JacRefuse.torsion 5"
-- below the order, the search still finds nothing: a characterized `noCertificate`
#guard runJ iT (some resT) ⟨13, 6, 4⟩ == "refused Risch.Jac.JacRefuse.noCertificate { maxP := 13, maxK := 6, maxN := 4 }"

end Risch.Jac.Tests
