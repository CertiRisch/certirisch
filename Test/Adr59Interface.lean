import Risch.Roots.OfFactor

/-!
# ADR 0059 stage 59-I: the interface, `ℚ`'s root system and number fields

Guards from the signed-off draft (v2, Appendix B's `ℚ` and `NF` rows) and the interface's sanity
test (R-S20, review L-4).
-/

namespace Risch.Roots.T59I
open CompPoly Risch Risch.GC Risch.Roots Risch.NumField Risch.AlgC Risch.AlgC.F2

/-- The same elements, as sets (both lists duplicate-free). -/
def sameSet {K : Type} [DecidableEq K] (l m : List K) : Bool :=
  l.length == m.length && l.all (· ∈ m) && m.all (· ∈ l)

-- `ℚ` through the interface: the root `0` included, `z² + 1` without roots
#guard sameSet (rootSystemQ.roots (CPolynomial.X * (CPolynomial.X - CPolynomial.C (1 / 3)) *
  (CPolynomial.X * CPolynomial.X + 1))) [0, 1 / 3]
#guard rootSystemQ.roots 0 == []

-- R-S20: `Complete` is not trivial (the empty finder misses the root `0` of `z`)
example : ¬ (RootFinder.empty ℚ).Complete := RootFinder.empty_not_complete
#guard (RootFinder.empty ℚ).roots CPolynomial.X == [] && rootSystemQ.roots CPolynomial.X == [0]

-- a number field: `ℚ(√2)`
def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)
def r2 : NF P2 := NF.gen
def ZN : Poly (NF P2) := CPolynomial.X
def CN (a : NF P2) : Poly (NF P2) := CPolynomial.C a
-- `z² − 2` splits over `ℚ(√2)`; `z² − 3` has no root there
#guard sameSet ((rootSystemNF P2).roots (ZN * ZN - CN 2)) [r2, -r2]
-- an asymmetric pair (a sign slip in `linRoots` would give `{−√2, −1}`, both rejected)
#guard sameSet ((rootSystemNF P2).roots ((ZN - CN r2) * (ZN - 1))) [r2, 1]
#guard (rootSystemNF P2).roots (ZN * ZN - CN 3) == []
#guard (rootSystemNF P2).roots 0 == []
-- a repeated root, once
#guard sameSet ((rootSystemNF P2).roots ((ZN - CN r2) * (ZN - CN r2) * ZN)) [r2, 0]

-- R-S17: two complete finders agree up to order (here the same finder, as a smoke test of the
-- statement's shape)
example (g : Poly ℚ) (hg : g ≠ 0) : (rootSystemQ.roots g).Perm (rootSystemQ.roots g) :=
  RootFinder.perm_of_complete _ _ rootSystemQ.complete rootSystemQ.complete g hg

end Risch.Roots.T59I
