import Risch.AlgC.F2.Deliver

/-!
# ADR 0056's quick tests (the first section of `Test/Adr56.lean`)

The value-level guards that reach mutants M7 and M14 quickly (ADR 0056 §8; review: split into their
own file at the build). Under those mutants the bounded search runs to its bound on the larger
inputs of `Test/Adr56.lean`, so the full file times out and the harness ignores its partial output.
-/

namespace Risch.AlgC.F2.T56Q
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2

def q (cs : List ℚ) : PQ := ofList cs

/-! ### The fields: `ℚ(3^{1/4})` (GCL Example 8.21), `ℚ(i)`, `ℚ(√2)`. `Fact` from F1's `ZCert`
producer, checked by `native_decide` (tests only; CompPoly's arithmetic is well-founded recursion). -/
def m4 : PQ := q [-3, 0, 0, 0, 1]
theorem m4d : 2 ≤ m4.natDegree := by native_decide
abbrev P4 : CompPoly.Extension.ExtensionParams ℚ := nfParams m4 m4d
instance : Fact (Irreducible P4.poly) := fact_irreducible_of_checkIrrZ m4 m4d (zcertOf m4) (by native_decide)
def mi : PQ := q [1, 0, 1]
theorem mid : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid (zcertOf mi) (by native_decide)
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)

section
variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
def Z : Poly (NF P) := CPolynomial.X
def cz (c : NF P) : Poly (NF P) := CPolynomial.C c
/-- The parts of B-D2's `spec` that are executable: `lc · Π qᵉ = g`, the factors distinct and
monic, every `e ≥ 1`. (Irreducibility is not executable; the counts and shapes below pin it.) -/
def specOK (g : Poly (NF P)) : Bool :=
  CPolynomial.C g.leadingCoeff * ((factorNF g).map fun qe => qe.1 ^ qe.2).prod == g &&
  ((factorNF g).map (·.1)).Nodup && (factorNF g).all fun qe => qe.1.leadingCoeff == 1 && 1 ≤ qe.2
/-- The sorted `(degree, multiplicity)` profile. -/
def shape (g : Poly (NF P)) : List (ℕ × ℕ) :=
  ((factorNF g).map fun qe => (qe.1.natDegree, qe.2)).mergeSort fun a b => a ≤ b
end

def α4 : NF P4 := NF.gen
def i : NF Pi := NF.gen
def r2 : NF P2 := NF.gen

/-! ### Quick value-level guards (first, so that they are reached even where a mutant makes the
bounded search run to its bound) -/
-- the search with a small explicit fuel: `s = 0` is bad for `z² − 3` over `ℚ(3^{1/4})`, `s = 1` good
#guard findShift (Z ^ 2 - cz 3 : Poly (NF P4)) 3 == 1
-- a repeated factor over `ℚ(i)` (bound 64): Yun's multiplicity
#guard shape ((Z + 1) ^ 2 : Poly (NF Pi)) == [(1, 2)]
-- `normXgcd`'s gcd is already monic on these inputs (so `monicNF` is a no-op there; M11)
#guard (CPolynomial.normXgcd (Z ^ 2 + 1 : Poly (NF Pi)) (CPolynomial.C (2 : NF Pi) * (Z - cz i))).1.leadingCoeff == 1
-- F2-S3's hypotheses are needed (item 2, outside the call-site shape): a non-squarefree input comes
-- back whole (no shift makes its norm squarefree), and is not irreducible; a non-monic input's monic
-- factors do not multiply to it
#guard factorSqfNF ((Z - cz i) ^ 2 : Poly (NF Pi)) == [((Z - cz i) ^ 2 : Poly (NF Pi))]
#guard (factorSqfNF (cz 2 * Z ^ 2 + cz 2 : Poly (NF Pi))).prod != (cz 2 * Z ^ 2 + cz 2 : Poly (NF Pi))

end Risch.AlgC.F2.T56Q
