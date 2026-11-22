import Risch.AlgC.F2.Deliver

/-!
# ADR 0056's tests (Appendix B of v2, against the built library)

GCL Example 8.21 verbatim, a case needing a shift, `ℚ(i)` and `ℚ(√2)`, honest irreducible controls,
degenerate and repeated-factor inputs, F2-S3's hypotheses shown needed, the bad shift `s = 0` of
review L-1, and the deliverable and its irreducibility half guarded through the interface (rule R2).
The first section's guards are the value-level ones that reach mutants M7 and M14 quickly.
-/

namespace Risch.AlgC.F2.T56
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

/-! ### GCL Example 8.21 (p. 383–384), verbatim: `f_α = (z² + (1 − α)z + (1 − α²))(z² + αz + (1 + α²))` -/
def fα : Poly (NF P4) := Z ^ 4 + Z ^ 3 + cz (2 + α4 - α4 ^ 2) * Z ^ 2 + cz (1 + α4 ^ 2 - 2 * α4 ^ 3) * Z - cz 2
def g1 : Poly (NF P4) := Z ^ 2 + cz (1 - α4) * Z + cz (1 - α4 ^ 2)
def h1 : Poly (NF P4) := Z ^ 2 + cz α4 * Z + cz (1 + α4 ^ 2)
#guard specOK fα && shape fα == [(2, 1), (2, 1)]
#guard (factorNF fα).any (·.1 == g1) && (factorNF fα).any (·.1 == h1)
-- its norm is squarefree at s = 0 (GCL p. 384), of degree 16, and factors in two octics over ℚ
#guard M1.sqfreeQ (normQ fα) && (normQ fα).natDegree == 16 && findShift fα (shiftBound fα) == 0
#guard (factorQ (normQ fα)).map (·.1.natDegree) == [8, 8]

/-! ### A shift is needed: `z² − 3 = (z − α²)(z + α²)` over `ℚ(3^{1/4})`; its norm `(z² − 3)⁴` is not
squarefree at `s = 0` -/
#guard !M1.sqfreeQ (normQ (Z ^ 2 - cz 3 : Poly (NF P4)))
#guard findShift (Z ^ 2 - cz 3 : Poly (NF P4)) (shiftBound (Z ^ 2 - cz 3 : Poly (NF P4))) == 1
#guard specOK (Z ^ 2 - cz 3 : Poly (NF P4)) && shape (Z ^ 2 - cz 3 : Poly (NF P4)) == [(1, 1), (1, 1)]
#guard (factorNF (Z ^ 2 - cz 3 : Poly (NF P4))).any (·.1 == Z - cz (α4 ^ 2))
-- the modulus over its own field: z⁴ − 3 = (z − α)(z + α)(z² + α²)
#guard specOK (Z ^ 4 - cz 3 : Poly (NF P4)) && shape (Z ^ 4 - cz 3 : Poly (NF P4)) == [(1, 1), (1, 1), (2, 1)]
-- ℚ(i): z² + 1 = (z − i)(z + i); z⁴ + 1 = (z² − i)(z² + i)
#guard specOK (Z ^ 2 + 1 : Poly (NF Pi)) && shape (Z ^ 2 + 1 : Poly (NF Pi)) == [(1, 1), (1, 1)]
#guard specOK (Z ^ 4 + 1 : Poly (NF Pi)) && shape (Z ^ 4 + 1 : Poly (NF Pi)) == [(2, 1), (2, 1)]
-- ℚ(√2): z⁴ + 1 = (z² − √2 z + 1)(z² + √2 z + 1)
#guard specOK (Z ^ 4 + 1 : Poly (NF P2)) && shape (Z ^ 4 + 1 : Poly (NF P2)) == [(2, 1), (2, 1)]

/-! ### Through the interface (rule R2; review L-2): `#guard` evaluates through the deliverable even
while its proof field is a `sorry` (only `#eval` refuses it) -/
#guard ((factorSystemNF P4).factor fα).length == 2 && ((factorSystemNF P4).factor fα).any (·.1 == g1)
#guard ((factorSystemNF Pi).factor (Z ^ 2 + 1)).length == 2 && ((factorSystemNF Pi).factor (Z ^ 2 - cz 2)).length == 1
#guard ((factorSystemNF P2).factor (Z ^ 4 + 1)).length == 2 && ((factorSystemNF P2).factor (Z ^ 2 - cz 3)).length == 1
#guard (irrCertNF P4).check h1 () && !(irrCertNF P4).check fα ()
#guard (irrCertNF Pi).check (Z ^ 2 - cz 2) () && !(irrCertNF Pi).check (Z ^ 2 + 1) ()
#guard (irrCertNF P2).check (Z ^ 2 - cz 3) () && !(irrCertNF P2).check (Z ^ 4 + 1) ()

/-! ### Honest controls: irreducible inputs stay whole -/
#guard shape (Z ^ 2 + cz 3 : Poly (NF P4)) == [(2, 1)]        -- ℚ(3^{1/4}) is real
#guard shape (Z ^ 2 - cz 2 : Poly (NF Pi)) == [(2, 1)]        -- √2 ∉ ℚ(i)
#guard shape (Z ^ 2 - cz 3 : Poly (NF P2)) == [(2, 1)]        -- √3 ∉ ℚ(√2)
#guard shape (Z ^ 3 - cz 2 : Poly (NF P2)) == [(3, 1)]        -- 2^{1/3} has degree 3

/-! ### Degenerate inputs (checklist item 2) -/
#guard factorNF (0 : Poly (NF P4)) == []                      -- g = 0
#guard factorNF (cz 5 : Poly (NF P4)) == [] && specOK (cz 5 : Poly (NF P4))   -- a nonzero constant
#guard factorNF (Z + cz α4) == [(Z + cz α4, 1)]               -- linear
#guard specOK (cz 2 * Z ^ 2 - cz 6 : Poly (NF P4)) && shape (cz 2 * Z ^ 2 - cz 6 : Poly (NF P4)) == [(1, 1), (1, 1)]
                                                             -- not monic
#guard specOK ((Z - cz α4) ^ 2 * (Z + 1)) && shape ((Z - cz α4) ^ 2 * (Z + 1)) == [(1, 1), (1, 2)]
                                                             -- a repeated factor
#guard specOK ((Z ^ 2 - cz 3) ^ 3 : Poly (NF P4)) && shape ((Z ^ 2 - cz 3) ^ 3 : Poly (NF P4)) == [(1, 3), (1, 3)]
                                                             -- a repeated factor that splits
#guard specOK (Z ^ 2 : Poly (NF P4)) && shape (Z ^ 2 : Poly (NF P4)) == [(1, 2)]   -- z² (0 a root)
-- the pieces on degenerate data: the norm of 1 is 1, of z − c (c ∈ ℚ) is (z − c)^d; the shift by 0
#guard normQ (1 : Poly (NF P4)) == 1
#guard normQ (0 : Poly (NF P4)) == 0                          -- F2-S1 at b = 0 (review L-2)
#guard normQ (cz α4) == pC (-3) && normQ (cz 2 : Poly (NF Pi)) == pC 4   -- constants: N(3^{1/4}), N(2)
-- review L-1: `s = 0` is a bad shift (`Norm(z − 1) = (z − 1)⁴`), counted in `shiftBound`'s docstring
#guard !goodShift (Z - 1 : Poly (NF P4)) 0 && goodShift (Z - 1 : Poly (NF P4)) 1
#guard normQ (Z - 1 : Poly (NF P4)) == q [-1, 1] ^ 4
#guard shiftNF 0 fα == fα && shiftNF (-1) (shiftNF 1 fα) == fα
#guard liftQ (q [-3, 0, 1]) == (Z ^ 2 - cz 3 : Poly (NF P4))
#guard shiftBound (Z + 1 : Poly (NF P4)) == 256

end Risch.AlgC.F2.T56
