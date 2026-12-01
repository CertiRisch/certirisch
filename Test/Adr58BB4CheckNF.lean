import Risch

/-!
# ADR 0058 part B, §11j: the direct check's degenerate-settings guards (signed off 2026-12-01)

§11j's degenerate-settings rows, machine-checked on `ℚ(i)` (service primes `p ≡ 1 mod 4`): the empty
support passes; a fibre `π = X − 1/5` and a place `μ = X − i/13` are read (refused at 5 and at 13, passed
at 13 and at 5); zero witnesses pass; the zero-multiplier row (`p = 0`, `fuel = 0`, `B = 0`). Mutants of
`polysNF` dropping the places or the fibres' `π` accept a support a guard here refuses (§11j).
-/

namespace Risch.AlgC.M2.TestJ

open CompPoly Risch.GC Risch.GC.K Risch.NumField Risch.AlgC.M2

def miT : PQ := Risch.GC.ofList [1, 0, 1]
theorem miT_d : 2 ≤ miT.natDegree := by native_decide
abbrev PiT : CompPoly.Extension.ExtensionParams ℚ := Risch.NumField.nfParams miT miT_d
instance : Fact (Irreducible PiT.poly) :=
  Risch.NumField.fact_irreducible_of_checkIrrZ miT miT_d (Risch.AlgC.zcertOf miT) (by native_decide)

abbrev KT := NF PiT
def cK (q : ℚ) : KT := (q : KT)
def iK : KT := NF.ofCoord fun j => if (j : ℕ) = 1 then 1 else 0
def fT : Poly KT := CPolynomial.X ^ 3 + CPolynomial.C 1
def place (μ : Poly KT) : PlaceWK KT Unit :=
  ⟨(), μ, (), CPolynomial.X, 1, 1, 1, [1], 0, 0, 1, [], []⟩
def fib (π : Poly KT) (pl : List (PlaceWK KT Unit)) : FibreWK KT Unit := ⟨π, pl, []⟩
def supp (fs : List (FibreWK KT Unit)) : WSuppK KT Unit := ⟨fs, fib 1 []⟩

-- service primes of ℚ(i) (p ≡ 1 mod 4); 0 and 1 are not (zero-multiplier row: `p = 0`)
#guard (List.range 30).filter (isDegOnePrime PiT 1) == [5, 13, 17, 29]

-- degenerate: the empty support passes at every service prime (its list is `[1, s, t]` of `(1, 0)`)
#guard [5, 13, 17, 29].all fun p => checkNF (nfAt PiT p) (supp []) fT
-- honest: `π = X − 1/5`'s denominators are read: refused at 5, passed at 13
def sπ := supp [fib (CPolynomial.X - CPolynomial.C (cK (1/5))) []]
#guard !checkNF (nfAt PiT 5) sπ fT
#guard checkNF (nfAt PiT 13) sπ fT
-- a place's `μ` with coordinate `i/13` (the second coordinate) is read: refused at 13, passed at 5
def sμ := supp [fib CPolynomial.X [place (CPolynomial.X - CPolynomial.C (iK * cK (1/13)))]]
#guard !checkNF (nfAt PiT 13) sμ fT
#guard checkNF (nfAt PiT 5) sμ fT
-- zero witnesses (`μ = 0`): integral, harmless (M2-S23 takes `SuppFacts`, which constrains them)
#guard checkNF (nfAt PiT 5) (supp [fib CPolynomial.X [place 0]]) fT
-- the list's shape on one fibre with no places: `Π π`, its Bézout pair, `π`, `π`'s Bézout pair with `f`
def sB := supp [fib (CPolynomial.X - CPolynomial.C (cK 2)) []]
#guard (polysNF sB fT).length == 6

-- zero-multiplier row: the search with `fuel = 0` answers nothing (S22e's hypothesis is then false)
#guard primeOfRB (fun _ => true) 0 0 == none
-- `B = 0` (the run's start): the least passing `p ≥ 1`; `1` is never a prime of the test
#guard primeOfRB (fun p => isDegOnePrime PiT 1 p && checkNF (nfAt PiT p) sπ fT) 0 40 == some 13

end Risch.AlgC.M2.TestJ
