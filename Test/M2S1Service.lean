import Risch

/-!
# ADR 0058 part A, S1: `NF P`'s service readings (ADR 0057 Appendix D.1's tests, verbatim)

ADR 0057 amendment D's `AppDTests.lean` (49 `#guard`s; its D.1 part): the service primes of `ℚ(i)`,
of a modulus with a denominator and of `x³ − 2`, and `nfAt`'s readings against an independent
`p`-adic reference (digit-by-digit lifting, exact evaluation in ℚ; review H-1, L-1′), with the
reference's own precision and a loud-failure control.
-/

namespace Risch.GC.K.TestS1

open CompPoly Risch.GC Risch.GC.K

-- `NF P`'s service over `ℚ(i)`: the service primes for `n = 1` are the `p ≡ 1 (mod 4)`; `2` is
-- refused (`x² + 1 ≡ (x + 1)²` mod 2: a double root only), `3, 7, 11` have no root
def miT : PQ := ofList [1, 0, 1]
theorem miT_d : 2 ≤ miT.natDegree := by native_decide
abbrev PiT : CompPoly.Extension.ExtensionParams ℚ := Risch.NumField.nfParams miT miT_d
instance : Fact (Irreducible PiT.poly) :=
  Risch.NumField.fact_irreducible_of_checkIrrZ miT miT_d (Risch.AlgC.zcertOf miT) (by native_decide)
#guard (List.range 40).filter (isDegOnePrime PiT 1) == [5, 13, 17, 29, 37]
#guard (List.range 60).filter (isDegOnePrime PiT 3) == [13, 37]
#guard simpleRootMod PiT 5 == some 2 && simpleRootMod PiT 2 == none && simpleRootMod PiT 3 == none

-- a modulus with a denominator: `x² + x/3 − 1` reduces mod 3 to `x² − 1` (simple roots ±1), so only
-- the denominator conjunct refuses `3`
def mdT : PQ := CPolynomial.C (-1) + CPolynomial.C (1/3) * CPolynomial.X + CPolynomial.X ^ 2
theorem mdT_d : 2 ≤ mdT.natDegree := by native_decide
#guard (List.range 40).filter (isDegOnePrime (Risch.NumField.nfParams mdT mdT_d) 1) == [7, 11]

-- review H-1 (v2): `NF P`'s readings against an independent `p`-adic reference. The reference lifts
-- the root digit by digit to precision 12 (a different algorithm from `henselRoot`'s Newton steps),
-- evaluates `Σ cᵢ ρⁱ` exactly in `ℚ`, and reads its valuation and its residue.
def vpRat (p : ℕ) (q : ℚ) : ℤ :=
  (vpNat p q.num.natAbs q.num.natAbs : ℤ) - (vpNat p q.den q.den : ℤ)
def pEvalQ (P : CompPoly.Extension.ExtensionParams ℚ) (x : ℚ) : ℚ :=
  ((List.finRange P.d).map fun i => P.lower.get i * x ^ (i : ℕ)).sum + x ^ P.d
/-- The reference root, digit by digit to precision `N`; `none` (failing every guard that uses it)
if some digit has no solution (review L-1′: no silent fallback). -/
def refRoot (P : CompPoly.Extension.ExtensionParams ℚ) (p N r : ℕ) : Option ℕ :=
  (List.range (N - 1)).foldl (fun (acc : Option ℕ) (j : ℕ) => acc.bind fun ρ =>
    ((List.range p).find? fun (d : ℕ) =>
      let x : ℚ := (ρ + d * p ^ (j + 1) : ℕ)
      pEvalQ P x == 0 || ((j : ℤ) + 2) ≤ vpRat p (pEvalQ P x)).map (fun d => ρ + d * p ^ (j + 1))) (some r)
def refRead (P : CompPoly.Extension.ExtensionParams ℚ) (p r : ℕ) (a : Risch.NumField.NF P) :
    Option (Bool × ZMod p) :=
  (refRoot P p 12 r).map fun ρn =>
    let ρ : ℚ := (ρn : ℕ)
    let s := ((List.finRange P.d).map fun i => a.coord i * ρ ^ (i : ℕ)).sum
    if s == 0 then (true, 0) else
    let v := vpRat p s
    (decide (0 ≤ v), if 0 < v then 0 else ratRes p s)
def elL (P : CompPoly.Extension.ExtensionParams ℚ) (l : List ℚ) : Risch.NumField.NF P :=
  Risch.NumField.NF.ofCoord fun i => l.getD i 0
def el (P : CompPoly.Extension.ExtensionParams ℚ) (c0 c1 : ℚ) : Risch.NumField.NF P := elL P [c0, c1]
def testEls (P : CompPoly.Extension.ExtensionParams ℚ) (p r : ℕ) : List (Risch.NumField.NF P) :=
  let ρ2 : ℚ := ((refRoot P p 2 r).getD 0 : ℕ)
  let ρ3 : ℚ := ((refRoot P p 3 r).getD 0 : ℕ)
  [el P 0 1, el P r 1, el P (-r / p) (1 / p), el P (r / p) (1 / p), el P (1 / p) 0,
   el P (-ρ2 / p ^ 2) (1 / p ^ 2), el P (-ρ3 / p ^ 3) (1 / p ^ 3), el P (-ρ2 / p ^ 3) (1 / p ^ 3),
   el P (3 / 2) (5 / 7), el P ((1 - r) / p) (1 / p),
   -- degree 3 (review L-1′: `ρⁱ` for `i ≥ 2`); for degree 2 the third coordinate is dropped
   elL P [0, 0, 1], elL P [-ρ2 ^ 2 / p ^ 2, 0, 1 / p ^ 2], elL P [-ρ3 ^ 2 / p ^ 3, 0, 1 / p ^ 3],
   elL P [1 / p, 1 / p, 1 / p ^ 2], elL P [2 / 3, -1 / 5, 7 / 11]]
def agrees (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (p : ℕ) : Bool :=
  let r := (simpleRootMod P p).getD 0
  (testEls P p r).all fun a =>
    let R := nfAt P p
    match refRead P p r a with
    | none => false
    | some (i, v) => R.isInt a == i && (!i || R.res a == v)
/-- The reference's own precision at `p` (review L-1′: at each prime). -/
def precOK (P : CompPoly.Extension.ExtensionParams ℚ) (p : ℕ) : Bool :=
  match refRoot P p 12 ((simpleRootMod P p).getD 0) with
  | none => false
  | some ρ => pEvalQ P (ρ : ℕ) == 0 || 12 ≤ vpRat p (pEvalQ P (ρ : ℕ))
def mixed (P : CompPoly.Extension.ExtensionParams ℚ) (p : ℕ) : Bool :=
  let r := (simpleRootMod P p).getD 0
  (testEls P p r).any (fun a => (refRead P p r a).map (·.1) == some true) &&
    (testEls P p r).any (fun a => (refRead P p r a).map (·.1) == some false)
-- H-1's element at the service's own prime 5: `(θ − 2)/5 = −(θ + 2)⁻¹` is a 5-adic unit
#guard (nfAt PiT 5).isInt (el PiT (-2/5) (1/5)) && (nfAt PiT 5).res (el PiT (-2/5) (1/5)) != 0
#guard (refRead PiT 5 2 (el PiT (-2/5) (1/5))).map (·.1) == some true && !(nfAt PiT 5).isInt (el PiT (2/5) (1/5))
-- every element above, at every service prime of `ℚ(i)` below 40 (n = 1)
#guard [5, 13, 17, 29, 37].all fun p => precOK PiT p && mixed PiT p && agrees PiT p
-- review L-1′: rational coefficients (`x² + x/3 − 1`) and a cubic (`x³ − 2`)
instance : Fact (Irreducible (Risch.NumField.nfParams mdT mdT_d).poly) :=
  Risch.NumField.fact_irreducible_of_checkIrrZ mdT mdT_d (Risch.AlgC.zcertOf mdT) (by native_decide)
def cubT : PQ := ofList [-2, 0, 0, 1]
theorem cubT_d : 2 ≤ cubT.natDegree := by native_decide
abbrev PcT : CompPoly.Extension.ExtensionParams ℚ := Risch.NumField.nfParams cubT cubT_d
instance : Fact (Irreducible PcT.poly) :=
  Risch.NumField.fact_irreducible_of_checkIrrZ cubT cubT_d (Risch.AlgC.zcertOf cubT) (by native_decide)
#guard [7, 11, 41].all fun p => isDegOnePrime (Risch.NumField.nfParams mdT mdT_d) 1 p
#guard [7, 11, 41].all fun p => precOK (Risch.NumField.nfParams mdT mdT_d) p &&
  mixed (Risch.NumField.nfParams mdT mdT_d) p && agrees (Risch.NumField.nfParams mdT mdT_d) p
#guard [5, 11, 31].all fun p => isDegOnePrime PcT 1 p
#guard [5, 11, 31].all fun p => precOK PcT p && mixed PcT p && agrees PcT p
-- the reference fails loudly: a "root" of `x³ − 2` mod 7 does not exist (no cube root of 2 mod 7)
#guard refRoot PcT 7 12 0 == none && !precOK PcT 7

end Risch.GC.K.TestS1
