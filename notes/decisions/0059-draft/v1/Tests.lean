import Risch.AlgC.F2.Deliver

/-!
# ADR 0059 draft v1: tests (appended to `Draft.lean` by `assemble.sh`)

The `FQ k` finder runs `Nat.find` over the existence lemma R-S5 (a `sorry` in the draft; the proof
is erased, so `#guard` evaluates it). The representative is the compiled `Quot.unquot` (ADR 0055's
`repT`, outside `Risch/`).
-/

namespace Risch.Roots.T59
open CompPoly Risch Risch.GC Risch.FF Risch.Roots Risch.NumField Risch.AlgC Risch.AlgC.F2

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => repTO x

/-- The same elements, as sets (both lists duplicate-free). -/
def sameSet {K : Type} [DecidableEq K] (l m : List K) : Bool :=
  l.length == m.length && l.all (· ∈ m) && m.all (· ∈ l)

/-! ## `FQ 0 = ℚ(c₀)` -/

abbrev F0 := FQ 0
def c0 : F0 := FQ.fvar 0 0
def Z0 : Poly F0 := CPolynomial.X
def C0 (a : F0) : Poly F0 := CPolynomial.C a
def R0 (g : Poly F0) : List F0 := (rootFinderFQ repT).roots g

-- honest inputs: two roots, one with a denominator
-- two roots
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1))))) [c0, 1 / (c0 + 1)]
-- the spike's distractor: `z² − c₀ − 2` has no root in `ℚ(c₀)`
-- distractor
#guard sameSet (R0 ((Z0 * Z0 - C0 (c0 + 2)) * (Z0 - C0 (c0 * c0)))) [c0 * c0]
-- a distractor whose lift passes the integer check: `√(1 + 4c₀) = 1 + 2c₀ − 2c₀² + …`, truncated at
-- `N = 2`, gives the candidate `±(1 + 2c₀)`, which only verification rejects (spike finding, §5.4)
#guard ((repsOf repT ((Z0 * Z0 - C0 (1 + 4 * c0)) * (Z0 - 7))).bind fun ps =>
  (fastPoint (clearQ ps)).map fun a => (liftAt (clearQ ps) a).length) == some 3
#guard sameSet (R0 ((Z0 * Z0 - C0 (1 + 4 * c0)) * (Z0 - 7))) [7]
-- degree-2 numerator over a linear denominator
-- rational function root
#guard sameSet (R0 (Z0 - C0 ((c0 * c0 + 3 * c0 - 1) / (c0 - 5)))) [(c0 * c0 + 3 * c0 - 1) / (c0 - 5)]
-- no root in `ℚ(c₀)`; and its honest twin `z² − c₀²`
-- no roots
#guard R0 (Z0 * Z0 - C0 c0) == []
-- ±c₀
#guard sameSet (R0 (Z0 * Z0 - C0 (c0 * c0))) [c0, -c0]

/-! ## Degenerate settings (checklist item 2) -/

-- the zero polynomial and a nonzero constant: no roots
-- g = 0
#guard R0 0 == []
-- constant
#guard R0 (C0 5) == []
-- the root `0` (a factor `z`): found, once
-- root 0
#guard sameSet (R0 (Z0 * (Z0 - C0 c0))) [0, c0]
-- z³
#guard sameSet (R0 (Z0 * Z0 * Z0)) [0]
-- repeated factors: each root once (Yun first)
-- repeated root
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 c0) * (Z0 + 1))) [c0, -1]
-- a square factor has no lucky point (the fast path declines, so Yun's slow path ran above)
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 - C0 c0) * (Z0 + 1))).bind fun ps => fastPoint (clearQ ps)).isNone
#guard ((repsOf repT ((Z0 - C0 c0) * (Z0 + 1))).bind fun ps => fastPoint (clearQ ps)).isSome
-- the leading coefficient vanishes at the first enumerated point (`c₀ = 0`)
-- lc(0) = 0
#guard sameSet (R0 ((C0 c0 * Z0 - 1) * (Z0 - 2))) [1 / c0, 2]
-- the discriminant vanishes at small points: roots `c₀` and `c₀²` collide at `c₀ ∈ {0, 1}`
-- collisions at 0, 1
#guard sameSet (R0 ((Z0 - C0 c0) * (Z0 - C0 (c0 * c0)))) [c0, c0 * c0]
-- constants only from `ℚ`
-- rational roots
#guard sameSet (R0 ((Z0 - C0 (1 / 2)) * (Z0 + 3))) [1 / 2, -3]
-- a non-monic input with a scaled leading coefficient
-- non-monic
#guard sameSet (R0 (C0 (c0 + 7) * (Z0 - C0 c0))) [c0]
-- a high-degree root (the bound `D` near its worst case: `lc` and the constant term both of degree 4)
-- degree bound
#guard sameSet (R0 (C0 (c0 ^ 4 + 1) * Z0 - C0 (c0 ^ 4 - c0))) [(c0 ^ 4 - c0) / (c0 ^ 4 + 1)]

/-! ### Degenerate witnesses: the representative -/

/-- An unlawful representative (every element read as `0`): every `rep?` check fails. -/
def repBad : Risch.TB.FQRep := fun _ => FQpair.zero
-- sound (nothing listed), and incomplete: `RepLawful` is needed for completeness (R-S14)
-- unlawful rep: nothing
#guard (rootFinderFQ repBad).roots (Z0 - C0 c0) == []
/-- A lawful representative with unreduced pairs (`2n / 2d`). -/
def rep2 : Risch.TB.FQRep := fun x =>
  let r := repTO x
  let n := FQpair.pmul (pconst 2) r.n
  let d := FQpair.pmul (pconst 2) r.d
  if h : d.val.isZero = false then ⟨n, d, h⟩ else r
-- unreduced pairs: same roots
#guard sameSet ((rootFinderFQ rep2).roots ((Z0 - C0 c0) * (Z0 - C0 (1 / (c0 + 1)))))
  [c0, 1 / (c0 + 1)]

/-! ## `FQ 1 = ℚ(c₀, c₁)` (the spike's `k = 2`) -/

abbrev F1 := FQ 1
def d0 : F1 := FQ.fvar 1 0
def d1 : F1 := FQ.fvar 1 1
def Z1 : Poly F1 := CPolynomial.X
def C1 (a : F1) : Poly F1 := CPolynomial.C a
def R1 (g : Poly F1) : List F1 := (rootFinderFQ repT).roots g

-- two variables
#guard sameSet (R1 ((Z1 - C1 (d0 * d1)) * (C1 d1 * Z1 - C1 (d0 + 1)))) [d0 * d1, (d0 + 1) / d1]
-- two variables, distractor
#guard sameSet (R1 ((Z1 * Z1 - C1 (d0 + 2)) * (Z1 - C1 (d0 - d1)) * (Z1 - C1 (1 / (d0 + d1)))))
  [d0 - d1, 1 / (d0 + d1)]
-- two variables, degree-2 roots
#guard sameSet (R1 ((Z1 - C1 (d0 * d0 - d1)) * (Z1 - C1 (d1 * d1 + d0)))) [d0 * d0 - d1, d1 * d1 + d0]

/-! ## `ℚ` and a number field (through the interface) -/

#guard sameSet (rootSystemQ.roots (CPolynomial.X * (CPolynomial.X - CPolynomial.C (1 / 3)) *
  (CPolynomial.X * CPolynomial.X + 1))) [0, 1 / 3]

def q (cs : List ℚ) : PQ := ofList cs
def m2 : PQ := q [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)
def r2 : NF P2 := NF.gen
def ZN : Poly (NF P2) := CPolynomial.X
def CN (a : NF P2) : Poly (NF P2) := CPolynomial.C a
-- `z² − 2` splits over `ℚ(√2)`; `z² − 3` has no root there
-- √2
#guard sameSet ((rootSystemNF P2).roots (ZN * ZN - CN 2)) [r2, -r2]
-- an asymmetric pair (a sign slip in `linRoots` would give `{−√2, −1}`, both rejected)
#guard sameSet ((rootSystemNF P2).roots ((ZN - CN r2) * (ZN - 1))) [r2, 1]
-- √3 ∉ ℚ(√2)
#guard (rootSystemNF P2).roots (ZN * ZN - CN 3) == []
-- NF: g = 0
#guard (rootSystemNF P2).roots 0 == []

/-! ## The producer (Part P) -/

-- `dynR`'s roots: the finder's, without `0`
-- dynR drops 0
#guard sameSet ((@FactorProducer.dynR F0 _ _ F0 _ _ (Risch.S2.selfConst F0) (rootFinderFQ repT)).roots
  (Z0 * (Z0 - C0 c0))) [c0]

end Risch.Roots.T59
