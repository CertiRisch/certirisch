import Risch.Fac.Instances
import Risch.NumField.Field
import Risch.AlgC.M1.Scope

/-!
# ADR 0056 (signed off 2026-11-22, v2): F2's definitions

F2-D1–D6 verbatim from ADR 0056 Appendix A: the norm `normQ` (with its meaning `bivar`), the shift,
the bounded shift search, the lift, Trager's step `factorSqfNF` and `factorNF`. Source:
Geddes–Czapor–Labahn, *Algorithms for Computer Algebra*, §8.8, pp. 378–384 (Theorems 8.15–8.18,
Algorithm 8.10), presenting Trager (SYMSAC 1976). F2-D7, D8 (the deliverable) are in
`Risch.AlgC.F2.Deliver`, after F2-S4.
-/

namespace Risch.AlgC.F2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]

/-! ## The norm (GCL p. 379: `Norm(b) = res_x(b(x, z), m(x))`) -/

/-- `B(x, c) = Σₖ cᵏ·bₖ(x)`: the coefficients' representatives of degree `< d` in `x`, at `z = c`. -/
def atZ (b : Poly (NF P)) (c : ℚ) : PQ :=
  ((List.range (b.natDegree + 1)).map fun k => pC (c ^ k) * (b.coeff k).toCPoly).sum

/-- `Norm(b)(c) = res_x(m(x), B(x, c))` (`Risch.Poly.resultant`, over `ℚ`). -/
def normAt (b : Poly (NF P)) (c : ℚ) : ℚ := Risch.Poly.resultant (modulusC P) (atZ b c)

/-- **F2-D1. The norm** `Norm(b) ∈ ℚ[z]`, interpolated at the `d·deg b + 1` points `0, 1, …`. -/
def normQ (b : Poly (NF P)) : PQ :=
  CPolynomial.CLagrange.interpolate (Finset.range (P.d * b.natDegree + 1)) (fun j : ℕ => (j : ℚ))
    fun j => normAt b j

/-- The norm's meaning: `b` as a polynomial in `x` (outer) over `ℚ[z]` (inner), through the power
basis of `NF P`. -/
noncomputable def bivar (b : Poly (NF P)) : ℚ[X][X] :=
  ∑ k ∈ Finset.range (b.natDegree + 1), ∑ i : Fin P.d,
    Polynomial.C (Polynomial.C ((b.coeff k).coord i) * Polynomial.X ^ k) * Polynomial.X ^ (i : ℕ)

/-! ## The shift (GCL pp. 382–383) -/

/-- **F2-D2. The shift** `b(z − s·α)`. -/
def shiftNF (s : ℚ) (b : Poly (NF P)) : Poly (NF P) :=
  ((List.range (b.natDegree + 1)).map fun k =>
    CPolynomial.C (b.coeff k) * (CPolynomial.X - CPolynomial.C (NF.ofRat s * NF.gen)) ^ k).sum

/-- **F2-D3. The search bound** (Theorem 8.18's finite exceptional set, counted): at most
`d(d − 1)·N(N − 1) + 1` values `s` are bad (the `+ 1` is `s = 0`, always bad on the proof's route
when `d ≥ 2`, since `Norm(p(z)) = p(z)^d`), `N = d·deg a`, so `0, …, d²·N²` contains a good one. -/
def shiftBound (a : Poly (NF P)) : ℕ := P.d ^ 2 * (P.d * a.natDegree) ^ 2

/-- Is the shift `s` good: `Norm(a(z − sα))` squarefree (`sqfreeQ`, M1-D1)? -/
def goodShift (a : Poly (NF P)) (s : ℕ) : Bool := M1.sqfreeQ (normQ (shiftNF (s : ℚ) a))

/-- The search from `s` on, `fuel` more steps (structural recursion on `fuel`; review L-5: no list
of all candidates is built). -/
def findShiftFrom (a : Poly (NF P)) : ℕ → ℕ → Option ℕ
  | 0, s => if goodShift a s then some s else none
  | fuel + 1, s => if goodShift a s then some s else findShiftFrom a fuel (s + 1)

/-- **F2-D3. The shift search** (Algorithm 8.10's `while` loop, bounded): the least `s ≤ fuel` with
`Norm(a(z − sα))` squarefree, else `0`. -/
def findShift (a : Poly (NF P)) (fuel : ℕ) : ℕ := (findShiftFrom a fuel 0).getD 0

/-! ## Lifting the factors of the norm (GCL Theorem 8.17, p. 381) -/

/-- **F2-D4.** A polynomial over `ℚ` as one over `NF P`. -/
def liftQ (p : PQ) : Poly (NF P) :=
  ((List.range (p.natDegree + 1)).map fun i => CPolynomial.C (NF.ofRat (p.coeff i)) * CPolynomial.X ^ i).sum

/-- **F2-D4.** `g / lc(g)`. -/
def monicNF (g : Poly (NF P)) : Poly (NF P) := CPolynomial.C g.leadingCoeff⁻¹ * g

/-- **F2-D5. Trager's factorization of a monic squarefree `a`** (Algorithm 8.10): shift until the
norm is squarefree, factor the norm over `ℚ` (F1's `factorQ`), take each factor's gcd with the
shifted `a` over `NF P`, shift back. -/
def factorSqfNF (a : Poly (NF P)) : List (Poly (NF P)) :=
  if a.natDegree ≤ 1 then [a] else
  let s := findShift a (shiftBound a)
  let b := shiftNF (s : ℚ) a
  let ps := factorQ (normQ b)
  if ps.length ≤ 1 then [a] else
  ps.map fun pe => shiftNF (-(s : ℚ)) (monicNF (CPolynomial.normXgcd b (liftQ pe.1)).1)

/-- **F2-D6. Factorization over `NF P`:** `g ≠ 0` ↦ the monic irreducible factors with their
multiplicities (Yun over `NF P`, then `factorSqfNF` on each squarefree part, as F1's `factorQ`);
`[]` for `g = 0`. -/
def factorNF (g : Poly (NF P)) : List (Poly (NF P) × ℕ) :=
  if g = 0 then [] else
  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>
    if ae.1.natDegree = 0 then [] else (factorSqfNF ae.1).map fun q => (q, ae.2)

end Risch.AlgC.F2
