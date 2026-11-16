import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factors
import Risch.Rational.Poly

/-!
# General curves: the G1 definitions (ADR 0025, stage G1a)

ADR 0025 (accepted 2026-11-13; `notes/decisions/0025-orders-places.md`), Appendix A, verbatim: the
definitions G1-E1 (curves, the function field), G1-E2 (the irreducibility certificate), G1-E3 (order
bases and their span), G1-E4 (the maximality certificate and its checks) and G1-E5 (the curve at
infinity), with the list and matrix helpers. The places (G2-E6 to G2-E8) are stage G2a's. The
statements S1 and S2 are proved in `Risch/GC/Irreducible.lean`; S3–S5 are stage G1b's.
-/

namespace Risch.GC

open CompPoly

/-- Polynomials over `ℚ` (in `x`, in `t`, or in the residue-field generator `z`). -/
abbrev PQ := Poly ℚ

/-! ## Helpers (part of the checker definitions) -/

def pX : PQ := CPolynomial.X
def pC (a : ℚ) : PQ := CPolynomial.C a

/-- A polynomial from its coefficient list (ascending). -/
def ofList (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

/-- Lists of polynomials as polynomials in a second variable (`y`, `Z` or `t`). -/
def lget (u : List PQ) (i : ℕ) : PQ := u.getD i 0
def ladd (u v : List PQ) : List PQ :=
  (List.range (max u.length v.length)).map fun i => lget u i + lget v i
def lneg (u : List PQ) : List PQ := u.map (- ·)
def lscale (a : PQ) (u : List PQ) : List PQ := u.map (a * ·)
def lmul (u v : List PQ) : List PQ :=
  (List.range (u.length + v.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum
/-- Equality as polynomials (trailing zeros ignored), compared up to length `n`. -/
def leqN (n : ℕ) (u v : List PQ) : Bool :=
  (List.range n).all (fun i => lget u i == lget v i) && u.length ≤ n && v.length ≤ n

/-- `u mod (yⁿ + Σ lowᵢ yⁱ)`, as a list of length `n`. -/
def yreduce (n : ℕ) (low : List PQ) (u : List PQ) : List PQ :=
  let w := (List.range (u.length - n)).foldl (fun w _ =>
      let d := w.length - 1
      let c := lget w d
      ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) u
  (List.range n).map (lget w)

/-- Matrices as row lists. -/
abbrev Mat := List (List PQ)
def mget (A : Mat) (i j : ℕ) : PQ := (A.getD i []).getD j 0
def mmul (A B : Mat) (r s c : ℕ) : Mat :=
  (List.range r).map fun i => (List.range c).map fun j =>
    ((List.range s).map fun t => mget A i t * mget B t j).sum
def mid (n : ℕ) : Mat := (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0
def meq (A B : Mat) (r c : ℕ) : Bool :=
  (List.range r).all fun i => (List.range c).all fun j => mget A i j == mget B i j
/-- Laplace expansion along the first remaining row. -/
def detAux (a : ℕ → ℕ → PQ) : List ℕ → List ℕ → PQ
  | [], _ => 1
  | r :: rs, cols => ((List.range cols.length).map fun j =>
      (if j % 2 = 0 then (1 : PQ) else -1) * a r (cols.getD j 0) * detAux a rs (cols.eraseIdx j)).sum
def mdet (A : Mat) (n : ℕ) : PQ := detAux (mget A) (List.range n) (List.range n)

/-! ## G1-E1: curves -/

/-- **G1-E1.** `f = yⁿ + Σ_{i<n} lowᵢ(x) yⁱ` over `ℚ[x]`. -/
structure Curve where
  n : ℕ
  low : List PQ
deriving Inhabited

/-- **G1-E1.** Validity: `n ≥ 2` and `n` lower coefficients. -/
def Curve.Valid (C : Curve) : Bool := 2 ≤ C.n && C.low.length == C.n

/-- **G1-E1.** `f` as a Mathlib polynomial over `ℚ[x]`. -/
noncomputable def Curve.toPoly (C : Curve) : Polynomial (Polynomial ℚ) :=
  Polynomial.X ^ C.n + ∑ i ∈ Finset.range C.n,
    Polynomial.C (CPolynomial.toPoly (C.low.getD i 0)) * Polynomial.X ^ i

/-- **G1-E1.** `f` over `ℚ(x)`. -/
noncomputable def Curve.toPolyK (C : Curve) : Polynomial (RatFunc ℚ) :=
  C.toPoly.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

/-- **G1-E1.** The function field `ℚ(x)[y]/(f)` (a field under `Fact (Irreducible C.toPolyK)`). -/
abbrev FF (C : Curve) := AdjoinRoot C.toPolyK

/-- `x` and `y` in the function field. -/
noncomputable def xF (C : Curve) : FF C := algebraMap (RatFunc ℚ) (FF C) RatFunc.X
noncomputable def yF (C : Curve) : FF C := AdjoinRoot.root C.toPolyK

/-! ## G1-E2: the irreducibility certificate -/

/-- **G1-E2.** Witnesses: a prime `q`, and for each prime `r ∣ deg g` (in `primeFactorsList`
order, deduplicated) a Bézout pair `(s_r, t_r)` with integer coefficients read mod `q`. -/
structure IrrCert where
  q : ℕ
  rabin : List (List ℤ × List ℤ)
deriving Inhabited

section ModQ
variable (q : ℕ) [Fact q.Prime]

/-- An integer list read as a polynomial over `𝔽_q`. -/
def ofIntList (cs : List ℤ) : Poly (ZMod q) :=
  ((List.range cs.length).map fun i =>
    CPolynomial.C ((cs.getD i 0 : ℤ) : ZMod q) * CPolynomial.X ^ i).sum

/-- `g mod q` (the coefficients must be `q`-integral: checked separately). -/
def redQ (g : PQ) : Poly (ZMod q) :=
  ((List.range (g.natDegree + 1)).map fun i =>
    CPolynomial.C (((g.coeff i).num : ZMod q) * ((g.coeff i).den : ZMod q)⁻¹) * CPolynomial.X ^ i).sum

/-- `bᵉ mod m` by binary powering. -/
def powMod (m b : Poly (ZMod q)) (e : ℕ) : Poly (ZMod q) :=
  Nat.binaryRec (1 % m) (fun bit _ acc => let a2 := (acc * acc) % m; if bit then (a2 * b) % m else a2) e

/-- `X^(q^k) mod m`. -/
def frob (m : Poly (ZMod q)) (k : ℕ) : Poly (ZMod q) :=
  (List.range k).foldl (fun w _ => powMod q m w q) (CPolynomial.X % m)

/-- Rabin's test with Bézout witnesses: `ḡ ∣ X^(q^n) − X`, and for each prime `r ∣ n`,
`s_r·(X^(q^(n/r)) − X mod ḡ) + t_r·ḡ = 1`. -/
def rabinCheck (g : Poly (ZMod q)) (n : ℕ) (w : List (List ℤ × List ℤ)) : Bool :=
  let rs := n.primeFactorsList.dedup
  frob q g n == CPolynomial.X % g &&
  rs.length == w.length &&
  (rs.zip w).all fun (r, st) =>
    ofIntList q st.1 * (frob q g (n / r) - CPolynomial.X % g) + ofIntList q st.2 * g == 1

end ModQ

/-- **G1-E2.** `g ∈ ℚ[y]` monic is certified irreducible: degree 1, or `q` prime, the coefficients
`q`-integral, and Rabin's test for `g mod q` (degree kept, as `g` is monic). -/
def checkIrrQ (g : PQ) (c : IrrCert) : Bool :=
  g.leadingCoeff == 1 && 1 ≤ g.natDegree &&
  (g.natDegree == 1 ||
    if h : Nat.Prime c.q then
      haveI : Fact c.q.Prime := ⟨h⟩
      (List.range (g.natDegree + 1)).all (fun i => (g.coeff i).den % c.q != 0) &&
      rabinCheck c.q (redQ c.q g) g.natDegree c.rabin
    else false)

/-- `f(a, y) ∈ ℚ[y]`. -/
def Curve.spec (C : Curve) (a : ℚ) : PQ :=
  pX ^ C.n + ((List.range C.n).map fun i => pC ((C.low.getD i 0).eval a) * pX ^ i).sum

/-- **G1-E2.** The curve's irreducibility certificate: a specialization point `a` and the
certificate for `f(a, y)`. -/
def checkIrr (C : Curve) (a : ℚ) (c : IrrCert) : Bool := C.Valid && checkIrrQ (C.spec a) c

/-! ## G1-E3: order bases -/

/-- **G1-E3.** `b_j = (Σᵢ num_{j,i} yⁱ) / den_j`, `j < n`. -/
structure OrderBasis where
  num : List (List PQ)
  den : List PQ
deriving Inhabited

/-- **G1-E3.** The basis element `b_j` in the function field. -/
noncomputable def OrderBasis.elem (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis)
    (j : Fin C.n) : FF C :=
  (∑ i ∈ Finset.range C.n,
      algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (CPolynomial.toPoly (lget (B.num.getD j []) i))) * yF C ^ i) *
    (algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (CPolynomial.toPoly (lget B.den j))))⁻¹

/-! ## G1-E4: the maximality certificate -/

/-- **G1-E4.** Witnesses (`maxcert.py`'s (c0)–(c5)). Coordinates are with respect to `b`. -/
structure MaxCert where
  /-- coordinates of `1` -/
  one : List PQ
  /-- structure constants: `b_i b_j = Σ_k m[i][j][k] b_k` -/
  m : List (List (List PQ))
  /-- the squarefree `p`; `disc = a·w` with `a·a₂ = p^e` (so `a ∣ p^e`) and `al'·w + be'·p = 1`
  (`w` coprime to `p`); `s·p + t·p′ = 1` -/
  p : PQ
  e : ℕ
  a : PQ
  a₂ : PQ
  w : PQ
  al' : PQ
  be' : PQ
  s : PQ
  t : PQ
  /-- Smith data: `U T V = diag d`, `Vi V = 1`; `p = gᵢ hᵢ`, `alᵢ p + beᵢ dᵢ = gᵢ` (so `gᵢ` is
  `gcd(p, dᵢ)`, and the trace radical is `V·diag(h)·Aⁿ`). `U` need not be invertible and `dᵢ`
  need not be divisible by `gᵢ` (v1 analysis of mutants M19, M22: redundant given (c4) and the
  radical lemma). -/
  U : Mat
  V : Mat
  Vi : Mat
  d : List PQ
  g : List PQ
  h : List PQ
  al : List PQ
  be : List PQ
  /-- `Iᵏ ⊆ pO` -/
  k : ℕ
  /-- `G·Cw[j][m] = b_m·G_j` (coordinates); `Ψ Φ = 1 + p R` -/
  Cw : List (List (List PQ))
  Psi : Mat
  R : Mat
deriving Inhabited

/-- `Π_{k ≠ j} den_k` (`j = n`: the full product). -/
def denExcept (B : OrderBasis) (n j : ℕ) : PQ :=
  ((List.range n).filter (· ≠ j)).foldl (fun a k => a * lget B.den k) 1

def m3 (c : MaxCert) (i j k : ℕ) : PQ := lget ((c.m.getD i []).getD j []) k

/-- The product of two elements given by coordinates. -/
def cmul (c : MaxCert) (n : ℕ) (u v : List PQ) : List PQ :=
  (List.range n).map fun s => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 c i j s).sum

/-- **G1-E4.** The local maximality check at `c.p` (no gcd, no factoring: multiplications,
comparisons, and remainders by `p` in (c4)). -/
def checkMaxAt (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  -- (c0) shape, nonzero denominators, det ≠ 0, 1 in the span
  C.Valid && B.num.length == n && B.den.length == n &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  mdet ((List.range n).map fun i => (List.range n).map fun j => lget (num j) i) n != 0 &&
  leqN n ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B n j) (num j))) []) [dall] &&
  -- (c1) closure under multiplication
  (List.range n).all (fun i => (List.range n).all fun j =>
    leqN n (lscale dall (yreduce n C.low (lmul (num i) (num j))))
      (lscale (lget B.den i * lget B.den j) ((List.range n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B n k) (num k))) []))) &&
  -- (c2) trace matrix, discriminant, p squarefree, cofactor coprime to p
  (let trb := (List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum
   let T : Mat := (List.range n).map fun i => (List.range n).map fun j =>
     ((List.range n).map fun k => m3 c i j k * lget trb k).sum
   mdet T n == c.a * c.w && c.a * c.a₂ == c.p ^ c.e && c.al' * c.w + c.be' * c.p == 1 &&
   c.s * c.p + c.t * CPolynomial.derivative c.p == 1 &&
   -- (c3) Smith witnesses
   meq (mmul (mmul c.U T n n n) c.V n n n)
     ((List.range n).map fun i => (List.range n).map fun j => if i = j then lget c.d i else 0) n n &&
   meq (mmul c.Vi c.V n n n) (mid n) n n &&
   (List.range n).all (fun i => c.p == lget c.g i * lget c.h i &&
     lget c.al i * c.p + lget c.be i * lget c.d i == lget c.g i)) &&
  -- generators G_j = (column j of V)·h_j
  (let G (j : ℕ) : List PQ := (List.range n).map fun r => mget c.V r j * lget c.h j
   -- (c4) every product of k generators lies in pO
   (List.range (n ^ c.k)).all (fun code =>
     let idx := (List.range c.k).map fun t => code / n ^ t % n
     let prod := idx.foldl (fun acc j => cmul c n acc (G j)) c.one
     prod.all fun x => x % c.p == 0) &&
   -- (c5) Φ via Cw, and Ψ Φ = 1 + p R
   (List.range n).all (fun j => (List.range n).all fun mm =>
     let unit_mm := (List.range n).map fun t => if t = mm then (1 : PQ) else 0
     leqN n (cmul c n unit_mm (G j))
       ((List.range n).map fun r => ((List.range n).map fun l =>
          mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l).sum)) &&
   (let Phi : Mat := (List.range (n * n)).map fun jl =>
      (List.range n).map fun mm => lget ((c.Cw.getD (jl / n) []).getD mm []) (jl % n)
    meq (mmul c.Psi Phi n (n * n) n)
      ((List.range n).map fun i => (List.range n).map fun j =>
        (if i = j then (1 : PQ) else 0) + c.p * mget c.R i j) n n))

/-- **G1-E4.** Global maximality: the local check with a nonzero constant cofactor. -/
def checkMax (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  checkMaxAt C B c && c.w.natDegree == 0 && c.w != 0

/-! ## G1-E5: the curve at infinity -/

/-- `⌈deg aᵢ / (n − i)⌉` maximized: the scaling exponent of `y` at infinity. -/
def Curve.infExp (C : Curve) : ℕ :=
  (List.range C.n).foldl (fun acc i =>
    let a := C.low.getD i 0
    if a == 0 then acc else max acc ((a.natDegree + (C.n - i) - 1) / (C.n - i))) 0

/-- `t^k · a(1/t)` for `deg a ≤ k` (coefficient reversal with padding). -/
def recip (a : PQ) (k : ℕ) : PQ :=
  ((List.range (k + 1)).map fun j => pC (a.coeff (k - j)) * pX ^ j).sum

/-- **G1-E5.** `f∞(t, w) = t^(n·E) f(1/t, w/t^E)`, `E = infExp`: the curve at infinity, computed
from `f` (rule 9c). Its places over `t = 0` are the places of `f` at `x = ∞`. -/
def Curve.atInf (C : Curve) : Curve :=
  ⟨C.n, (List.range C.n).map fun i => recip (C.low.getD i 0) ((C.n - i) * C.infExp)⟩


section Span

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The `ℚ[x]`-span of the basis. -/
noncomputable def OrderBasis.span (B : OrderBasis) : Submodule (Polynomial ℚ) (FF C) :=
  Submodule.span (Polynomial ℚ) (Set.range (B.elem C))

end Span

end Risch.GC
