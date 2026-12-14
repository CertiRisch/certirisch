import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factors
import Risch.Rational.Poly
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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

abbrev Mat (K : Type := ℚ) [Zero K] := List (List (Poly K))

section GenericK
-- ADR 0057 (K0-2a, signed off 2026-11-24): the executable layer generic in a computable field `K`
-- (Appendix A.2); at `K = ℚ` every definition is main's (`Test/K0Compat.lean`)
variable {K : Type} [Field K] [DecidableEq K]

def pXK : (Poly K) := CPolynomial.X
def pCK (a : K) : (Poly K) := CPolynomial.C a

/-- A polynomial from its coefficient list (ascending), over `K`. -/
def ofListK (cs : List K) : Poly K := ((List.range cs.length).map fun i => pCK (cs.getD i 0) * pXK ^ i).sum

/-- ADR 0057 review L-3: the ℚ names agree with the generic ones by `rfl`. -/
@[simp] theorem pXK_rat : (pXK : Poly ℚ) = pX := rfl
@[simp] theorem pCK_rat (a : ℚ) : pCK a = pC a := rfl
theorem ofListK_rat (cs : List ℚ) : ofListK cs = ofList cs := rfl

/-- Lists of polynomials as polynomials in a second variable (`y`, `Z` or `t`). -/
def lget (u : List (Poly K)) (i : ℕ) : (Poly K) := u.getD i 0
def ladd (u v : List (Poly K)) : List (Poly K) :=
  (List.range (max u.length v.length)).map fun i => lget u i + lget v i
def lneg (u : List (Poly K)) : List (Poly K) := u.map (- ·)
def lscale (a : (Poly K)) (u : List (Poly K)) : List (Poly K) := u.map (a * ·)
def lmul (u v : List (Poly K)) : List (Poly K) :=
  (List.range (u.length + v.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum
/-- Equality as polynomials (trailing zeros ignored), compared up to length `n`. -/
def leqN (n : ℕ) (u v : List (Poly K)) : Bool :=
  (List.range n).all (fun i => lget u i == lget v i) && u.length ≤ n && v.length ≤ n

/-- `u mod (yⁿ + Σ lowᵢ yⁱ)`, as a list of length `n`. -/
def yreduce (n : ℕ) (low : List (Poly K)) (u : List (Poly K)) : List (Poly K) :=
  let w := (List.range (u.length - n)).foldl (fun w _ =>
      let d := w.length - 1
      let c := lget w d
      ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) u
  (List.range n).map (lget w)

/-- Matrices as row lists. -/

def mget (A : (Mat K)) (i j : ℕ) : (Poly K) := (A.getD i []).getD j 0
def mmul (A B : (Mat K)) (r s c : ℕ) : (Mat K) :=
  (List.range r).map fun i => (List.range c).map fun j =>
    ((List.range s).map fun t => mget A i t * mget B t j).sum
def mid (n : ℕ) : (Mat K) := (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0
def meq (A B : (Mat K)) (r c : ℕ) : Bool :=
  (List.range r).all fun i => (List.range c).all fun j => mget A i j == mget B i j
/-- Laplace expansion along the first remaining row. -/
def detAux (a : ℕ → ℕ → (Poly K)) : List ℕ → List ℕ → (Poly K)
  | [], _ => 1
  | r :: rs, cols => ((List.range cols.length).map fun j =>
      (if j % 2 = 0 then (1 : (Poly K)) else -1) * a r (cols.getD j 0) * detAux a rs (cols.eraseIdx j)).sum
def mdet (A : (Mat K)) (n : ℕ) : (Poly K) := detAux (mget A) (List.range n) (List.range n)

end GenericK

/-! ## G1-E1: curves -/

/-- **G1-E1.** `f = yⁿ + Σ_{i<n} lowᵢ(x) yⁱ` over `ℚ[x]`. -/
structure Curve (K : Type := ℚ) [Zero K] where
  n : ℕ
  low : List (Poly K)
deriving Inhabited

/-- **G1-E1.** Validity: `n ≥ 2` and `n` lower coefficients. -/
def Curve.Valid {K : Type} [Field K] (C : Curve K) : Bool := 2 ≤ C.n && C.low.length == C.n

/-- **G1-E1.** `f` as a Mathlib polynomial over `ℚ[x]`. -/
noncomputable def Curve.toPoly {K : Type} [Field K] (C : Curve K) : Polynomial (Polynomial K) :=
  Polynomial.X ^ C.n + ∑ i ∈ Finset.range C.n,
    Polynomial.C (CPolynomial.toPoly (C.low.getD i 0)) * Polynomial.X ^ i

/-- **G1-E1.** `f` over `ℚ(x)`. -/
noncomputable def Curve.toPolyK {K : Type} [Field K] (C : Curve K) : Polynomial (RatFunc K) :=
  C.toPoly.map (algebraMap (Polynomial K) (RatFunc K))

/-- `F` is absolutely irreducible: irreducible in `K̄[x][y]` (ADR 0065 D-C1-2, signed off 2026-12-13; equivalent to
irreducibility over `K̄(x)` by Gauss's lemma, `F` being monic in `y`). -/
def AbsIrr {K : Type} [Field K] (C : Curve K) : Prop :=
  Irreducible (C.toPoly.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K))))

/-- **G1-E1.** The function field `ℚ(x)[y]/(f)` (a field under `Fact (Irreducible C.toPolyK)`). -/
abbrev FF {K : Type} [Field K] (C : Curve K) := AdjoinRoot C.toPolyK

/-- `x` and `y` in the function field. -/
noncomputable def xF {K : Type} [Field K] (C : Curve K) : FF C := algebraMap (RatFunc K) (FF C) RatFunc.X
noncomputable def yF {K : Type} [Field K] (C : Curve K) : FF C := AdjoinRoot.root C.toPolyK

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
structure OrderBasis (K : Type := ℚ) [Zero K] where
  num : List (List (Poly K))
  den : List (Poly K)
deriving Inhabited

/-- **G1-E3.** The basis element `b_j` in the function field. -/
noncomputable def OrderBasis.elem {K : Type} [Field K] [DecidableEq K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (B : OrderBasis K)
    (j : Fin C.n) : FF C :=
  (∑ i ∈ Finset.range C.n,
      algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K)
        (CPolynomial.toPoly (lget (B.num.getD j []) i))) * yF C ^ i) *
    (algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K)
      (CPolynomial.toPoly (lget B.den j))))⁻¹

/-! ## G1-E4: the maximality certificate -/

/-- **G1-E4.** Witnesses (`maxcert.py`'s (c0)–(c5)). Coordinates are with respect to `b`. -/
structure MaxCert (K : Type := ℚ) [Zero K] where
  /-- coordinates of `1` -/
  one : List (Poly K)
  /-- structure constants: `b_i b_j = Σ_k m[i][j][k] b_k` -/
  m : List (List (List (Poly K)))
  /-- the squarefree `p`; `disc = a·w` with `a·a₂ = p^e` (so `a ∣ p^e`) and `al'·w + be'·p = 1`
  (`w` coprime to `p`); `s·p + t·p′ = 1` -/
  p : (Poly K)
  e : ℕ
  a : (Poly K)
  a₂ : (Poly K)
  w : (Poly K)
  al' : (Poly K)
  be' : (Poly K)
  s : (Poly K)
  t : (Poly K)
  /-- Smith data: `U T V = diag d`, `Vi V = 1`; `p = gᵢ hᵢ`, `alᵢ p + beᵢ dᵢ = gᵢ` (so `gᵢ` is
  `gcd(p, dᵢ)`, and the trace radical is `V·diag(h)·Aⁿ`). `U` need not be invertible and `dᵢ`
  need not be divisible by `gᵢ` (v1 analysis of mutants M19, M22: redundant given (c4) and the
  radical lemma). -/
  U : (Mat K)
  V : (Mat K)
  Vi : (Mat K)
  d : List (Poly K)
  g : List (Poly K)
  h : List (Poly K)
  al : List (Poly K)
  be : List (Poly K)
  /-- `Iᵏ ⊆ pO` -/
  k : ℕ
  /-- (c4′) levels `I₂, …, I_k` of the chain, each a list of generators in coordinates (ADR 0065 D-C1-1) -/
  ch : List (List (List (Poly K))) := []
  /-- (c4′) `chW[j][a][b]`: coordinates, over the generators of level `j + 2`, of `G_a · (generator b of level j + 1)` -/
  chW : List (List (List (List (Poly K)))) := []
  /-- `G·Cw[j][m] = b_m·G_j` (coordinates); `Ψ Φ = 1 + p R` -/
  Cw : List (List (List (Poly K)))
  Psi : (Mat K)
  R : (Mat K)
deriving Inhabited

section GenericK2
variable {K : Type} [Field K] [DecidableEq K]

/-- `Π_{k ≠ j} den_k` (`j = n`: the full product). -/
def denExcept (B : OrderBasis K) (n j : ℕ) : (Poly K) :=
  ((List.range n).filter (· ≠ j)).foldl (fun a k => a * lget B.den k) 1

def m3 (c : MaxCert K) (i j k : ℕ) : (Poly K) := lget ((c.m.getD i []).getD j []) k

/-- The product of two elements given by coordinates. -/
def cmul (c : MaxCert K) (n : ℕ) (u v : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun s => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 c i j s).sum

/-- Level `j + 1` (`j = 0`: the trace-radical generators `G`). -/
def chLevel (ch : List (List (List (Poly K)))) (G : List (List (Poly K))) (j : ℕ) : List (List (Poly K)) :=
  if j = 0 then G else ch.getD (j - 1) []

/-- **(c4′)** `G_a · I_j ⊆ I_{j+1}` for `1 ≤ j < k` (coordinate witnesses), and `I_k ⊆ p·O`
(ADR 0065 D-C1-1, signed off 2026-12-13; replaces the enumeration of the `nᵏ` products). -/
def checkChain (c : MaxCert K) (k : ℕ) (ch : List (List (List (Poly K)))) (chW : List (List (List (List (Poly K)))))
    (n : ℕ) (G : List (List (Poly K))) : Bool :=
  1 ≤ k && ch.length + 1 == k && G.length == n &&
  (List.range (k - 1)).all (fun j =>
    let L := chLevel ch G j
    let L' := chLevel ch G (j + 1)
    (List.range n).all fun a => (List.range L.length).all fun b =>
      let wt := ((chW.getD j []).getD a []).getD b []
      wt.length == L'.length &&
      leqN n (cmul c n (G.getD a []) (L.getD b []))
        ((List.range L'.length).foldl (fun acc t => ladd acc (lscale (lget wt t) (L'.getD t []))) [])) &&
  (chLevel ch G (k - 1)).all (fun v => v.length ≤ n && v.all fun x => x % c.p == 0)

/-- **G1-E4.** The local maximality check at `c.p` (no gcd, no factoring: multiplications,
comparisons, and remainders by `p` in (c4′)). -/
def checkMaxAt (C : Curve K) (B : OrderBasis K) (c : MaxCert K) : Bool :=
  let n := C.n
  let num (j : ℕ) : List (Poly K) := B.num.getD j []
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
   let T : (Mat K) := (List.range n).map fun i => (List.range n).map fun j =>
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
  (let G (j : ℕ) : List (Poly K) := (List.range n).map fun r => mget c.V r j * lget c.h j
   -- (c4′) the chain: G_a · I_j ⊆ I_{j+1}, I_k ⊆ pO (ADR 0065 D-C1-1)
   checkChain c c.k c.ch c.chW n ((List.range n).map G) &&
   -- (c5) Φ via Cw, and Ψ Φ = 1 + p R
   (List.range n).all (fun j => (List.range n).all fun mm =>
     let unit_mm := (List.range n).map fun t => if t = mm then (1 : (Poly K)) else 0
     leqN n (cmul c n unit_mm (G j))
       ((List.range n).map fun r => ((List.range n).map fun l =>
          mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l).sum)) &&
   (let Phi : (Mat K) := (List.range (n * n)).map fun jl =>
      (List.range n).map fun mm => lget ((c.Cw.getD (jl / n) []).getD mm []) (jl % n)
    meq (mmul c.Psi Phi n (n * n) n)
      ((List.range n).map fun i => (List.range n).map fun j =>
        (if i = j then (1 : (Poly K)) else 0) + c.p * mget c.R i j) n n))

/-- **G1-E4.** Global maximality: the local check with a nonzero constant cofactor. -/
def checkMax (C : Curve K) (B : OrderBasis K) (c : MaxCert K) : Bool :=
  checkMaxAt C B c && c.w.natDegree == 0 && c.w != 0

/-! ## G1-E5: the curve at infinity -/

/-- `⌈deg aᵢ / (n − i)⌉` maximized: the scaling exponent of `y` at infinity. -/
def Curve.infExp (C : Curve K) : ℕ :=
  (List.range C.n).foldl (fun acc i =>
    let a := C.low.getD i 0
    if a == 0 then acc else max acc ((a.natDegree + (C.n - i) - 1) / (C.n - i))) 0

/-- `t^k · a(1/t)` for `deg a ≤ k` (coefficient reversal with padding). -/
def recip (a : (Poly K)) (k : ℕ) : (Poly K) :=
  ((List.range (k + 1)).map fun j => pCK (a.coeff (k - j)) * pXK ^ j).sum

/-- **G1-E5.** `f∞(t, w) = t^(n·E) f(1/t, w/t^E)`, `E = infExp`: the curve at infinity, computed
from `f` (rule 9c). Its places over `t = 0` are the places of `f` at `x = ∞`. -/
def Curve.atInf (C : Curve K) : Curve K :=
  ⟨C.n, (List.range C.n).map fun i => recip (C.low.getD i 0) ((C.n - i) * C.infExp)⟩


end GenericK2

section Span

variable {K : Type} [Field K] [DecidableEq K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- The `ℚ[x]`-span of the basis. -/
noncomputable def OrderBasis.span (B : OrderBasis K) : Submodule (Polynomial K) (FF C) :=
  Submodule.span (Polynomial K) (Set.range (B.elem C))

end Span

end Risch.GC
