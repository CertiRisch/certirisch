import Risch.K0.Compat

/-!
# ADR 0057 K0-2a: main's definitions against the generic ones at `K = ℚ` (review M-5)

`main`'s definitions (at `148c9977`, before K0) of every helper, structure and checker that K0-2a
made generic, frozen **verbatim** in `Risch.GC.Old` (`MaxCert` and `checkMaxAt` re-frozen 2026-12-13 to the
signed-off ADR 0065 D-C1-1 text, §11.6a: the fields `ch`, `chW`, `chLevel`, `checkChain`; the lead's option (a)), and an equation with the generic definition at
`K = ℚ` for each: `rfl` for the list, matrix and series helpers, `detAux_eq` by induction (the
structurally recursive `detAux`), and the checkers through `mdet_eq`. Structures are compared through
field-by-field conversions. The statement checks (`Test/*Statements.lean`) re-elaborate the
signed-off texts and so cannot see a change of meaning; this file can. Its negative controls are
`scripts/test_k0_compat.py` (a deliberately different `Old` copy must fail its own equation).
-/

namespace Risch.GC
open CompPoly
namespace Old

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

/-- **G1-E1.** `f = yⁿ + Σ_{i<n} lowᵢ(x) yⁱ` over `ℚ[x]`. -/
structure Curve where
  n : ℕ
  low : List PQ
deriving Inhabited

/-- **G1-E1.** Validity: `n ≥ 2` and `n` lower coefficients. -/
def Curve.Valid (C : Curve) : Bool := 2 ≤ C.n && C.low.length == C.n

/-- **G1-E3.** `b_j = (Σᵢ num_{j,i} yⁱ) / den_j`, `j < n`. -/
structure OrderBasis where
  num : List (List PQ)
  den : List PQ
deriving Inhabited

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
  /-- (c4′) levels `I₂, …, I_k` of the chain, each a list of generators in coordinates (ADR 0065 D-C1-1) -/
  ch : List (List (List PQ)) := []
  /-- (c4′) `chW[j][a][b]`: coordinates, over the generators of level `j + 2`, of `G_a · (generator b of level j + 1)` -/
  chW : List (List (List (List PQ))) := []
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

/-- Level `j + 1` (`j = 0`: the trace-radical generators `G`). -/
def chLevel (ch : List (List (List PQ))) (G : List (List PQ)) (j : ℕ) : List (List PQ) :=
  if j = 0 then G else ch.getD (j - 1) []

/-- **(c4′)** `G_a · I_j ⊆ I_{j+1}` for `1 ≤ j < k` (coordinate witnesses), and `I_k ⊆ p·O`
(ADR 0065 D-C1-1, signed off 2026-12-13; replaces the enumeration of the `nᵏ` products). -/
def checkChain (c : MaxCert) (k : ℕ) (ch : List (List (List PQ))) (chW : List (List (List (List PQ))))
    (n : ℕ) (G : List (List PQ)) : Bool :=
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
   -- (c4′) the chain: G_a · I_j ⊆ I_{j+1}, I_k ⊆ pO (ADR 0065 D-C1-1)
   checkChain c c.k c.ch c.chW n ((List.range n).map G) &&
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

/-- Elements of `ℚ(θ) = ℚ[z]/(μ)` as polynomials in `z`, reduced mod `μ`. Truncated series in
`t` are lists of such elements; polynomials in `Z` over series are lists of series. -/
def nred (μ a : PQ) : PQ := a % μ

def smul' (μ : PQ) (T : ℕ) (u v : List PQ) : List PQ :=
  (List.range T).map fun k => nred μ (((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum)

def sadd (T : ℕ) (u v : List PQ) : List PQ := (List.range T).map fun k => lget u k + lget v k

/-- `a(x(t))` for `a ∈ ℚ[x]` (Horner), `x(t)` a truncated series. -/
def sevalQ (μ : PQ) (T : ℕ) (a : PQ) (xs : List PQ) : List PQ :=
  (List.range (a.natDegree + 1)).reverse.foldl (fun acc i =>
    sadd T (smul' μ T acc xs) [pC (a.coeff i)]) []

/-- Polynomials in `Z` with truncated-series coefficients. -/
abbrev SZ := List (List PQ)

def zget (u : SZ) (i : ℕ) : List PQ := u.getD i []

def zadd (T : ℕ) (u v : SZ) : SZ := (List.range (max u.length v.length)).map fun i => sadd T (zget u i) (zget v i)

def zmul (μ : PQ) (T : ℕ) (u v : SZ) : SZ :=
  (List.range (u.length + v.length - 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => sadd T acc (smul' μ T (zget u i) (zget v (k - i)))) []

/-- The `t`-order of a truncated series (`T` if all coefficients vanish mod `μ`). -/
def sord (μ : PQ) (T : ℕ) (s : List PQ) : ℕ :=
  ((List.range T).find? fun k => nred μ (lget s k) != 0).getD T

/-- The numerator polynomial (in `y`, coefficients in `ℚ[x]`) of the element with coordinates `u`. -/
def numPolyL (B : OrderBasis) (n : ℕ) (u : List PQ) : List PQ :=
  (List.range n).foldl (fun acc j => ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []

/-- `π^k` products over the listed fibres. -/
def piPow (ps : List PQ) (ex : List ℕ) : PQ := ((ps.zip ex).map fun pk => pk.1 ^ pk.2).prod

/-- Column `j` of a polynomial matrix (rows `k < n`). -/
def colN (N : Mat) (n j : ℕ) : List PQ := (List.range n).map fun k => mget N k j

/-- A truncated series' coefficient at an integer index (`0` below `0`). -/
def iget (s : List PQ) (k : ℤ) : PQ := if k < 0 then 0 else lget s k.toNat

/-- The `θ`-coordinates (length `deg μ`) of a residue. -/
def resCoords (μ a : PQ) : List ℚ := (List.range μ.natDegree).map fun i => (nred μ a).coeff i

/-- The power basis `1, y, …, y^{n-1}` as an order basis (a computation device only). -/
def powB (n : ℕ) : OrderBasis :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : PQ) else 0,
   List.replicate n 1⟩

/-- `L·Ψ = I` for `Ψ` given by its columns (`L` by rows): the band map is injective. -/
def leftInv (L : List (List ℚ)) (cols : List (List ℚ)) : Bool :=
  let c := cols.length
  L.length == c &&
  (List.range c).all fun a => (List.range c).all fun b =>
    (((L.getD a []).zip (cols.getD b [])).map fun p => p.1 * p.2).sum == if a = b then 1 else 0

/-- **G3-D10.** An `L(D)` certificate (witnesses only, rule 9c): `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ` with
`δ = Π πᵢ^dexpᵢ`; integers `dⱼ`; `N S = h δ I` with `h = Π πᵢ^hexpᵢ`; `g = Π πᵢ^gexpᵢ` covering
`D`'s positive part; left inverses `L` (one per fibre) and `Linf` of the band matrices. -/
structure LCert where
  N : Mat
  d : List ℤ
  S : Mat
  dexp : List ℕ
  hexp : List ℕ
  gexp : List ℕ
  L : List (List (List ℚ))
  Linf : List (List ℚ)
deriving Inhabited

/-- **G4-D12.** A principal-divisor certificate: `a = δₐ⁻¹ Σ uₖ bₖ` and its inverse
`a⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` (both denominators over the listed fibres). -/
structure PCert where
  u : List PQ
  aexp : List ℕ
  u' : List PQ
  aexp' : List ℕ
deriving Inhabited

/-- Coordinates of a product (structure constants of the checked basis, G1's `MaxCert.m`). -/
def prodCoords (n : ℕ) (mc : MaxCert) (u v : List PQ) : List PQ :=
  (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 mc i j k).sum

end Old

def cC (C : Old.Curve) : Curve := ⟨C.n, C.low⟩
def cB (B : Old.OrderBasis) : OrderBasis := ⟨B.num, B.den⟩
def cM (c : Old.MaxCert) : MaxCert := ⟨c.one, c.m, c.p, c.e, c.a, c.a₂, c.w, c.al', c.be', c.s, c.t,
  c.U, c.V, c.Vi, c.d, c.g, c.h, c.al, c.be, c.k, c.ch, c.chW, c.Cw, c.Psi, c.R⟩
def cL (c : Old.LCert) : LCert := ⟨c.N, c.d, c.S, c.dexp, c.hexp, c.gexp, c.L, c.Linf⟩
def cP (c : Old.PCert) : PCert := ⟨c.u, c.aexp, c.u', c.aexp'⟩

-- the list, matrix and series helpers: `rfl`
example : Old.lget = lget := rfl
example : Old.ladd = ladd := rfl
example : Old.lneg = lneg := rfl
example : Old.lscale = lscale := rfl
example : Old.lmul = lmul := rfl
example : Old.leqN = leqN := rfl
example : Old.yreduce = yreduce := rfl
example : Old.mget = mget := rfl
example : Old.mmul = mmul := rfl
example : Old.mid = mid := rfl
example : Old.meq = meq := rfl
example : Old.recip = recip := rfl
example : Old.nred = nred := rfl
example : Old.smul' = smul' := rfl
example : Old.sadd = sadd := rfl
example : Old.sevalQ = sevalQ := rfl
example : Old.zget = zget := rfl
example : Old.zadd = zadd := rfl
example : Old.zmul = zmul := rfl
example : Old.sord = sord := rfl
example : Old.piPow = piPow := rfl
example : Old.colN = colN := rfl
example : Old.iget = iget := rfl
example : Old.resCoords = resCoords := rfl
example : Old.leftInv = leftInv := rfl

-- `detAux` is structurally recursive: by induction (the review's item 4)
theorem detAux_eq (a : ℕ → ℕ → PQ) (rs cols : List ℕ) : Old.detAux a rs cols = detAux a rs cols := by
  induction rs generalizing cols with
  | nil => rfl
  | cons r rs ih => simp only [Old.detAux, detAux, ih]
theorem mdet_eq : Old.mdet = mdet := by funext A n; exact detAux_eq _ _ _

-- the structure-taking definitions, through the conversions
example (C : Old.Curve) : C.Valid = (cC C).Valid := rfl
example (C : Old.Curve) : C.infExp = (cC C).infExp := rfl
example (C : Old.Curve) : cC C.atInf = (cC C).atInf := rfl
example (B : Old.OrderBasis) (n j : ℕ) : Old.denExcept B n j = denExcept (cB B) n j := rfl
example (c : Old.MaxCert) (i j k : ℕ) : Old.m3 c i j k = m3 (cM c) i j k := rfl
example (c : Old.MaxCert) (n : ℕ) (u v : List PQ) : Old.cmul c n u v = cmul (cM c) n u v := rfl
example (B : Old.OrderBasis) (n : ℕ) (u : List PQ) : Old.numPolyL B n u = numPolyL (cB B) n u := rfl
example (n : ℕ) (c : Old.MaxCert) (u v : List PQ) : Old.prodCoords n c u v = prodCoords n (cM c) u v := rfl
example (n : ℕ) : cB (Old.powB n) = powBK n := rfl
example (n : ℕ) : cB (Old.powB n) = powB n := rfl
example (ch : List (List (List PQ))) (G : List (List PQ)) (j : ℕ) : Old.chLevel ch G j = chLevel ch G j := rfl
example (c : Old.MaxCert) (k : ℕ) ch chW (n : ℕ) (G : List (List PQ)) :
    Old.checkChain c k ch chW n G = checkChain (cM c) k ch chW n G := rfl
theorem checkMaxAt_eq (C : Old.Curve) (B : Old.OrderBasis) (c : Old.MaxCert) :
    Old.checkMaxAt C B c = checkMaxAt (cC C) (cB B) (cM c) := by
  simp only [Old.checkMaxAt, checkMaxAt, mdet_eq]; rfl
theorem checkMax_eq (C : Old.Curve) (B : Old.OrderBasis) (c : Old.MaxCert) :
    Old.checkMax C B c = checkMax (cC C) (cB B) (cM c) := by
  simp only [Old.checkMax, checkMax, Old.checkMaxAt, checkMaxAt, mdet_eq]; rfl

end Risch.GC
