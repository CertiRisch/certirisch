import Mathlib.Algebra.MvPolynomial.Rename
import Risch.Lint.DroppedHyp

/-!
# The Kronecker certificate checker (ADR 0005, S18–S22)

Computable, kernel-checkable checkers for integration certificates over exp/log
towers, on **integer data only**:

* `IPoly n`: integer polynomials in `x, t₁, …, tₙ` as nested lists (not
  canonical), and `IExpr n`, expressions over them (`p`, `int`, `+`, `−`, `·`, `lift`).
  `toMv` gives the polynomial they denote (variable `0` is `x`, variable `i + 1`
  is `tᵢ₊₁`).
* `ident`: an identity check by **Kronecker evaluation**. The checker computes its
  own coefficient bound `M` (1-norms) and degree bounds, evaluates both sides at
  `x = N`, `tᵢ = N^(Wᵢ)` with `N = 2^(log₂ M + 2)`, and compares integers. `nonzero`
  is the exact nonzero test at the same base. Only ring operations on integers
  (GMP in the kernel); no polynomial division and no polynomial gcd (ADR 0003 §6).
* `ITower n`: an integer tower descriptor (`log(un/ud)`, `exp(bn/bd)`), `valid`, and
  `ITower.scaled`, the scaled derivation `σ, δ = σ·D` built from integer data only.
* `FExpr n`: the readable integrand language, with `numDen` and `wellDefined`.
* `checkDerivK` (`∫ f = v`) and `checkRootK` (a root sum), each defined as the
  conjunction of an explicit list of conjuncts (`…Parts`), so that tests can name
  the conjunct that rejects a forgery and `scripts/mutation_checkers.py` can delete
  conjuncts one at a time.

Signed off 2026-10-30 (ADR 0005): S18, S19 (`toMv`), S21 (syntax, `numDen`,
`wellDefined`), `ident`, `nonzero`, S20 (`ITower`, `valid`, `scaled`).
`checkDerivK`/`checkRootK` are signed off on condition (review 2, M-1, M-2) of
the controls in `Test/KroneckerCheckers.lean` passing and `ITower.toTower` having
a body. The meanings in `Lvl n` (`toLvl`, `FExpr.denote`, `ITower.toTower`,
`traceLvl`) and the soundness theorems come with the reference levels (P2, P2f).
-/

namespace Risch.Kronecker

/-! ### S18. Integer polynomials and expressions -/

/-- **S18.** Integer polynomials in `x, t₁, …, tₙ`, nested lists, lowest degree
first, outermost variable first. Not canonical (trailing zeros allowed). -/
def IPoly : ℕ → Type
  | 0 => List Int
  | n + 1 => List (IPoly n)

namespace IPoly

def zero : (n : ℕ) → IPoly n
  | 0 => ([] : List Int)
  | n + 1 => ([] : List (IPoly n))

def const : (n : ℕ) → Int → IPoly n
  | 0, k => ([k] : List Int)
  | n + 1, k => ([const n k] : List (IPoly n))

def x : (n : ℕ) → IPoly n
  | 0 => ([0, 1] : List Int)
  | n + 1 => ([x n] : List (IPoly n))

/-- The generator `tᵢ₊₁` (`i : Fin n`): the outermost variable if `i = n − 1`,
otherwise a generator of the level below, lifted. -/
def gen : (n : ℕ) → Fin n → IPoly n
  | 0, i => i.elim0
  | n + 1, i =>
    if h : (i : ℕ) = n then ([zero n, const n 1] : List (IPoly n))
    else ([gen n ⟨i, by omega⟩] : List (IPoly n))

/-- `z^k` as an outermost-variable monomial (used for `z`-polynomials). -/
def topPow (n : ℕ) (k : ℕ) : IPoly (n + 1) :=
  (List.replicate k (zero n) ++ [const n 1] : List (IPoly n))

def ev : (n : ℕ) → List Int → IPoly n → Int
  | 0, pts, p => (p : List Int).foldr (fun c acc => c + pts.headD 0 * acc) 0
  | n + 1, pts, p => (p : List (IPoly n)).foldr
      (fun a acc => ev n pts.tail a + pts.headD 0 * acc) 0

def nm : (n : ℕ) → IPoly n → Nat
  | 0, p => (p : List Int).foldl (fun s c => s + c.natAbs) 0
  | n + 1, p => (p : List (IPoly n)).foldl (fun s a => s + nm n a) 0

def zipMax : List Nat → List Nat → List Nat
  | a :: as, b :: bs => max a b :: zipMax as bs
  | [], bs => bs
  | as, [] => as

def dg : (n : ℕ) → IPoly n → List Nat
  | 0, p => [(p : List Int).length - 1]
  | n + 1, p => ((p : List (IPoly n)).length - 1) ::
      (p : List (IPoly n)).foldl (fun m a => zipMax m (dg n a)) []

/-- **S19.** The polynomial a list denotes: variable `0` is `x`, variable `i + 1`
is `tᵢ₊₁` (review M-2/L-2). -/
noncomputable def toMv : (n : ℕ) → IPoly n → MvPolynomial (Fin (n + 1)) ℤ
  | 0, p => (p : List Int).foldr (fun c acc => MvPolynomial.C c + MvPolynomial.X 0 * acc) 0
  | n + 1, p => (p : List (IPoly n)).foldr (fun a acc =>
      MvPolynomial.rename Fin.castSucc (toMv n a) + MvPolynomial.X (Fin.last (n + 1)) * acc) 0

/-- A list of coefficients of the level below, as a polynomial one level up. -/
def ofCoeffs {n : ℕ} (l : List (IPoly n)) : IPoly (n + 1) := l
/-- The coefficients of a polynomial one level up. -/
def coeffs {n : ℕ} (a : IPoly (n + 1)) : List (IPoly n) := a

end IPoly

/-- **S18.** Expressions over integer polynomials (`lift` embeds a coefficient
expression of the level below). -/
inductive IExpr : ℕ → Type where
  | p {n : ℕ} (a : IPoly n) : IExpr n
  | int {n : ℕ} (k : Int) : IExpr n
  | add {n : ℕ} (a b : IExpr n) : IExpr n
  | sub {n : ℕ} (a b : IExpr n) : IExpr n
  | mul {n : ℕ} (a b : IExpr n) : IExpr n
  | lift {n : ℕ} (a : IExpr n) : IExpr (n + 1)

namespace IExpr

def zipAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: zipAdd as bs
  | [], bs => bs
  | as, [] => as

def ev : {n : ℕ} → List Int → IExpr n → Int
  | n, pts, p a => IPoly.ev n pts a
  | _, _, int k => k
  | _, pts, add a b => a.ev pts + b.ev pts
  | _, pts, sub a b => a.ev pts - b.ev pts
  | _, pts, mul a b => a.ev pts * b.ev pts
  | _, pts, lift a => a.ev pts.tail

/-- Bound on the 1-norm of the expanded polynomial. -/
def nm : {n : ℕ} → IExpr n → Nat
  | n, p a => IPoly.nm n a
  | _, int k => k.natAbs
  | _, add a b => a.nm + b.nm
  | _, sub a b => a.nm + b.nm
  | _, mul a b => a.nm * b.nm
  | _, lift a => a.nm

/-- Degree bounds per variable, outermost first. -/
def dg : {n : ℕ} → IExpr n → List Nat
  | n, p a => IPoly.dg n a
  | _, int _ => []
  | _, add a b => IPoly.zipMax a.dg b.dg
  | _, sub a b => IPoly.zipMax a.dg b.dg
  | _, mul a b => zipAdd a.dg b.dg
  | _, lift a => 0 :: a.dg

/-- **S19.** The polynomial an expression denotes. -/
noncomputable def toMv : {n : ℕ} → IExpr n → MvPolynomial (Fin (n + 1)) ℤ
  | n, p a => IPoly.toMv n a
  | _, int k => MvPolynomial.C k
  | _, add a b => a.toMv + b.toMv
  | _, sub a b => a.toMv - b.toMv
  | _, mul a b => a.toMv * b.toMv
  | _, lift a => MvPolynomial.rename Fin.castSucc a.toMv

/-- A sum of expressions. -/
def sum {n : ℕ} (l : List (IExpr n)) : IExpr n := l.foldr add (int 0)

end IExpr

/-! ### S22 (core). The Kronecker check and the nonzero test -/

def kpoints (N : Nat) (D : List Nat) : List Int :=
  (D.foldr (fun d (acc : List Int × Nat) => ((acc.2 : Int) :: acc.1, acc.2 ^ (d + 1)))
    ([], N)).1

/-- The Kronecker identity check, with its own bound computation. -/
def ident {n : ℕ} (lhs rhs : IExpr n) : Bool :=
  let M := lhs.nm + rhs.nm
  let B := Nat.log2 M + 2
  let pts := kpoints (2 ^ B) (IPoly.zipMax lhs.dg rhs.dg)
  lhs.ev pts == rhs.ev pts

/-- The nonzero test, at `ident`'s base (review M-1): exact. -/
def nonzero {n : ℕ} (e : IExpr n) : Bool :=
  e.ev (kpoints (2 ^ (Nat.log2 e.nm + 2)) e.dg) != 0

/-! ### S20. The integer tower descriptor and its scaled derivation (review H-2) -/

/-- One step over level `n`, as integer data: `log(un/ud)` or `exp(bn/bd)`. -/
inductive IStep (n : ℕ) where
  | log (un ud : IPoly n)
  | exp (bn bd : IPoly n)

/-- **S20.** An integer tower descriptor (what the checkers read). -/
inductive ITower : ℕ → Type where
  | base : ITower 0
  | snoc {n : ℕ} (T : ITower n) (s : IStep n) : ITower (n + 1)

/-- Every step's data is nonzero where it must be (`un, ud ≠ 0`; `bd ≠ 0`).
This checks **nonzero data, not regularity** (review 2, L-1): `exp 0`, `log 2`,
`log(x/x)` and `log x, log x²` are valid, and their new generator is a constant.
The checkers' statements hold in `Lvl n` for every valid descriptor; theorems
about realizations of such towers are vacuous over `Q̄` and need
`IsRegularTower` to mean what they say. -/
def ITower.valid : {n : ℕ} → ITower n → Bool
  | 0, .base => true
  | _, .snoc T (.log un ud) => T.valid && nonzero (.p un) && nonzero (.p ud)
  | _, .snoc T (.exp _ bd) => T.valid && nonzero (.p bd)

/-- The scaled derivation as data: `σ` and `δ` on expressions. -/
structure Scaled (n : ℕ) where
  σ : IExpr n
  δ : IExpr n → IExpr n

/-- `d/dx` on `ℤ[x]`, symbolically. -/
def derivX (a : IPoly 0) : IPoly 0 :=
  (((a : List Int).zipIdx.drop 1).map fun (c, j) => (j : Int) * c : List Int)

/-- One level up: coefficients scaled by `m` (`σ' = σ·m`), `δ' t = dt`. Written over a
general index `k` with `k = n + 1`, so that the recursion is structural (and the
kernel can reduce it). -/
def δUpAux {n : ℕ} (S : Scaled n) (m : IExpr n) (dt : IExpr (n + 1)) :
    {k : ℕ} → IExpr k → k = n + 1 → IExpr (n + 1)
  | _, .p a, h => IExpr.sum (((h ▸ a : IPoly (n + 1)).coeffs.zipIdx).map fun (c, i) =>
      .add (.mul (.lift (.mul m (S.δ (.p c)))) (.p (IPoly.topPow n i)))
        (.mul (.mul (.int i) (.mul (.lift (.p c)) (.p (IPoly.topPow n (i - 1))))) dt))
  | _, .int _, _ => .int 0
  | _, .add a b, h => .add (δUpAux S m dt a h) (δUpAux S m dt b h)
  | _, .sub a b, h => .sub (δUpAux S m dt a h) (δUpAux S m dt b h)
  | _, .mul a b, h => .add (.mul (δUpAux S m dt a h) (h ▸ b)) (.mul (h ▸ a) (δUpAux S m dt b h))
  | _, .lift c, h => .mul (.lift m) (.lift (S.δ (Nat.succ.inj h ▸ c)))

def δUp {n : ℕ} (S : Scaled n) (m : IExpr n) (dt : IExpr (n + 1)) (e : IExpr (n + 1)) :
    IExpr (n + 1) := δUpAux S m dt e rfl

/-- `d/dx` on level-0 expressions (general index, as for `δUpAux`). -/
def δ0Aux : {k : ℕ} → IExpr k → k = 0 → IExpr 0
  | _, .p a, h => .p (derivX (h ▸ a))
  | _, .int _, _ => .int 0
  | _, .add a b, h => .add (δ0Aux a h) (δ0Aux b h)
  | _, .sub a b, h => .sub (δ0Aux a h) (δ0Aux b h)
  | _, .mul a b, h => .add (.mul (δ0Aux a h) (h ▸ b)) (.mul (h ▸ a) (δ0Aux b h))
  | _, .lift _, h => absurd h (Nat.succ_ne_zero _)

/-- **S20.** The scaled derivation of an integer tower, from integer data only:
base `σ = 1`, `δ = d/dx`; `log(un/ud)`: `σ' = σ·un·ud`, `δ' t = δun·ud − un·δud`;
`exp(bn/bd)`: `σ' = σ·bd²`, `δ' t = (δbn·bd − bn·δbd)·t`. -/
def ITower.scaled : {n : ℕ} → ITower n → Scaled n
  | 0, .base => ⟨.int 1, fun e => δ0Aux e rfl⟩
  | _, .snoc T (.log un ud) =>
    let S := T.scaled
    let m : IExpr _ := .mul (.p un) (.p ud)
    let dt : IExpr (_ + 1) := .lift (.sub (.mul (S.δ (.p un)) (.p ud)) (.mul (.p un) (S.δ (.p ud))))
    ⟨.lift (.mul S.σ m), δUp S m dt⟩
  | _, .snoc T (.exp bn bd) =>
    let S := T.scaled
    let m : IExpr _ := .mul (.p bd) (.p bd)
    let dt : IExpr (_ + 1) := .mul (.lift (.sub (.mul (S.δ (.p bn)) (.p bd)) (.mul (.p bn) (S.δ (.p bd)))))
      (.p (IPoly.topPow _ 1))
    ⟨.lift (.mul S.σ m), δUp S m dt⟩

/-! ### S21. The readable integrand language -/

inductive FExpr (n : ℕ) where
  | x
  | t (i : Fin n)
  | int (k : Int)
  | add (a b : FExpr n)
  | sub (a b : FExpr n)
  | mul (a b : FExpr n)
  | div (a b : FExpr n)
  | pow (a : FExpr n) (k : ℕ)

namespace FExpr
variable {n : ℕ}
def numDen : FExpr n → IExpr n × IExpr n
  | x => (.p (IPoly.x n), .int 1)
  | t i => (.p (IPoly.gen n i), .int 1)
  | int k => (.int k, .int 1)
  | add a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.add (.mul p s) (.mul r q), .mul q s)
  | sub a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.sub (.mul p s) (.mul r q), .mul q s)
  | mul a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.mul p r, .mul q s)
  | div a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.mul p s, .mul q r)
  | pow a k => let (p, q) := a.numDen; ((List.replicate k p).foldl .mul (.int 1),
      (List.replicate k q).foldl .mul (.int 1))
def wellDefined : FExpr n → Bool
  | div a b => a.wellDefined && b.wellDefined && nonzero b.numDen.1 && nonzero b.numDen.2
  | add a b | sub a b | mul a b => a.wellDefined && b.wellDefined
  | pow a _ => a.wellDefined
  | _ => true
end FExpr

/-! ### S22. Checkers -/

/-- **S22.** The conjuncts of `∫ f = vnum/vden` on the integer tower `T`, in order:
`[valid, wellDefined, vden ≠ 0, identity]` (review L-4: no separate `nonzero fd`,
implied by `wellDefined`). Tests name the conjunct that rejects a forgery. -/
def checkDerivKParts {n : ℕ} (T : ITower n) (f : FExpr n) (vnum vden : IPoly n) : List Bool :=
  let S := T.scaled
  let (fn, fd) := f.numDen
  let vn : IExpr n := .p vnum
  let vd : IExpr n := .p vden
  [T.valid, f.wellDefined, nonzero vd,
    ident (.mul (.mul (.mul S.σ fn) vd) vd) (.mul (.sub (.mul (S.δ vn) vd) (.mul vn (S.δ vd))) fd)]

/-- **S22.** The derivative checker: every conjunct holds. -/
def checkDerivK {n : ℕ} (T : ITower n) (f : FExpr n) (vnum vden : IPoly n) : Bool :=
  (checkDerivKParts T f vnum vden).all id

/-- Power sums `p₀, …, p_{m−1}` of the roots of `R` (`m = deg R`; Newton). -/
def powerSums (R : List Int) : List Rat := Id.run do
  let m := R.length - 1
  let lc : Rat := R.getD m 1
  let c := fun (j : Nat) => (R.getD j 0 : Rat) / lc
  let mut p : Array Rat := #[(m : Rat)]
  for k in [1:m] do
    let mut s : Rat := (k : Rat) * c (m - k)
    for j in [1:k] do
      s := s + c (m - j) * p.getD (k - j) 0
    p := p.push (-s)
  return p.toList

def lcmDen (l : List Rat) : Nat := l.foldl (fun a q => Nat.lcm a q.den) 1

/-- **S22.** A root sum (D5): `R ∈ ℤ[z]`; `S, A, Q, g, H ∈ ℤ[x, t…][z]` (lists of
coefficients in `z`); `B ∈ ℤ[x, t…]`; `e ∈ ℤ`.

*Producers* (review 2, L-3): strip trailing zeros from `R` and `g`. The checker
rejects an `R` whose last entry is `0` and a `g` with `length ≥ length R`, even
when the data are otherwise honest (sound, but incomplete). Trailing zeros in
`S, A, Q, H, B` are accepted. -/
structure RootSumK (n : ℕ) where
  R : List Int
  S : List (IPoly n)
  A : List (IPoly n)
  Q : List (IPoly n)
  g : List (IPoly n)
  H : List (IPoly n)
  B : IPoly n
  e : Int

/-- **S22.** The conjuncts of `∫ f = Σ_{R(α)=0} α·log S(α)`, in order:
`[valid, wellDefined, lc R ≠ 0, length g < length R, B ≠ 0, e ≠ 0, id₁, id₂, id₃]`.
The side conditions are the P1b review's H-1. The identities are
1. `S·A − B = R·Q`;
2. `e·z·δS·A = g + R·H`;
3. `d·e·fn·σ·B = (Σᵢ cᵢ gᵢ)·fd`, with `cᵢ = d·pᵢ` and `pᵢ` the power sums of `R`.

Squarefreeness of `R` is not required (review M-3: soundness counts
multiplicity). -/
def checkRootKParts {n : ℕ} (T : ITower n) (f : FExpr n) (r : RootSumK n) : List Bool :=
  let S := T.scaled
  let (fn, fd) := f.numDen
  let ps := powerSums r.R
  let d := lcmDen ps
  let cs : List Int := ps.map fun (q : Rat) => (q * (d : Rat)).num
  let Rz : IPoly (n + 1) := IPoly.ofCoeffs (r.R.map (IPoly.const n))
  let dS : IExpr (n + 1) := IExpr.sum ((r.S.zipIdx).map fun (c, i) =>
    .mul (.lift (S.δ (.p c))) (.p (IPoly.topPow n i)))
  let tr : IExpr n := IExpr.sum ((r.g.zip cs).map fun (gi, ci) => .mul (.int ci) (.p gi))
  [T.valid, f.wellDefined, r.R.getLastD 0 != 0, decide (r.g.length < r.R.length),
    nonzero (.p r.B), r.e != 0,
    ident (.sub (.mul (.p (IPoly.ofCoeffs r.S)) (.p (IPoly.ofCoeffs r.A))) (.lift (.p r.B)))
      (.mul (.p Rz) (.p (IPoly.ofCoeffs r.Q))),
    ident (.mul (.int r.e) (.mul (.p (IPoly.topPow n 1)) (.mul dS (.p (IPoly.ofCoeffs r.A)))))
      (.add (.p (IPoly.ofCoeffs r.g)) (.mul (.p Rz) (.p (IPoly.ofCoeffs r.H)))),
    ident (.mul (.mul (.mul (.int ((d : Int) * r.e)) fn) S.σ) (.p r.B)) (.mul tr fd)]

/-- **S22.** The root-sum checker: every conjunct holds. -/
def checkRootK {n : ℕ} (T : ITower n) (f : FExpr n) (r : RootSumK n) : Bool :=
  (checkRootKParts T f r).all id

end Risch.Kronecker
