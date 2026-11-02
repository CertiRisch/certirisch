import Risch

/-!
# P9 end-to-end path tests (checklist item 5; ADR 0005, P9 merge condition)

Two runs of LimitedIntegrate over `K = ℚ(x)(t₁)`, `t₁ = log x`, as IntegratePrimitive on log towers
calls it. Each stage's check and its computed next problem are executed (`#guard`); witnesses
(gcds, splits, the common multiple) are supplied and checked. Two parts are **executable twins** of
proved definitions, run here:
* the Liouvillian rounds (`roundX`, `runX`: the list form of `LState.next` / `liouRun`,
  `Risch/Rde/Liouvillian.lean`), at level 1 (`Dt₁ = 1/x` over `ℚ(x)`) and at level 0
  (`Dx = 1` over `ℚ` with the zero derivation, `η₀ = 1`);
* the output rows (`outRows`: `LState.toOut`'s link rows and state rows).

**The constant-field step at the bottom of the recursion is the proved definition
`Risch.Rde.constFieldAns`** (`constFieldAns_spec`), executed and checked by `ansCheck`.
The agreement lemmas between the twins and the spec-level stages are P10 work (as for P8).

* **Test 1**: `LimitedIntegrate(1, 1/(x t₁))` (from `∫ log(log x)`); answer `v = x`, `c = 0`.
* **Test 2**: `LimitedIntegrate(1/t₁², 1/(x t₁))` (`deg h = 1`); answer: no solution.
-/

namespace Risch.P9E2E

open Risch CompPoly CPolynomial Risch.Poly Risch.Linear
open scoped Differential

section Generic
variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

def gcdCheck (a b g qa qb s t : Poly K) : Bool :=
  a == g * qa && b == g * qb && s * a + t * b == g

def splitCheck (η d ds dn s qs : Poly K) (N : ℕ) (qn u v w : Poly K) : Bool :=
  d == ds * dn && dn == s * qs && s ^ N == dn * qn && u * s + v * polyDM η s == 1 &&
    polyDM η ds == ds * w && ds != 0

/-- `x ≡ y` as fractions (cross-multiplication). -/
def feq (x y : RatFn K) : Bool := x.num * y.den == y.num * x.den

/-- `ν∞(x) = deg den − deg num` for `x ≠ 0`. -/
def nuInf (x : RatFn K) : ℤ := (x.den.natDegree : ℤ) - x.num.natDegree

/-- LinearConstraints (Lemma 7.1.1): divide `num gᵢ · qdᵢ` by `d`; the rows are the coefficients
of the remainders. -/
def linCons (d : Poly K) (g : List (RatFn K)) (qd : List (Poly K)) :
    List (Poly K) × List (Poly K) :=
  let pairs := (g.zip qd).map fun (gi, qi) => ((gi.num * qi) / d, (gi.num * qi) % d)
  (pairs.map Prod.fst, pairs.map Prod.snd)

def rowsOf {n : ℕ} (r : Fin n → Poly K) (deg : ℕ) : List (Eqn K n) :=
  (List.range (deg + 1)).map fun j => (fun i => (r i).coeff j, 0)

/-- The `ParamRdeAns.Check` identity for `b`, `g`, a basis `f`, rows `A`, and `W`. -/
def ansCheck {m r s : ℕ} (b : K) (g : Fin m → K) (f : Fin r → K) (A : Fin s → Fin (m + r) → K)
    (W : Fin s → K) : Bool :=
  (List.finRange s).all (fun l => (List.finRange (m + r)).all fun j => (A l j)′ == 0) &&
  (List.finRange (m + r)).all fun j =>
    (List.finRange s).foldl (fun acc l => acc + W l * A l j) 0 ==
      Fin.addCases (fun i => -g i) (fun j' => (f j')′ + b * f j') j


/-- An answer in list form: the basis `f` and the rows on `(query parameters ; d)`. -/
abbrev LAns (K : Type*) := List K × List (List K)

/-- **The constant-field oracle, executed**: the proved `Risch.Rde.constFieldAns`
(`constFieldAns_spec`), checked by `ansCheck`, in list form. -/
def cfOracle (b : K) (g : List K) : Option (LAns K) :=
  let gv : Fin g.length → K := fun i => g.get i
  let ans := Risch.Rde.constFieldAns b gv
  let f : Fin 1 → K := ans.f
  let A : Fin 1 → Fin (g.length + 1) → K := ans.A
  let W : Fin 1 → K := ans.W
  if ansCheck b gv f A W then some ([f 0], [List.ofFn (A 0)]) else none

/-- `a·tʲ`. -/
def mono (a : K) (j : ℕ) : Poly K := CPolynomial.C a * CPolynomial.X ^ j

/-- The state of the Liouvillian rounds, in list form (`LState`, with `emb` the first `m`). -/
structure LSx (K : Type*) [Zero K] where
  P : List (Poly K)
  Q : List (Poly K)
  rows : List (List K)

/-- **One Liouvillian round, executed** (`LState.next`): query the coefficients of `tʲ`, extend
the parameters by the answer's basis. -/
def roundX (η₀ : K) (oracle : List K → Option (LAns K)) (j : ℕ) (S : LSx K) : Option (LSx K) :=
  match oracle (S.Q.map fun q => q.coeff j) with
  | none => none
  | some (f, A) => some
    { P := S.P ++ f.map (mono · j)
      Q := S.Q.map (fun q => q - mono (q.coeff j) j) ++ f.map fun fi => -mono (η₀ * j * fi) (j - 1)
      rows := S.rows.map (· ++ List.replicate f.length 0) ++ A }

/-- The rounds `j − 1, …, 0` (`liouRun`). -/
def runX (η₀ : K) (oracle : List K → Option (LAns K)) : ℕ → LSx K → Option (LSx K)
  | 0, S => some S
  | j + 1, S => (roundX η₀ oracle j S).bind (runX η₀ oracle j)

/-- The initial state (`liouInit`, when no coefficient lies above `n`). -/
def initX (q : List (Poly K)) : LSx K := ⟨q.map fun _ => 0, q, []⟩

/-- The output rows on `(c ; e)` (`LState.toOut`): the link rows `e_i − c_i = 0`, then the state's
rows padded on `c`. -/
def outRows (m : ℕ) (S : LSx K) : List (List K) :=
  ((List.range m).map fun i =>
    (List.range m).map (fun i' => if i' = i then (-1 : K) else 0) ++
      (List.range S.P.length).map fun l => if l = i then (1 : K) else 0) ++
  S.rows.map (List.replicate m 0 ++ ·)

/-- Lists to `Fin` vectors and matrices. -/
def vec (n : ℕ) (l : List K) : Fin n → K := fun j => l.getD j 0
def mat (s n : ℕ) (rows : List (List K)) : Fin s → Fin n → K := fun i => vec n (rows.getD i [])
def eqns (n : ℕ) (rows : List (List K)) : List (Eqn K n) := rows.map fun r => (vec n r, 0)

/-- `W` by P6's `solve` on `Aᵀ·W = vec`, then `ansCheck` (as `findW_spec`). -/
def solveCheck (m r s : ℕ) (b : K) (g : Fin m → K) (f : Fin r → K) (A : Fin s → Fin (m + r) → K) :
    Bool :=
  match solve (m + r) s (Matrix.transpose A)
      (Fin.addCases (motive := fun _ => K) (fun i => -g i) (fun j => (f j)′ + b * f j)) with
  | .inl W => ansCheck b g f A W
  | .inr _ => false

end Generic

/-! ## Level 1: `K = ℚ(x)(t₁)`, coefficients in `k = ℚ(x)`, `Dt₁ = 1/x` -/

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body

def x : k := Frac.X
def Q (l : List k) : Poly k := CPolynomial.ofArray l.toArray
def mkk (a b : Poly k) : RatFn k := if h : b = 0 then 0 else ⟨a, b, h⟩
def ηlog : Poly k := Q [1 / x]

/-- The right sides `g = (1, −1/(x t₁))`. -/
def g1 : List (RatFn k) := [mkk (Q [1]) (Q [1]), mkk (Q [-1 / x]) (Q [0, 1])]

/-! ### Stage 1: parametric normal denominator, `f = 0`, monic witnesses -/
-- `e = t₁` is a common multiple: `den g₁ = 1`, `den g₂ = t₁` (quotients `t₁`, `1`); `e ≠ 0`
#guard withDx (Q [0, 1] == (g1.getD 0 0).den * Q [0, 1] && Q [0, 1] == (g1.getD 1 0).den * Q [1] && Q [0, 1] != 0)
-- split `e = 1·t₁`, `t₁` normal (`0·t₁ + x·(1/x) = 1`)
#guard withDx (splitCheck ηlog (Q [0, 1]) 1 (Q [0, 1]) (Q [0, 1]) 1 1 1 0 (Q [x]) 0)
-- `h = gcd(t₁, Dt₁) = 1`, monic; `c₀ = gcd(1, t₁) = 1`, `c₂ = 1`
#guard withDx (gcdCheck (Q [0, 1]) (polyDM ηlog (Q [0, 1])) 1 (Q [0, 1]) (Q [1 / x]) 0 (Q [x]) &&
  (1 : Poly k).leadingCoeff == 1)
-- next problem: `a = h = 1`, `b = −Dh = 0`, right sides `h²·g = g`
#guard withDx (polyDM ηlog 1 == 0)

/-! ### Stage 2: special part (primitive): `b = 0` is polynomial; `gᵢ` stay rational -/

/-! ### Stage 3: LinearConstraints, `d = t₁` -/
#guard withDx (let (q, r) := linCons (Q [0, 1]) g1 [Q [0, 1], Q [1]]
  q == [Q [1], 0] && r == [0, Q [-1 / x]])
-- the row `c₁·(−1/x) = 0` (coefficient of `t₁⁰`)

/-! ### Stage 4: the limited-integration bound (Cor. 7.2.1): `μ = min(0, 1) = 0`, `N = 0 + 1 = 1` -/
#guard withDx (min (nuInf (g1.getD 0 0)) (nuInf (g1.getD 1 0)) == 0 &&
  ((1 : Poly k).natDegree : ℤ) + max (0 : ℤ) (1 - min (nuInf (g1.getD 0 0)) (nuInf (g1.getD 1 0))) == 1)

/-! ### Stage 5: divide-by-g / SPDE: `a = 1`, so no step; the invariant `b = 0` holds -/
#guard withDx ((1 : Poly k) == 1 && (0 : Poly k) == 0)

/-! ### Stage 6: the Liouvillian rounds at level 1 (`b = 0`, `Dt₁ = 1/x`, `n = 1`), executed by
`runX` on the right sides `q = (1, 0)`. Round `j = 1` queries `(0, 0)`; round `j = 0` queries
`(1, 0, −1/x)`, answered by the level-0 pipeline below. -/
-- no coefficient of `q` lies above `n = 1`, so ConstantSystem's high rows are empty
#guard withDx ((Q [1]).natDegree ≤ 1 && (0 : Poly k).natDegree ≤ 1)

/-! ### The level-0 pipeline for the query `y′ = c₀·1 + c₁·0 + d₁·(−1/x)` over `ℚ(x)`
(`t = x` over `ℚ` with the zero derivation, `η₀ = 1`) -/

section Level0
local instance : Differential ℚ := ⟨zeroDer⟩
def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩
def η0 : Poly ℚ := P [1]
def g0 : List (RatFn ℚ) := [mk (P [1]) 1, 0, mk (P [-1]) (P [0, 1])]

-- normal denominator: `e = x`, split `1·x` (`0·x + 1·1 = 1`), `h = gcd(x, 1) = 1` monic
#guard splitCheck η0 (P [0, 1]) 1 (P [0, 1]) (P [0, 1]) 1 1 1 0 1 0
#guard gcdCheck (P [0, 1]) (polyDM η0 (P [0, 1])) 1 (P [0, 1]) 1 0 1
-- LinearConstraints with `d = x`: `q = (1, 0, 0)`, `r = (0, 0, −1)`, so the row `d₁ = 0`
#guard (let (q, r) := linCons (P [0, 1]) g0 [P [0, 1], P [0, 1], P [1]]
  q == [P [1], 0, 0] && r == [0, 0, P [-1]])
-- bound: `μ = 0`, `N = 1`
#guard min (nuInf (g0.getD 0 0)) (nuInf (g0.getD 2 0)) == 0
-- the Liouvillian rounds at level 0 (`n = 1`), **executed**, with the proved constant-field answer
-- at the bottom: round 1 queries `(0, 0, 0)`, round 0 queries `(1, 0, 0, −1)`
def run0 : Option (LSx ℚ) := runX (1 : ℚ) (cfOracle 0) 2 (initX [P [1], 0, 0])
#guard match run0 with
  | some S => S.P == [0, 0, 0, P [0, 1], P [1]] && S.Q.all (· == 0) &&
      S.rows == [[0, 0, 0, 0, 0], [-1, 0, 0, 1, 0]]
  | none => false
-- negative control: an answer for the wrong `b` fails `ansCheck`, so the round rejects
def wrongOracle (g : List ℚ) : Option (LAns ℚ) :=
  let gv : Fin g.length → ℚ := fun i => g.get i
  let ans := Risch.Rde.constFieldAns (1 : ℚ) gv
  let f : Fin 1 → ℚ := ans.f
  let A : Fin 1 → Fin (g.length + 1) → ℚ := ans.A
  let W : Fin 1 → ℚ := ans.W
  if ansCheck 0 gv f A W then some ([f 0], [List.ofFn (A 0)]) else none
#guard (runX (1 : ℚ) wrongOracle 2 (initX [P [1], 0, 0])).isNone
def run0S : LSx ℚ := run0.getD ⟨[], [], []⟩
end Level0

def liftQ (a : ℚ) : k := Frac.cst a
def liftP (p : Poly ℚ) : k := Frac.mk (RatFn.ofPoly p)

/-- **The level-0 answer, assembled** (`LState.toOut`, then `h = 1`): basis `f = P`, rows: the link
rows and state rows on `(c ; e)`, and the level-0 LinearConstraints row `−d₁ = 0`. -/
def ans0f : List k := run0S.P.map liftP
def ans0A : List (List k) := ((outRows 3 run0S) ++ [[0, 0, -1, 0, 0, 0, 0, 0]]).map (fun r : List ℚ => r.map liftQ)
def gq : Fin 3 → k := withDx ![1, 0, -1 / x]
-- `W` is computed by `solve`, and the answer passes `ParamRdeAns.Check`
#guard withDx (ans0f.length == 5 && ans0A.length == 6 && solveCheck 3 5 6 0 gq (vec 5 ans0f) (mat 6 8 ans0A))
-- negative control: the basis `2x` in place of `x` is unsound, so no `W` exists
#guard withDx (!solveCheck 3 5 6 0 gq (vec 5 (ans0f.set 3 (2 * x))) (mat 6 8 ans0A))

/-- The level-1 oracle: the round-1 query `(0, 0)` has the answer `f = (1)` with no rows (checked);
the round-0 query is answered by the level-0 pipeline above (checked). Any other query rejects. -/
def oracle1 (g : List k) : Option (LAns k) := withDx
  (if g == [0, 0] then
    (if ansCheck (m := 2) (r := 1) (s := 0) 0 (vec 2 g) ![1] Fin.elim0 Fin.elim0 then some ([1], [])
      else none)
  else if g == [1, 0, -1 / x] then
    (if solveCheck 3 5 6 0 (vec 3 g) (vec 5 ans0f) (mat 6 8 ans0A) then some (ans0f, ans0A)
      else none)
  else none)

-- the level-1 rounds, **executed**: both queries are made and answered
def run1 : Option (LSx k) := runX (1 / x) oracle1 2 (initX [Q [1], 0])
#guard withDx (match run1 with
  | some S => S.P == [0, 0, Q [0, 1], 0, 0, 0, Q [x], Q [1]] && S.Q.all (· == 0) &&
      S.rows.length == 6
  | none => false)
def run1S : LSx k := run1.getD ⟨[], [], []⟩

/-! ### Stage 7: ConstantSystem on all the rows

Unknowns `(c₀, c₁ ; e₀ … e₇)`: the output rows of the level-1 run and the level-1
LinearConstraints row `c₁·(−1/x) = 0`. The kernel has `c₁ = 0`, `e₂ = d₁ = 0` and `e₆ = c₀`, and
contains a vector with `c₀ ≠ 0`. With `c₀ = 1`: `p = e₂·t₁ + e₆·x + e₇ = x + e₇`, so `v = x` (up to a
constant) and `c = c₁ = 0`. -/
-- The output rows are already constant (`paramLiouvillian_rowsConst`); only the LinearConstraints
-- row is not. ConstantSystem is applied to that row, and the constant rows are appended: by
-- `constantSystem_spec` the constant solutions are those of the whole system.
def lcRows1 : List (Eqn k 10) := withDx (eqns 10 [[0, -1 / x, 0, 0, 0, 0, 0, 0, 0, 0]])
def outEqs1 : List (Eqn k 10) := eqns 10 (outRows 2 run1S)
def sys1 : List (Eqn k 10) := withDx (constantSystem lcRows1) ++ outEqs1
/-- A constant of `ℚ(x)` as a rational (checked to round-trip, below). -/
def toQ (a : k) : ℚ := a.1.num.coeff 0 / a.1.den.coeff 0
/-- The system over `ℚ`; every entry is checked to be the image of its `toQ`, and every right side
is `0`. (P6's `kernel` builds its eliminated matrices as closures, so it is run over `ℚ`.) -/
def toMatQ {n : ℕ} (E : List (Eqn k n)) : Matrix (Fin E.length) (Fin n) ℚ :=
  fun i j => toQ ((E.get i).1 j)
def allConstQ {n : ℕ} (E : List (Eqn k n)) : Bool :=
  E.all fun e => (List.finRange n).all fun j => liftQ (toQ (e.1 j)) == e.1 j && e.2 == 0
#guard withDx (allConstQ sys1)
-- the derivation confirms constancy too
#guard withDx (sys1.all fun e => (List.finRange 10).all fun j => (e.1 j)′ == 0)
/-- The rows over `ℚ`. -/
def rowsQ {n : ℕ} (E : List (Eqn k n)) : List (List ℚ) :=
  E.map fun e => (List.finRange n).map fun j => toQ (e.1 j)
/-- `v` solves every row. -/
def solvesQ (A : List (List ℚ)) (v : List ℚ) : Bool :=
  A.all fun r => ((r.zip v).map fun (a, b) => a * b).sum == 0
/-- `yᵀA = φ`: the functional `φ` vanishes on every solution (an inconsistency-style witness). -/
def combQ (n : ℕ) (A : List (List ℚ)) (y φ : List ℚ) : Bool :=
  (List.range n).all fun j => ((A.zip y).map fun (r, c) => c * r.getD j 0).sum == φ.getD j 0

/-! The kernel is certified by witnesses (rule 9c; P6's `kernel` builds nested closures, which is
exponential in the number of columns): a solution with `c₀ = 1`, and row combinations showing that
every solution has `c₁ = 0`, `e₂ = d₁ = 0` and `e₆ = c₀`. Unknowns:
`(c₀, c₁, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇)`. -/
def sol1 : List ℚ := [1, 0, 1, 0, 0, 1, 0, 0, 1, 0]
#guard solvesQ (rowsQ sys1) sol1
#guard combQ 10 (rowsQ sys1) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
#guard combQ 10 (rowsQ sys1) [0, 0, 0, 0, 0, 0, 0, 0, 0, -1] [0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
#guard combQ 10 (rowsQ sys1) [0, 0, 1, 0, 1, 0, 0, 0, 1, 0] [-1, 0, 0, 0, 0, 0, 0, 0, 1, 0]
-- negative controls: a wrong solution (`e₆ = 2`) and a wrong combination are rejected
#guard !solvesQ (rowsQ sys1) [1, 0, 1, 0, 0, 1, 0, 0, 2, 0]
#guard !combQ 10 (rowsQ sys1) [0, 0, 1, 0, 0, 0, 0, 0, 1, 0] [-1, 0, 0, 0, 0, 0, 0, 0, 1, 0]
-- and the recovered `v = x` solves the limited integration: `Dx = 1 = 1 − 0·(1/(x t₁))`
#guard withDx (polyDM ηlog (Q [x]) == Q [1])

/-! # Path test 2 (merge condition): `LimitedIntegrate(1/t₁², Dt₂)` over `ℚ(x)(t₁)`, `deg h = 1`

Find `v` and a constant `c` with `1/t₁² = Dv + c·(1/(x t₁))`. The honest answer is **no solution**:
`∫ 1/log² x = −x/log x + li(x)`. In parametric form, `g = (1/t₁², −1/(x t₁))` with `c₀ = 1`.
This exercises the stages that test 1 does not:
* the normal denominator with `deg h = 1` (`h = gcd(t₁², 2t₁/x) = t₁`, monic);
* **a genuine ParSPDE step** (`a = t₁`, `b = −1/x`, coprime);
* **divide-by-`g`** with `g = t₁` (`gcd(t₁, 0)`) and its constraint;
* **the invariant**: the homogeneous solution goes `t₁ ↦ 1`, ending at `a = 1`, `b = 0`;
* the Liouvillian round `n = 0`, with its level-below query answered by the level-0 pipeline
  ending in the **executed constant-field stage**;
* ConstantSystem, whose rows force `c₀ = c₁ = 0`. So `c₀ = 1` is impossible: no solution. -/

def g2 : List (RatFn k) := [mkk (Q [1]) (Q [0, 0, 1]), mkk (Q [-1 / x]) (Q [0, 1])]

/-! ### Normal denominator: `e = t₁²`, split `1·t₁²` (squarefree part `t₁`), `h = gcd(t₁², 2t₁/x) = t₁` -/
#guard withDx (Q [0, 0, 1] == (g2.getD 0 0).den * Q [1] && Q [0, 0, 1] == (g2.getD 1 0).den * Q [0, 1])
#guard withDx (splitCheck ηlog (Q [0, 0, 1]) 1 (Q [0, 0, 1]) (Q [0, 1]) (Q [0, 1]) 2 1 0 (Q [x]) 0)
-- `gcd(t₁², 2t₁/x) = t₁`: `t₁² = t₁·t₁`, `2t₁/x = t₁·(2/x)`, Bézout `0·t₁² + (x/2)·(2t₁/x) = t₁`; monic
#guard withDx (gcdCheck (Q [0, 0, 1]) (polyDM ηlog (Q [0, 0, 1])) (Q [0, 1]) (Q [0, 1]) (Q [2 / x]) 0
  (Q [x / 2]) && (Q [0, 1]).leadingCoeff == 1)
-- next problem: `a = h = t₁`, `b = −Dh = −1/x`, right sides `h²·g = (1, −t₁/x)`
#guard withDx (polyDM ηlog (Q [0, 1]) == Q [1 / x])
#guard withDx (let h2 := RatFn.ofPoly (Q [0, 0, 1])
  feq (h2 * g2.getD 0 0) (RatFn.ofPoly (Q [1])) && feq (h2 * g2.getD 1 0) (RatFn.ofPoly (Q [0, -1 / x])))

/-! ### Special part (primitive): `b = −1/x` is polynomial, so `k⟨t₁⟩ = k[t₁]` -/
#guard withDx ((RatFn.ofPoly (Q [-1 / x])).den == 1)

/-! ### LinearConstraints: the right sides are already polynomial (`d = 1`, remainders `0`) -/
#guard withDx (let (q, r) := linCons 1 [RatFn.ofPoly (Q [1]), RatFn.ofPoly (Q [0, -1 / x])] [1, 1]
  q == [Q [1], Q [0, -1 / x]] && r == [0, 0])

/-! ### Bound (Cor. 7.2.1): `μ = min(2, 1) = 1`, `N = deg h + max(0, 1 − 1) = 1` -/
#guard withDx (min (nuInf (g2.getD 0 0)) (nuInf (g2.getD 1 0)) == 1)

/-! ### ParSPDE step: `a = t₁`, `b = −1/x`, `gcd = 1` (Bézout `0·t₁ + (−x)·(−1/x) = 1`)
`q₁ = 1 = t₁·0 + b·(−x)`: `r₁ = −x`, `z₁ = 0`. `q₂ = −t₁/x = t₁·(−1/x) + b·0`: `r₂ = 0`,
`z₂ = −1/x`. The next problem is `(a, b + Da, z − Dr) = (t₁, 0, (1, −1/x))` with bound `0`. -/
#guard withDx (Q [0, 1] * 0 + Q [-1 / x] * Q [-x] == Q [1] &&
  Q [0, 1] * Q [-1 / x] + Q [-1 / x] * 0 == Q [0, -1 / x] && 0 * Q [0, 1] + Q [-x] * Q [-1 / x] == 1)
#guard withDx (Q [-1 / x] + polyDM ηlog (Q [0, 1]) == 0 &&
  0 - polyDM ηlog (Q [-x]) == Q [1] && Q [-1 / x] - polyDM ηlog 0 == Q [-1 / x])
-- the invariant: the homogeneous solution `t₁` is divided by `a = t₁`, giving `1`

/-! ### Divide-by-`g`: `g = gcd(t₁, 0) = t₁` (monic), giving `a = 1`, `b = 0`. The right sides divide
as `qᵢ = t₁·sᵢ + tᵢ`, with `s = (0, 0)` and `t = (1, −1/x)`, and the constraint `c₀·1 + c₁·(−1/x) = 0`. -/
#guard withDx (gcdCheck (Q [0, 1]) 0 (Q [0, 1]) 1 0 1 0 && (Q [0, 1]).leadingCoeff == 1)
#guard withDx ((Q [1]) / (Q [0, 1]) == 0 && (Q [1]) % (Q [0, 1]) == Q [1] &&
  (Q [-1 / x]) / (Q [0, 1]) == 0 && (Q [-1 / x]) % (Q [0, 1]) == Q [-1 / x])

/-! ### The invariant holds: `a = 1`, `b = 0` (as `invariant_chain` proves) -/

/-! ### Liouvillian rounds at level 1 (`n = 0`), right sides `s = (0, 0)`: the single query `(0, 0)`
over `ℚ(x)`, answered by the level-0 pipeline -/
section Level0b
local instance : Differential ℚ := ⟨zeroDer⟩
-- level 0 for `y′ = c₀·0 + c₁·0`: `e = 1`, `h = 1`, `d = 1`, no rows; there is no nonzero `gᵢ`, so
-- any `μ` bounds `ν∞`; with `μ = 1`, `N = 0`. The level-0 rounds (`n = 0`), **executed**, end in the
-- proved constant-field answer
def run0b : Option (LSx ℚ) := runX (1 : ℚ) (cfOracle 0) 1 (initX [0, 0])
#guard match run0b with
  | some S => S.P == [0, 0, P [1]] && S.rows == [[0, 0, 0]] && S.Q.all (· == 0)
  | none => false
def run0bS : LSx ℚ := run0b.getD ⟨[], [], []⟩
end Level0b
def ans0bf : List k := run0bS.P.map liftP
def ans0bA : List (List k) := (outRows 2 run0bS).map (fun r : List ℚ => r.map liftQ)
#guard withDx (solveCheck 2 3 3 0 ![0, 0] (vec 3 ans0bf) (mat 3 5 ans0bA))
def oracle2 (g : List k) : Option (LAns k) := withDx
  (if g == [0, 0] then
    (if solveCheck 2 3 3 0 (vec 2 g) (vec 3 ans0bf) (mat 3 5 ans0bA) then some (ans0bf, ans0bA)
      else none)
  else none)
-- the level-1 round, **executed**
def run2 : Option (LSx k) := runX (1 / x) oracle2 1 (initX [0, 0])
#guard withDx (match run2 with
  | some S => S.P == [0, 0, 0, 0, Q [1]] && S.Q.all (· == 0) && S.rows.length == 3
  | none => false)
def run2S : LSx k := run2.getD ⟨[], [], []⟩

/-! ### ConstantSystem: the divide-by-`g` row `c₀ − c₁/x = 0` with the output rows, on
`(c₀, c₁ ; e₀ … e₄)`. Its kernel forces `c₀ = c₁ = 0`, so `c₀ = 1` is impossible: **no solution**,
as expected. -/
def sys2 : List (Eqn k 7) :=
  withDx (constantSystem (eqns 7 [[1, -1 / x, 0, 0, 0, 0, 0]])) ++ eqns 7 (outRows 2 run2S)
#guard withDx (allConstQ sys2)
-- every solution has `c₁ = 0` (row 0) and `c₀ = 0` (row 1), so `c₀ = 1` is impossible.
-- Unknowns `(c₀, c₁, e₀, e₁, e₂, e₃, e₄)`.
#guard combQ 7 (rowsQ sys2) [0, 1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0]
#guard combQ 7 (rowsQ sys2) [1, 0, 0, 0, 0, 0, 0] [0, 1, 0, 0, 0, 0, 0]
-- control: the output rows alone allow `c₀ = 1` (the divide-by-`g` row is what decides)
#guard withDx (allConstQ (eqns 7 (outRows 2 run2S) : List (Eqn k 7)))
#guard solvesQ (rowsQ (eqns 7 (outRows 2 run2S) : List (Eqn k 7))) [1, 0, 1, 0, 1, 0, 0]
#guard !solvesQ (rowsQ sys2) [1, 0, 1, 0, 1, 0, 0]

end Risch.P9E2E
