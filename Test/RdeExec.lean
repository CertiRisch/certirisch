import Risch

/-!
# P8 tests: the RDE stages (ADR 0005, P8)

Executable versions (compiled code, on `Poly`/`RatFn`) of the stage checks in `Risch/Rde/`, used
here as a test harness. Their agreement lemmas with the spec-level stages are P10 work, where the
executable pipeline is assembled. They are run on:
* `k = ℚ` (zero derivation), `t = x` (`η = 1`), i.e. `ℚ(x)`;
* `k = ℚ(x)` (`d/dx`), `t = log x` (`η = 1/x`).

Each `#guard` is a permanent test once the stages exist.
-/

namespace Risch.RdeTest

open Risch CompPoly CPolynomial Risch.Poly
open scoped Differential

section Checks

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- `r(z₀) = res_t(d, a − z₀·Dd)`. -/
def rtValue (η a d : Poly K) (z₀ : K) : K :=
  resultantMN d (a - CPolynomial.C z₀ * polyDM η d) d.natDegree
    (max a.natDegree (polyDM η d).natDegree)

/-- `r = res_t(d, a − z·Dd)` by interpolation through `z = 0, …, deg d`; **computed**. -/
def rtRes (η a d : Poly K) : Poly K :=
  CLagrange.interpolate (Finset.range (d.natDegree + 1)) (fun i : ℕ => (i : K))
    (fun i : ℕ => rtValue η a d (i : K))

structure GcdE (K : Type*) [Field K] [DecidableEq K] where
  g : Poly K
  qa : Poly K
  qb : Poly K
  s : Poly K
  t : Poly K

def GcdE.check (a b : Poly K) (e : GcdE K) : Bool :=
  a == e.g * e.qa && b == e.g * e.qb && e.s * a + e.t * b == e.g

structure SplitE (K : Type*) [Field K] [DecidableEq K] where
  ds : Poly K
  dn : Poly K
  s : Poly K
  qs : Poly K
  N : ℕ
  qn : Poly K
  u : Poly K
  v : Poly K
  w : Poly K

def SplitE.check (η d : Poly K) (e : SplitE K) : Bool :=
  d == e.ds * e.dn && e.dn == e.s * e.qs && e.s ^ e.N == e.dn * e.qn &&
    e.u * e.s + e.v * polyDM η e.s == 1 && polyDM η e.ds == e.ds * e.w && e.ds != 0

/-- Cauchy's bound for the roots of `r ∈ ℚ[z]`. -/
def cauchyB (r : Poly ℚ) : ℕ :=
  ⌈((List.range r.natDegree).map fun i => |r.coeff i / r.leadingCoeff|).sum⌉₊ + 1

/-- The decidable positive-integer-root exclusion over `ℚ` (L-2). -/
def noPosIntRootQ (r : Poly ℚ) : Bool :=
  r != 0 && (List.range (cauchyB r)).all fun i => CPolynomial.eval ((i + 1 : ℕ) : ℚ) r != 0

def mapQ [CharZero K] (r₀ : Poly ℚ) : Poly K :=
  CPolynomial.ofArray (Array.map (β := K) (fun c : ℚ => ((c : ℚ) : K)) (r₀.val : Array ℚ))

/-- `κ_D`: the coefficientwise derivative. -/
def kappa (p : Poly K) : Poly K := CPolynomial.ofArray (p.val.map (·′))

structure NoPosE (K : Type*) [Field K] [DecidableEq K] where
  r₀ : Poly ℚ
  A : Poly K
  B : Poly K

def NoPosE.check [CharZero K] (r : Poly K) (e : NoPosE K) : Bool :=
  mapQ e.r₀ == e.A * r + e.B * kappa r && noPosIntRootQ e.r₀

/-- `num, den` coprime (Bézout `s·num + t·den = 1`): the representation is reduced. The checks read
`den` as given (`RatFn` equality is representational), so an unreduced input is a forgery class
(rule 9b). -/
structure CopE (K : Type*) [Field K] [DecidableEq K] where
  s : Poly K
  t : Poly K

def CopE.check (f : RatFn K) (e : CopE K) : Bool := e.s * f.num + e.t * f.den == 1

structure WeakNormE (K : Type*) [Field K] [DecidableEq K] where
  cf : CopE K
  sp : SplitE K
  g1 : GcdE K
  g2 : GcdE K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdE K
  np : NoPosE K

/-- The conjuncts of the weak-normality check; `d₁ = g2.qa` and `r` are computed. -/
def weakNormParts [CharZero K] (η : Poly K) (f : RatFn K) (e : WeakNormE K) : List Bool :=
  let d₁ := e.g2.qa
  let r := rtRes η e.a d₁
  [ e.sp.check η f.den,                                   -- 0 splitting of den f
    e.g1.check e.sp.dn (polyDM η e.sp.dn),                -- 1 g₁ = gcd(d_n, D d_n)
    e.g2.check e.g1.qa e.g1.g,                            -- 2 g₂ = gcd(d*, g₁); d₁ = d*/g₂
    f.den == d₁ * e.c,                                    -- 3 den f = d₁·c
    f.num == e.a * e.c + e.b * d₁,                        -- 4 f = a/d₁ + b/c
    e.rs.check r (CPolynomial.derivative r),              -- 5 squarefree part of r
    e.np.check e.rs.qa,                                   -- 6 no positive integer root
    e.cf.check f ]                                        -- 7 reduced representation

def weakNormCheck [CharZero K] (η : Poly K) (f : RatFn K) (e : WeakNormE K) : Bool :=
  (weakNormParts η f e).all id

structure NormDenE (K : Type*) [Field K] [DecidableEq K] where
  cf : CopE K
  cg : CopE K
  sd : SplitE K
  se : SplitE K
  c₀ : GcdE K
  c₁ : GcdE K
  c₂ : GcdE K
  h : Poly K

inductive Out (P : Type*) where
  | next (p : P)
  | no
  | reject
deriving Repr

/-- RdeNormalDenominator (p.185) in witness-passing form; the next problem `(a, b, c)` and the
"no" test are **computed**. -/
def normDenStage (η : Poly K) (f g : RatFn K) (e : NormDenE K) :
    Out (Poly K × RatFn K × RatFn K) :=
  let ok := e.cf.check f && e.cg.check g && e.sd.check η f.den && e.se.check η g.den && e.c₀.check e.sd.dn e.se.dn &&
    e.c₁.check e.se.dn (polyDM η e.se.dn) && e.c₂.check e.c₀.g (polyDM η e.c₀.g) &&
    e.c₁.g == e.h * e.c₂.g
  if !ok then .reject
  else if (e.sd.dn * e.h ^ 2) % e.se.dn != 0 then .no
  else .next (e.sd.dn * e.h, RatFn.ofPoly (e.sd.dn * e.h) * f - RatFn.ofPoly (e.sd.dn * polyDM η e.h),
    RatFn.ofPoly (e.sd.dn * e.h ^ 2) * g)


/-- RdeBoundDegreeBase (p.199) over `ℚ`, with `deg 0 = −∞` (see `Draft.boundBase`). -/
def boundBaseE (a b c : Poly ℚ) : ℤ :=
  let da : ℤ := a.natDegree
  let db : ℤ := b.natDegree
  let dc : ℤ := c.natDegree
  let n := max 0 (dc - (if b == 0 then da - 1 else max db (da - 1)))
  let m := -b.leadingCoeff / a.leadingCoeff
  if b != 0 && db == da - 1 && m.den == 1 then max n (max m.num (dc - db)) else n

/-- The `natDegree 0 = 0` reading, kept as a negative control. -/
def boundBaseNaive (a b c : Poly ℚ) : ℤ :=
  max 0 ((c.natDegree : ℤ) - max (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1))

structure SpdeE (K : Type*) [Field K] [DecidableEq K] where
  g : GcdE K
  qc : Poly K
  r : Poly K
  z : Poly K

/-- One SPDE step (Thm 6.4.1, p.202): `no` when `g ∤ c` (remainder computed); otherwise the next
problem `(a/g, b/g + D(a/g), z − Dr, n − deg(a/g))`. -/
def spdeStep (η a b c : Poly K) (n : ℤ) (e : SpdeE K) : Out (Poly K × Poly K × Poly K × ℤ) :=
  if a == 0 then .reject                       -- Bronstein's `a ≠ 0` (p.202; review 2, H-1)
  else if !(e.g.check a b) then .reject
  else if c % e.g.g != 0 then .no
  else if !(c == e.g.g * e.qc && e.qc == e.g.qa * e.z + e.g.qb * e.r &&
      (e.r == 0 || decide (e.r.natDegree < e.g.qa.natDegree))) then .reject
  else .next (e.g.qa, e.g.qb + polyDM η e.g.qa, e.z - polyDM η e.r, n - e.g.qa.natDegree)

/-- PolyRischDENoCancel1 (p.208), `D = d/dt` or `deg b > max(0, δ − 1)`, `b ≠ 0`: leading terms
only, all computed. `none` is "no solution of degree `≤ n`". The fuel is `deg c + 2`; each round
lowers `deg c`. -/
def noCancel1E (η b c : Poly K) (n : ℤ) : Option (Poly K) :=
  go (c.natDegree + 2) 0 c n
where
  go : ℕ → Poly K → Poly K → ℤ → Option (Poly K)
    | 0, _, _, _ => none
    | fuel + 1, q, c, n =>
      if c == 0 then some q
      else
        let m : ℤ := (c.natDegree : ℤ) - b.natDegree
        if n < 0 || m < 0 || m > n then none
        else
          let p := CPolynomial.C (c.leadingCoeff / b.leadingCoeff) * CPolynomial.X ^ m.toNat
          go fuel (q + p) (c - polyDM η p - b * p) (m - 1)

/-- The special part, primitive case (review 2, L-1): the polynomial `b, c` are **computed** by
exact division by a constant denominator; any other denominator rejects. -/
def specialPrimStage (b c : RatFn K) : Out (Poly K × Poly K) :=
  if b.den.natDegree == 0 && c.den.natDegree == 0 then
    .next (CPolynomial.C (b.den.leadingCoeff)⁻¹ * b.num, CPolynomial.C (c.den.leadingCoeff)⁻¹ * c.num)
  else .reject


/-- **Bronstein's PolyRischDENoCancel2, transcribed faithfully from p.209** (a test oracle, not the
formalized stage). `deg 0 = −∞` is `none`, and `λ = lc(Dt)`. Outputs: `.no`, `.sol q`, or
`.handBack h b₀ c₀`. The fuel bounds the loop; the bound `n` drops each round. -/
inductive BOut (K : Type*) [Field K] [DecidableEq K] where
  | no
  | sol (q : Poly K)
  | handBack (h : Poly K) (b₀ c₀ : K)

def degO (p : Poly K) : Option ℕ := if p == 0 then none else some p.natDegree

def bronsteinNoCancel2 (η b c : Poly K) (n : ℤ) : BOut K :=
  go (n.toNat + 2) 0 c n
where
  go : ℕ → Poly K → Poly K → ℤ → BOut K
    | 0, _, _, _ => .no
    | fuel + 1, q, c, n =>
      if c == 0 then .sol q
      else
        let δ : ℤ := η.natDegree
        let m : ℤ := if n == 0 then 0 else (c.natDegree : ℤ) - δ + 1
        if n < 0 || m < 0 || m > n then .no
        else if 0 < m then
          let p := CPolynomial.C (c.leadingCoeff / ((m : K) * η.leadingCoeff)) * CPolynomial.X ^ m.toNat
          go fuel (q + p) (c - polyDM η p - b * p) (m - 1)
        else
          if degO b != degO c then .no
          else if degO b == some 0 then .handBack q (b.coeff 0) (c.coeff 0)
          else
            let p := CPolynomial.C (c.leadingCoeff / b.leadingCoeff)
            go fuel (q + p) (c - polyDM η p - b * p) (m - 1)

def BOut.isNo : BOut K → Bool
  | .no => true
  | _ => false

/-- `x ≡ y` as fractions (cross-multiplication). -/
def feq (x y : RatFn K) : Bool := x.num * y.den == y.num * x.den

end Checks

/-! ## `k = ℚ`, `t = x` -/

/-- The zero derivation on `ℚ` (computable; the scoped `Risch.instDifferentialRat` is not). -/
def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

section Q

/-- Local to this test section: `ℚ` with the zero derivation. -/
local instance : Differential ℚ := ⟨zeroDer⟩

def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩
def η1 : Poly ℚ := P [1]

/-- **N3 (review H-2), permanent**: `f = 1 + 1/x` has residue `1` at `x`, so it is not weakly
normalized. With the computed `d₁ = x` and `r = 1 − z` (root `1`), the check fails only at
conjunct 6. -/
def n3 : WeakNormE ℚ :=
  ⟨⟨1, -1⟩, ⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩, ⟨1, P [0, 1], 1, 0, 1⟩, ⟨1, P [0, 1], 1, 0, 1⟩,
    1, 1, 1, ⟨1, rtRes η1 1 (P [0, 1]), -1, 0, -1⟩, ⟨rtRes η1 1 (P [0, 1]), 1, 0⟩⟩
#guard weakNormParts η1 (mk (P [1, 1]) (P [0, 1])) n3 == [true, true, true, true, true, true, false, true]
-- N3 forgery: claim `d₁ = 1` via `g₂ = x` (`gcd(x, 1) = x`): conjunct 2 fails
#guard !weakNormCheck η1 (mk (P [1, 1]) (P [0, 1]))
  { n3 with g2 := ⟨P [0, 1], 1, 0, 0, 1⟩, a := P [1, 1], b := 0 }
-- N3, the reviewer's form: `d₁ = 1` through a wrong split (`d_n = 1`): conjunct 0 fails
#guard !weakNormCheck η1 (mk (P [1, 1]) (P [0, 1]))
  { n3 with sp := ⟨P [0, 1], 1, 1, 1, 1, 1, 1, 0, 0⟩ }

/-- Positive control: after WeakNormalizer (`q = x`), `f̃ = f − q′/q = 1` passes. -/
def triv (num : Poly ℚ) : WeakNormE ℚ :=
  ⟨⟨0, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩, ⟨1, 1, 0, 1, 0⟩, ⟨1, 1, 1, 1, 0⟩, 1, 0, num,
    ⟨1, rtRes η1 0 1, 0, 1, 0⟩, ⟨P [1], 1, 0⟩⟩
#guard weakNormCheck η1 (mk (P [1]) (P [1])) (triv 1)
-- and `f = −1/x` (residue `−1`) passes: `r = −1 − z`, no positive root
def negx : WeakNormE ℚ :=
  ⟨⟨-1, 0⟩, ⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩, ⟨1, P [0, 1], 1, 0, 1⟩, ⟨1, P [0, 1], 1, 0, 1⟩,
    1, -1, 0, ⟨1, rtRes η1 (-1) (P [0, 1]), -1, 0, -1⟩, ⟨rtRes η1 (-1) (P [0, 1]), 1, 0⟩⟩
#guard weakNormCheck η1 (mk (P [-1]) (P [0, 1])) negx

/-- **`∫ −1/x²`, must not reject (review H-3)**: `Dy + 0·y = −1/x²`. The splitting of `x²`
(`d_n = x²`, squarefree part `x`) is accepted (the replaced test said "rejects `t²`"). Then
`h = x ≠ 1`, `x² ∣ 1·x²`, and the next problem is `x·Dq − q = −1`, solved by `q = 1 = y·h`. -/
def ndX2 : NormDenE ℚ :=
  ⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩,                          -- den f = 1
    ⟨1, P [0, 0, 1], P [0, 1], P [0, 1], 2, 1, 0, 1, 0⟩,   -- den g = x² = 1·x², s = x
    ⟨1, 1, P [0, 0, 1], 1, 0⟩,                             -- gcd(1, x²) = 1
    ⟨P [0, 1], P [0, 1], 2, 0, P [1 / 2]⟩,                 -- gcd(x², 2x) = x
    ⟨1, 1, 0, 1, 0⟩,                                       -- gcd(1, 0) = 1
    P [0, 1]⟩                                              -- h = x
#guard (ndX2.se.check η1 (P [0, 0, 1]))                    -- accepts t²
#guard match normDenStage η1 (mk 0 1) (mk (P [-1]) (P [0, 0, 1])) ndX2 with
  | .next (a, b, c) => a == P [0, 1] && feq b (mk (P [-1]) 1) && feq c (mk (P [-1]) 1) &&
      -- q = 1 solves a·Dq + b·q = c
      feq (RatFn.ofPoly (a * polyDM η1 1) + b * RatFn.ofPoly 1) c
  | _ => false
-- forgeries: `h = 1` (conjunct `c₁ = h·c₂` fails), and `gcd(x², 2x) = 1` (Bézout fails): reject
#guard match normDenStage η1 (mk 0 1) (mk (P [-1]) (P [0, 0, 1])) { ndX2 with h := 1 } with
  | .reject => true | _ => false
#guard match normDenStage η1 (mk 0 1) (mk (P [-1]) (P [0, 0, 1]))
    { ndX2 with c₁ := ⟨1, P [0, 0, 1], P [0, 2], 0, 0⟩, h := 1 } with
  | .reject => true | _ => false
-- honest "no": `Dy = 1/x` (e_n = x, d_n = 1, h = gcd(x, 1)/1 = 1, x ∤ 1)
#guard match normDenStage η1 (mk 0 1) (mk 1 (P [0, 1]))
    ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩, ⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩,
      ⟨1, 1, P [0, 1], 1, 0⟩, ⟨1, P [0, 1], 1, 0, 1⟩, ⟨1, 1, 0, 1, 0⟩, 1⟩ with
  | .no => true | _ => false

/-! The decidable root check (L-2). -/
#guard !noPosIntRootQ (P [1, -1])        -- 1 − z: root 1
#guard noPosIntRootQ (P [1, 1])          -- 1 + z
#guard !noPosIntRootQ (P [-6, 1])        -- z − 6: root 6 (inside the bound)
#guard noPosIntRootQ (P [1, 0, 2])       -- 1 + 2z²
#guard !noPosIntRootQ 0                  -- zero data rejected


/-! Repeated factors in `den f` (checklist item 2): `d₁` is the simple part only. -/
-- `f = 1/x²`: `g₁ = gcd(x², 2x) = x`, `d* = x`, `g₂ = gcd(x, x) = x`, so `d₁ = 1`: no simple pole
def dbl : WeakNormE ℚ :=
  ⟨⟨1, 0⟩, ⟨1, P [0, 0, 1], P [0, 1], P [0, 1], 2, 1, 0, 1, 0⟩, ⟨P [0, 1], P [0, 1], 2, 0, P [1 / 2]⟩,
    ⟨P [0, 1], 1, 1, 0, 1⟩, P [0, 0, 1], 0, 1, ⟨1, rtRes η1 0 1, 0, 1, 0⟩, ⟨P [1], 1, 0⟩⟩
#guard weakNormCheck η1 (mk (P [1]) (P [0, 0, 1])) dbl
-- `f = 1/(x²(x+1))` (`= −1/x + 1/x² + 1/(x+1)`): `d₁ = x + 1`, residue `1` there, so rejected at 6
def mix : WeakNormE ℚ :=
  let r := rtRes η1 1 (P [1, 1])
  ⟨⟨1, 0⟩, ⟨1, P [0, 0, 1, 1], P [0, 1, 1], P [0, 1], 2, P [1, 1], P [-4], P [1, 2], 0⟩,
    ⟨P [0, 1], P [0, 1, 1], P [2, 3], P [-9 / 2], P [1 / 2, 3 / 2]⟩,
    ⟨P [0, 1], P [1, 1], 1, 0, 1⟩,
    P [0, 0, 1], 1, P [1, -1], ⟨1, r, -1, 0, -1⟩, ⟨P [1, -1], 1, 0⟩⟩
#guard weakNormParts η1 (mk (P [1]) (P [0, 0, 1, 1])) mix ==
  [true, true, true, true, true, true, false, true]

/-! Base-case bound, degenerate `b = 0` (checklist item 2) and honest controls. -/
#guard boundBaseE (P [1]) 0 (P [1]) == 1          -- q′ = 1: q = t, bound 1
#guard boundBaseNaive (P [1]) 0 (P [1]) == 0      -- the naive reading under-bounds (control)
#guard boundBaseE (P [1]) (P [0, -2]) (P [1]) == 0 -- the Gaussian q′ − 2t·q = 1: bound 0 (Ex. 6.3.2)
#guard boundBaseE (P [0, 1]) (P [-3]) (P [0, 0, 0, 1]) == 3 -- t·q′ − 3q = t³: the cancellation case, m = −lc b/lc a = 3

/-! SPDE step: honest input not rejected, and the "no" exit. -/
-- the `−1/x²` next problem `x·Dq − q = −1`: `gcd(x, −1) = 1`, `−1 = x·0 + (−1)·1` (`r = 1`);
-- next `(x, 0, 0, n − 1)`, solved by `h = 0`, so `q = x·0 + 1 = 1`
#guard match spdeStep η1 (P [0, 1]) (P [-1]) (P [-1]) 0 ⟨⟨1, P [0, 1], P [-1], 0, -1⟩, -1, 1, 0⟩ with
  | .next (a, b, c, n) => a == P [0, 1] && b == 0 && c == 0 && n == -1
  | _ => false
-- `x²·Dq + x·q = 1`: `gcd(x², x) = x ∤ 1`, so "no" (honest: no polynomial solution)
#guard match spdeStep η1 (P [0, 0, 1]) (P [0, 1]) 1 5 ⟨⟨P [0, 1], P [0, 1], 1, 0, 1⟩, 0, 0, 0⟩ with
  | .no => true | _ => false
-- forgery: claim `gcd(x², x) = 1` to avoid "no": Bézout fails, so reject
#guard match spdeStep η1 (P [0, 0, 1]) (P [0, 1]) 1 5 ⟨⟨1, P [0, 0, 1], P [0, 1], 0, 0⟩, 1, 0, 0⟩ with
  | .reject => true | _ => false

/-! Zero derivation on `k[t]` (`η = 0`, `t` constant; checklist item 2): `t` is special, not normal. -/
#guard !((⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩ : SplitE ℚ).check 0 (P [0, 1]))  -- d_n = t: Bézout fails
#guard ((⟨P [0, 1], 1, 1, 1, 1, 1, 1, 0, 0⟩ : SplitE ℚ).check 0 (P [0, 1]))           -- d_s = t: accepted


/-! Non-canonical encodings (rule 9b): an unreduced `RatFn`. -/
-- `f = x/x²` (`= 1/x`, residue 1): with `den = x²` every other conjunct passes; only 7 rejects
def unred : WeakNormE ℚ :=
  ⟨⟨0, 0⟩, ⟨1, P [0, 0, 1], P [0, 1], P [0, 1], 2, 1, 0, 1, 0⟩, ⟨P [0, 1], P [0, 1], 2, 0, P [1 / 2]⟩,
    ⟨P [0, 1], 1, 1, 0, 1⟩, P [0, 0, 1], 0, P [0, 1], ⟨1, rtRes η1 0 1, 0, 1, 0⟩, ⟨P [1], 1, 0⟩⟩
#guard weakNormParts η1 (mk (P [0, 1]) (P [0, 0, 1])) unred ==
  [true, true, true, true, true, true, true, false]
-- `g = (x+1)/(x²(x+1))` (`= 1/x²`, solvable by `y = −1/x`): read as given, `e_n = x²(x+1)` and
-- `h = x`, so `e_n ∤ h²` would give a false "no"; the coprimality conjunct rejects instead
def ndUnred (cg : CopE ℚ) : NormDenE ℚ :=
  ⟨⟨0, 1⟩, cg, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩,
    ⟨1, P [0, 0, 1, 1], P [0, 1, 1], P [0, 1], 2, P [1, 1], P [-4], P [1, 2], 0⟩,
    ⟨1, 1, P [0, 0, 1, 1], 1, 0⟩, ⟨P [0, 1], P [0, 1, 1], P [2, 3], P [-9 / 2], P [1 / 2, 3 / 2]⟩,
    ⟨1, 1, 0, 1, 0⟩, P [0, 1]⟩
#guard match normDenStage η1 (mk 0 1) (mk (P [1, 1]) (P [0, 0, 1, 1])) (ndUnred ⟨0, 0⟩) with
  | .reject => true | _ => false
-- control: the false "no" the conjunct prevents (`x²(x+1) ∤ x²`)
#guard (P [0, 0, 1]) % (P [0, 0, 1, 1]) != 0


/-! Review 2, permanent: S1 (`a = 0` rejected) and S2 (the bounded next problem). -/
-- S1: `a = b = c = 0`, `g = ⟨0, x, 0, 0, 0⟩`, `qc = x`, `r = 0`, `z = 1`: v2 returned `next (x, 1, 1, −1)`
#guard match spdeStep η1 0 0 0 0 ⟨⟨0, P [0, 1], 0, 0, 0⟩, P [0, 1], 0, 1⟩ with
  | .reject => true | _ => false
-- S2: `x²·Dq + q = x² + x`, `n = 0`: next `(x², 1 + 2x, 0, −2)`, solved by `h = 0`; the recovered
-- `q = x²·0 + x = x` solves the original but has degree `1 > n` (so only `⇒` holds at the bound)
#guard match spdeStep η1 (P [0, 0, 1]) 1 (P [0, 1, 1]) 0 ⟨⟨1, P [0, 0, 1], 1, 0, 1⟩, P [0, 1, 1], P [0, 1], 1⟩ with
  | .next (a, b, c, n) => a == P [0, 0, 1] && b == P [1, 2] && c == 0 && n == -2 &&
      (P [0, 0, 1] * polyDM η1 (P [0, 1]) + 1 * P [0, 1] == P [0, 1, 1])
  | _ => false

/-! No cancellation (review 2, M-1): the `D = d/dt` domain, and honest controls. -/
-- `q′ + q = x` (from `∫ x·eˣ`; `b = 1`, degree 0, `D = d/dt`): `q = x − 1`
#guard noCancel1E η1 1 (P [0, 1]) 1 == some (P [-1, 1])
-- at bound 0 the honest answer is "no" (the only solution has degree 1)
#guard noCancel1E η1 1 (P [0, 1]) 0 == none
-- `Dq + t·q = t² + 1` (`b = t`): `q = t` (the P8.7 control, now executable)
#guard noCancel1E η1 (P [0, 1]) (P [1, 0, 1]) 3 == some (P [0, 1])

/-! The special part, primitive case (review 2, L-1). -/
#guard match specialPrimStage (mk (P [2, 4]) (P [2])) (mk (P [1]) (P [3])) with
  | .next (b, c) => b == P [1, 2] && c == P [1 / 3] | _ => false
#guard match specialPrimStage (mk (P [1]) (P [0, 1])) (mk (P [1]) 1) with
  | .reject => true | _ => false

/-! ## Chaining two bounded stages (lead, 2026-11-02)

`x²·Dq + q = 3x⁴ + x³ + 1`, bound 3; its solution is `q = x³ + 1`. Two SPDE steps:
1. `(x², 1, c, 3)`: `r = 1`, `z = 3x² + x`, giving `(x², 1 + 2x, 3x² + x, 1)`;
2. `gcd(x², 1 + 2x) = 1` (Bézout `4·x² + (1 − 2x)(1 + 2x) = 1`), `r′ = x`, `z′ = 1`, giving
   `(x², 1 + 4x, 0, −1)`.

`h = 0` solves the last problem. Recovery gives `h′ = x²·0 + x = x`, then `q = x²·x + 1`. -/
#guard match spdeStep η1 (P [0, 0, 1]) 1 (P [1, 0, 0, 1, 3]) 3
    ⟨⟨1, P [0, 0, 1], 1, 0, 1⟩, P [1, 0, 0, 1, 3], 1, P [0, 1, 3]⟩ with
  | .next (a, b, c, n) =>
    a == P [0, 0, 1] && b == P [1, 2] && c == P [0, 1, 3] && n == 1 &&
    (match spdeStep η1 a b c n ⟨⟨1, P [0, 0, 1], P [1, 2], P [4], P [1, -2]⟩, P [0, 1, 3], P [0, 1], 1⟩ with
      | .next (a', b', c', n') =>
        a' == P [0, 0, 1] && b' == P [1, 4] && c' == 0 && n' == -1 &&
        -- recovery along the chain: `h = 0 ↦ h′ = x ↦ q = x³ + 1`, which solves the original
        (let h' := P [0, 0, 1] * 0 + P [0, 1]
         let q := P [0, 0, 1] * h' + 1
         q == P [1, 0, 0, 1] && P [0, 0, 1] * polyDM η1 q + 1 * q == P [1, 0, 0, 1, 3])
      | _ => false)
  | _ => false

/-! ## NoCancel2 corner 2 (paper-notes; pending independent check), over `k = ℚ`

`Dt = t³` (`δ = 3`), `b = t` (`deg b = 1 < δ − 1`), `c = t`, bound `n = 5`. The pseudo-code
computes `m = deg c − δ + 1 = −1 < 0` and answers "no", yet `q = 1` is a solution
(`D1 + t·1 = t`). -/
-- faithfulness control: Bronstein's Example 6.5.2 (p.209), `D = d/dt`, `b = 0`,
-- `c = t/2 − 1/4`, gives `h = t²/4 − t/4`
#guard match bronsteinNoCancel2 η1 0 (P [-1 / 4, 1 / 2]) 10 with
  | .sol q => q == P [0, -1 / 4, 1 / 4] | _ => false
#guard (bronsteinNoCancel2 (P [0, 0, 0, 1]) (P [0, 1]) (P [0, 1]) 5).isNo
#guard polyDM (P [0, 0, 0, 1]) 1 + P [0, 1] * 1 == P [0, 1]

end Q

/-! ## `k = ℚ(x)`, `t = log x` -/

section LogX

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body

def x : k := Frac.X
def Q (l : List k) : Poly k := CPolynomial.ofArray l.toArray
def mkk (a b : Poly k) : RatFn k := if h : b = 0 then 0 else ⟨a, b, h⟩
def ηlog : Poly k := Q [1 / x]

/-- **The review's M-1 example, must not reject**: `f = (2t − 3)/((t − 1)(t − 2))` over
`ℚ(x)(log x)`. Both residues are `x`, so `r = −(1 − z/x)²`. Its squarefree part `−1 + z/x`
admits `r₀ = 1 = (−1)·(−1 + z/x) + (−x)·κ(−1 + z/x)`. -/
def m1 : WeakNormE k :=
  let d := Q [2, -3, 1]
  ⟨⟨Q [-3, 2], Q [-4]⟩, ⟨1, d, d, 1, 1, 1, Q [-4], Q [-3 * x, 2 * x], 0⟩, ⟨1, d, Q [-3 / x, 2 / x], Q [-4], Q [-3 * x, 2 * x]⟩,
    ⟨1, d, 1, 0, 1⟩, 1, Q [-3, 2], 0,
    ⟨Q [1, -1 / x], Q [-1, 1 / x], Q [2 / x], 0, Q [x / 2]⟩, ⟨P [1], Q [-1], Q [-x]⟩⟩
#guard withDx (weakNormParts ηlog (mkk (Q [-3, 2]) (Q [2, -3, 1])) m1) ==
  List.replicate 8 true
-- the squarefree step is needed: the same `(A, B)` on `r` itself fails conjunct 6
#guard withDx (!(m1.np.check (rtRes ηlog (Q [-3, 2]) (Q [2, -3, 1]))))

/-! ## NoCancel2 corner 1 (paper-notes; pending independent check), over `k = ℚ(x)`

`Dt = t²` (`δ = 2`), `b = 0`, `c = 1`, bound `n = 0`. The pseudo-code reaches `m = 0`, finds
`deg b = −∞ ≠ deg c = 0` and answers "no", yet `q = x ∈ k` is a solution (`Dx = 1`). -/
#guard withDx ((bronsteinNoCancel2 (Q [0, 0, 1]) 0 1 0).isNo)
#guard withDx (polyDM (Q [0, 0, 1]) (Q [x]) + 0 * Q [x] == 1)

end LogX

end Risch.RdeTest
