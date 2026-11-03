import Risch

/-!
# P10b: the real S14′ check (`checkTowerIntegral`, `rootSumOk`, `contrib`) on `Lvl 0` and `Lvl 1`

Ported from the pre-sign-off draft (`~/scratch/p10b/S14.lean`, P10.11/P10.14) onto the real
definitions: honest certificates, negative controls, the degenerate log terms, the L-3 forgeries
(rule 9b), L-4's vacuous terms with `producerShape`, and the M-1 root sum at level 1.

The "control" lines use `rootOkWithout`, a test-local copy of `rootOkG` with one check switched
off: they show that each check is what rejects its forgery.
-/

namespace Risch.Test.P10bS14

open Risch Risch.Run CompPoly CPolynomial Risch.Poly
open scoped Differential

abbrev k := Lvl 0
def T0 : Tower 0 := Tower.base
def x : k := Lvl.x 0
def PQ (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def PK (l : List k) : Poly k := CPolynomial.ofArray l.toArray

def cert (v : k) (logs : List (ℚ × k)) (roots : List (RootSumX 0)) (f : k) :
    TowerIntegralCert T0 f := ⟨v, logs, roots⟩
def chk (f v : k) (logs : List (ℚ × k)) (roots : List (RootSumX 0)) : Bool :=
  checkTowerIntegral T0 f (cert v logs roots f)

/-- `rootOkG` with one check switched off (test-local; for the controls only). -/
def rootOkWithout (useR0 useDeg useSq : Bool) (rs : RootSumX 0) : Bool :=
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  decide (rs.R ≠ 0) && (!useDeg || decide (1 ≤ rs.R.natDegree)) &&
  (!useR0 || decide (rs.R.eval 0 ≠ 0)) &&
  (!useSq || decide (rs.u * rs.R + rs.v * CPolynomial.derivative rs.R = 1)) &&
  decide (rs.B ≠ 0) && decide (rs.e ≠ 0) &&
  decide (rs.g = 0 ∨ rs.g.natDegree < rs.R.natDegree) &&
  decide (rs.S * rs.A - CPolynomial.C rs.B = toK _ rs.R * rs.Q) &&
  decide (CPolynomial.C ((rs.e : ℚ) : k) * CPolynomial.X * dz rs.S * rs.A =
    rs.g + toK _ rs.R * rs.H)

def chkWithout (useR0 useDeg useSq : Bool) (f v : k) (roots : List (RootSumX 0)) : Bool :=
  roots.all (rootOkWithout useR0 useDeg useSq) &&
    decide (f = T0.D v + (roots.map (contrib T0)).sum)

-- power sums `p₀ … p_{deg R − 1}` (Newton)
#guard powerSumsC (PQ [-1/8, 0, 1]) == [2, 0]
#guard powerSumsC (PQ [6, -5, 1]) == [2, 5]   -- `p₀, p₁` (`deg R` sums)

/-! ## Honest certificates and negative controls -/

/-- `∫ 1/(x² − 2) = Σ_{8α² = 1} α·log(x − 4α)`. -/
def rsHonest : RootSumX 0 :=
  ⟨PQ [-1/8, 0, 1], PK [x, -4], PQ [-8], PQ [0, 4], PK [x, 4], x ^ 2 - 2, PK [-16], 1,
    PK [1/2, x], PK [4]⟩
#guard rootSumOk T0 rsHonest
#guard rootOkWithout true true true rsHonest
#guard chk (1 / (x ^ 2 - 2)) 0 [] [rsHonest]
#guard chk (1 / x) 0 [(1, x)] []
#guard chk (0 : k) 0 [] []
-- negative controls: a wrong `v`, a wrong integrand
#guard !chk (1 / (x ^ 2 - 2)) x [] [rsHonest]
#guard !chk (2 / (x ^ 2 - 2)) 0 [] [rsHonest]

/-! ## Degenerate log terms (S14 policy) -/
#guard !chk 0 0 [(0, x)] []
#guard !chk (0 : k) 0 [(1, 0)] []

/-! ## L-3 forgeries (rule 9b), rejected by the real check -/

/-- `R = z`: vacuous `0·log S(0)`. -/
def fz : RootSumX 0 := ⟨PQ [0, 1], PK [x], 0, PQ [1], PK [1], x, 0, 1, 0, PK [1]⟩
#guard !chk 0 0 [] [fz]
#guard chkWithout false true true 0 0 [fz]   -- control: accepted without `R(0) ≠ 0`

/-- `R = 1` (degree 0): no roots. -/
def fc : RootSumX 0 := ⟨PQ [1], PK [x], PQ [1], 0, PK [1], x, 0, 1, 0, PK [0, 1]⟩
#guard !chk 0 0 [] [fc]
#guard chkWithout true false true 0 0 [fc]   -- control: accepted without `deg R ≥ 1`

/-- `R = (z − 1)²`, `S = x`: the trace counts the root twice (`2/x` displayed as `1·log x`). -/
def fsq (u v : Poly ℚ) : RootSumX 0 :=
  ⟨PQ [1, -2, 1], PK [x], u, v, PK [1], x, 0, 1, PK [0, 1], 0⟩
#guard chkWithout true true false (2 / x) 0 [fsq 0 0]   -- control: accepted without the witness
#guard !chk (2 / x) 0 [] [fsq 0 0]
#guard !chk (2 / x) 0 [] [fsq (PQ [1]) (PQ [-1/2])]

/-- **No** squarefree witness exists for `(z − 1)²`. -/
theorem no_sqfree_witness (u v : Polynomial ℚ) :
    u * (Polynomial.X - 1) ^ 2 + v * Polynomial.derivative ((Polynomial.X - 1) ^ 2) ≠ 1 := by
  intro h
  have := congrArg (Polynomial.eval 1) h
  simp [Polynomial.derivative_pow] at this

/-! ## L-4: vacuous terms are accepted (sound) but are not producer-shaped -/

def producerShape (roots : List (RootSumX 0)) : Bool :=
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  roots.all (fun rs => CPolynomial.modU (dz rs.S) (toK _ rs.R) != 0) &&
  (roots.zip (List.range roots.length)).all fun (rs, i) =>
    (roots.zip (List.range roots.length)).all fun (rs', j) => i == j || rs.S != rs'.S

#guard producerShape [rsHonest]
def v1 : RootSumX 0 := ⟨PQ [-1, 1], PK [1], 0, PQ [1], PK [1], 1, 0, 1, 0, 0⟩
#guard chk 0 0 [] [v1]
#guard !producerShape [v1]
def v2a : RootSumX 0 := ⟨PQ [-1, 1], PK [x], 0, PQ [1], PK [1], x, 0, 1, PK [1], PK [1]⟩
def v2b : RootSumX 0 := ⟨PQ [1, 1], PK [x], 0, PQ [1], PK [1], x, 0, 1, PK [-1], PK [1]⟩
#guard chk 0 0 [] [v2a, v2b]
#guard !producerShape [v2a, v2b]
-- `contrib` with `deg R = 1`: `1·Dx/x = 1/x`
#guard rootSumOk T0 v2a && contrib T0 v2a == 1 / x

/-! ## The producer's root sum at level 0 passes, and is producer-shaped -/

#guard
  letI : Differential ℚ := ⟨0⟩
  match logPartX (1 : ℚ) (PQ [1]) (Poly.polyDM (CPolynomial.C 1) (PQ [-2, 0, 1])) (PQ [-2, 0, 1])
      (rtResultantM (PQ [1]) (Poly.polyDM (CPolynomial.C 1) (PQ [-2, 0, 1])) (PQ [-2, 0, 1])) with
  | some ([], [rs]) => rootSumOk T0 rs && producerShape [rs] && contrib T0 rs == 1 / (x ^ 2 - 2)
  | _ => false

/-! ## M-1's root sum at level 1 (`t = log x`) -/

def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
abbrev k₁ := Lvl 1
def t : k₁ := Lvl.t 0
def up (a : k) : k₁ := Lvl.up a
def P1 (l : List k₁) : Poly k₁ := CPolynomial.ofArray l.toArray

def rs1 : RootSumX 1 :=
  ⟨PQ [-1/8, 0, 1], P1 [t, -4], PQ [-8], PQ [0, 4], P1 [t, 4], t ^ 2 - 2, P1 [-16], 1,
    P1 [up (1 / (2 * x)), t / up x], P1 [up (4 / x)]⟩
#guard rootSumOk T1 rs1
#guard contrib T1 rs1 == 1 / (up x * (t ^ 2 - 2))
def f1 : k₁ := 1 / (up x * (t ^ 2 - 2)) + t / up (x + 1)
#guard f1 - contrib T1 rs1 == t / up (x + 1)
-- honest control: `1/(x((log x)² − 2))` alone, certified by S14′
#guard checkTowerIntegral T1 (1 / (up x * (t ^ 2 - 2))) ⟨0, [], [rs1]⟩
-- negative control: the certificate does not certify `f1`
#guard !checkTowerIntegral T1 f1 ⟨0, [], [rs1]⟩
-- lifting preserves the check (M-3 (c)): the level-0 certificate of `1/(x² − 2)`, lifted
#guard checkTowerIntegral T1 (up (1 / (x ^ 2 - 2))) ((cert 0 [] [rsHonest] _).up _)

end Risch.Test.P10bS14
