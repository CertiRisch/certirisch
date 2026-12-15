import Risch.Analytic.RiobooCheck

/-!
# ADR 0069 stage R2 (Rioboo step 2): tests

The honest certificate for Bronstein's Example 2.8.1 (`∫₁² (x⁴ − 3x² + 6)/(x⁶ − 5x⁴ + 5x² + 4)`) on `integrateExpr`'s
own answer is accepted; adversarial forgeries near it are refused (CLAUDE.md rule 9b): a root listed twice, a non-root,
a wrong coefficient witness of `S`, a chain step with `G = 0`, a chain identity broken, a quotient witness off by a
constant, a subdivision with a gap, points not increasing, an endpoint outside `(l, u)`, and a `v` witness whose
denominator has a root in `[l, u]`. A tower generator (amendment §13): `eˣ/(e²ˣ + 1)` and `1/(x·(log²x + 1))`
accepted; a generator not defined on the interval, an index naming another subterm, an index out of range, and `x`
for a tower answer refused. The definite integral from R2-I on the run, with the checker's answer pinned by
`#guard` (a stand-in: the kernel check of the run alone measured 25 GB, ADR 0069 §11.2).
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6r Risch.Interval

namespace Risch.Analytic.A6r.TestsR2

abbrev Q := Poly ℚ
def X' : Q := CompPoly.CPolynomial.X
def c' (q : ℚ) : Q := CompPoly.CPolynomial.C q

def xp (n : ℤ) : Expr := .zpow .x n
/-- Bronstein's (2.14) integrand. -/
def eB : Expr := .mul (.add (.add (xp 4) (.mul (.rat (-3)) (xp 2))) (.rat 6))
  (.inv (.add (.add (.add (xp 6) (.mul (.rat (-5)) (xp 4))) (.mul (.rat 5) (xp 2))) (.rat 4)))

def Aq : Q := X' ^ 3 - c' 3 * X'
def Bq : Q := X' ^ 2 - c' 2
def P1q : Q := c' (1/2) * X' ^ 5 - c' (3/2) * X' ^ 3 + c' (1/2) * X'
/-- p. 64's table for `(A, B)` (`α = i/2`). -/
def chP : ChainW := .step (c' (1/2) * X') (c' (1/2) * X' ^ 2 - c' (1/2)) 1 P1q Aq Bq
  (.step (c' 2) (c' 2 * X') 1 (X' ^ 3) (c' (1/2) * X' ^ 2 - c' (1/2)) (c' (1/2) * X') (.div X'))
/-- The same for `(A, −B)` (`α = −i/2`). -/
def chM : ChainW := .step (-(c' (1/2) * X')) (c' (1/2) * X' ^ 2 - c' (1/2)) (-1) (-P1q) (-Aq) Bq
  (.step (-(c' 2)) (c' 2 * X') (-1) (-(X' ^ 3)) (-(c' (1/2) * X' ^ 2 - c' (1/2))) (c' (1/2) * X') (.div (-X')))

def ptsN (l u : ℚ) (N : ℕ) : List ℚ := (List.range (N + 1)).map fun i => l + (u - l) * i / N
def rwB : RootW := ⟨[Aq, c' 2 * X' ^ 2 - c' 4], [(0, 1/2), (0, -1/2)], [chP, chM]⟩
/-- The honest certificate on `(1/2, 5/2)`, 512 pieces. -/
def certB : RiobooCert := ⟨none, (0, 1), [], [rwB], 1/2, 5/2, ptsN (1/2) (5/2) 512, 30⟩

/-- The checker on the run's own answer. -/
def runCheck (cert : RiobooCert) (a b : ℚ) : Bool :=
  match integrateExpr eB with
  | .ran _ o _ (.integral c _) => checkRioboo eB o.vals c cert a b
  | _ => false

/-! ## The honest certificate is accepted -/

#guard runCheck certB 1 2
#guard (checkChain Aq Bq chP).isSome
#guard (checkChain Aq (-Bq) chM).isSome

/-! ## Forgeries are refused (rule 9b) -/

-- a root listed twice (and one missing)
#guard !runCheck { certB with rootW := [{ rwB with roots := [(0, 1/2), (0, 1/2)] }] } 1 2
-- a non-root
#guard !runCheck { certB with rootW := [{ rwB with roots := [(0, 1), (0, -1/2)] }] } 1 2
-- a wrong coefficient witness of `S`
#guard !runCheck { certB with rootW := [{ rwB with qs := [Aq + 1, c' 2 * X' ^ 2 - c' 4] }] } 1 2
-- a chain step with `G = 0`
#guard !runCheck { certB with rootW := [{ rwB with chains := [.step (c' (1/2) * X') (c' (1/2) * X' ^ 2 - c' (1/2))
    0 P1q Aq Bq (.div X'), chM] }] } 1 2
-- a chain identity broken (`P` changed)
#guard !runCheck { certB with rootW := [{ rwB with chains := [.step (c' (1/2) * X') (c' (1/2) * X' ^ 2 - c' (1/2))
    1 (P1q + 1) Aq Bq (.step (c' 2) (c' 2 * X') 1 (X' ^ 3) (c' (1/2) * X' ^ 2 - c' (1/2)) (c' (1/2) * X')
    (.div X')), chM] }] } 1 2
-- a quotient witness off by a constant (`v = 0/1` read as `1/1`)
#guard !runCheck { certB with v := (1, 1) } 1 2
-- a subdivision with a gap (the last point dropped)
#guard !runCheck { certB with pts := (ptsN (1/2) (5/2) 512).dropLast } 1 2
-- points not increasing
#guard !runCheck { certB with pts := [1/2, 3/2, 1, 5/2] } 1 2
-- an endpoint outside `(l, u)`
#guard !runCheck certB 1 3
-- a `v` witness `0/x`, honest as an element, whose denominator vanishes at `0 ∈ [l, u]`
#guard !runCheck { certB with v := (0, X'), l := -1/2, pts := ptsN (-1/2) (5/2) 768 } 1 2
-- the same interval with the honest `v` is accepted (the forgery's refusal is the denominator's)
#guard runCheck { certB with l := -1/2, pts := ptsN (-1/2) (5/2) 768 } 1 2

/-! ## The definite integral on the run (R2-I) -/

/-- **Path test (R2-I on the run).** With the checker's answer pinned by the `#guard` above (a stand-in), the definite
integral of Bronstein's (2.14) is the real form with Rioboo's arguments read off the accepted certificate. -/
theorem bronstein_definite (rc : RepCert) (o : RepOut) (h : repOf eB rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr eB = .ran rc o h (.integral c hc)) (hk : checkRioboo eB o.vals c certB 1 2 = true) :
    ∫ x in ((1 : ℚ) : ℝ)..((2 : ℚ) : ℝ), realValAt x eB =
      realForm c (vFn certB (gFn eB o.vals certB.gen)) (uFn c certB (gFn eB o.vals certB.gen))
          (sFn c certB (gFn eB o.vals certB.gen))
          (fun rs α x => -atanSum (psOf c certB rs α) (gFn eB o.vals certB.gen x)) 2 -
        realForm c (vFn certB (gFn eB o.vals certB.gen)) (uFn c certB (gFn eB o.vals certB.gen))
          (sFn c certB (gFn eB o.vals certB.gen))
          (fun rs α x => -atanSum (psOf c certB rs α) (gFn eB o.vals certB.gen x)) 1 := by
  have := integrateExpr_definite eB rc o h c hc hr certB 1 2 hk
  simpa using this

/-! ## A tower generator (amendment §13): `eˣ/(e²ˣ + 1)` (R-exp-81) and `1/(x·(log²x + 1))` (R-log-274) -/

def e81 : Expr := .mul (.exp .x) (.inv (.add (.exp (.mul (.rat 2) .x)) (.rat 1)))
def e274 : Expr := .inv (.mul .x (.add (.zpow (.log .x) 2) (.rat 1)))
/-- `S = θ + 2Z`, roots `±i/2`, `(A, B) = (θ, ±1)`: one `div` step each. -/
def rwT : RootW := ⟨[X', c' 2], [(0, 1/2), (0, -1/2)], [.div X', .div (-X')]⟩
/-- Generator `eˣ` (the run's representation entry 1), on `(−3/2, 3/2)`. -/
def cert81 : RiobooCert := ⟨some 1, (0, 1), [], [rwT], -3/2, 3/2, ptsN (-3/2) (3/2) 16, 30⟩
/-- Generator `log x` (entry 1), on `(1/4, 4)`. -/
def cert274 : RiobooCert := ⟨some 1, (0, 1), [], [rwT], 1/4, 4, ptsN (1/4) 4 64, 30⟩

def chk (e : Expr) (cert : RiobooCert) (a b : ℚ) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) => checkRioboo e o.vals c cert a b
  | _ => false

#guard chk e81 cert81 (-1) 1
#guard chk e274 cert274 (1/2) 2
-- the generator `log x` is not defined on `[−1, 4]`: refused (the generator's own conditions, and `e`'s)
#guard !chk e274 { cert274 with l := -1, pts := ptsN (-1) 4 128 } (1/2) 2
-- an index naming another subterm (`e²ˣ`): the witnesses no longer match
#guard !chk e81 { cert81 with gen := some 4 } (-1) 1
-- an index out of range
#guard !chk e81 { cert81 with gen := some 20 } (-1) 1
-- the generator `x` (no tower element) for a tower answer: the witnesses do not match
#guard !chk e81 { cert81 with gen := none } (-1) 1

/-- **Path test (R2-I on a tower answer).** `∫_{−1}^{1} eˣ/(e²ˣ + 1)` is the real form with Rioboo's arguments read
at `g(x) = eˣ`, with the checker's answer pinned by the `#guard` above (a stand-in). -/
theorem exp_definite (rc : RepCert) (o : RepOut) (h : repOf e81 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e81 = .ran rc o h (.integral c hc)) (hk : checkRioboo e81 o.vals c cert81 (-1) 1 = true) :
    ∫ x in ((-1 : ℚ) : ℝ)..((1 : ℚ) : ℝ), realValAt x e81 =
      realForm c (vFn cert81 (gFn e81 o.vals cert81.gen)) (uFn c cert81 (gFn e81 o.vals cert81.gen))
          (sFn c cert81 (gFn e81 o.vals cert81.gen))
          (fun rs α x => -atanSum (psOf c cert81 rs α) (gFn e81 o.vals cert81.gen x)) 1 -
        realForm c (vFn cert81 (gFn e81 o.vals cert81.gen)) (uFn c cert81 (gFn e81 o.vals cert81.gen))
          (sFn c cert81 (gFn e81 o.vals cert81.gen))
          (fun rs α x => -atanSum (psOf c cert81 rs α) (gFn e81 o.vals cert81.gen x)) (-1) := by
  have := integrateExpr_definite e81 rc o h c hc hr cert81 (-1) 1 hk
  simpa using this

/-! ## Sharper forgeries (each refused by one check alone; checklist item 12) -/

/-- `LogToAtan` with witnesses by extended Euclid (an untrusted helper for building forgeries). -/
def logToAtan : ℕ → Q → Q → Option ChainW
  | 0, _, _ => none
  | fuel + 1, A, B =>
    if B = 0 then none else
    let q := CompPoly.CPolynomial.divR A B
    if q * B = A then some (.div q) else
    if A.natDegree < B.natDegree then (logToAtan fuel (-B) A).map .swap else
    let w := Risch.Run.gcdWit A B
    (logToAtan fuel w.t (-w.s)).map (.step (-w.s) w.t w.g (CompPoly.CPolynomial.divR (A * w.t + B * (-w.s)) w.g) w.qa w.qb)

-- a root listed twice, both with a valid chain: only distinctness refuses it
def rwTwice : RootW := ⟨rwB.qs, [(0, 1/2), (0, 1/2)], [chP, chP]⟩
#guard !runCheck { certB with rootW := [rwTwice] } 1 2
-- a non-root `i` with a valid chain for its own `(A, B)`: only the root test refuses it
#guard (logToAtan 16 (partA rwB.qs (0, 1)) (partB rwB.qs (0, 1))).isSome
def chNonRoot : ChainW := (logToAtan 16 (partA rwB.qs (0, 1)) (partB rwB.qs (0, 1))).getD (.div 0)
def rwNonRoot : RootW := ⟨rwB.qs, [(0, 1), (0, -1/2)], [chNonRoot, chM]⟩
#guard !runCheck { certB with rootW := [rwNonRoot] } 1 2
-- a chain step with every identity but Bézout's (`C = 0`, `D = 1`, `G = 1`, `P = A`): a wrong closed form
def rwNoBezout : RootW := ⟨rwB.qs, rwB.roots, [.step 0 1 1 Aq Aq Bq (.swap (.div 0)), chM]⟩
#guard !runCheck { certB with rootW := [rwNoBezout] } 1 2
-- a generator index out of range, which would read `θ = x` and the subterm `subterms[0]`: only `checkGen` refuses it
#guard !runCheck { certB with gen := some 99 } 1 2

end Risch.Analytic.A6r.TestsR2

#print axioms Risch.Analytic.A6r.TestsR2.bronstein_definite
#print axioms Risch.Analytic.A6r.TestsR2.exp_definite
#print axioms Risch.Analytic.A6r.realForm_rioboo_integral_comp
#print axioms Risch.Analytic.A6r.integrateExpr_definite
#print axioms Risch.Analytic.A6r.checkChain_sound
#print axioms Risch.Analytic.A6r.checkRoots_sound
#print axioms Risch.Analytic.A6r.noRootOn_sound
