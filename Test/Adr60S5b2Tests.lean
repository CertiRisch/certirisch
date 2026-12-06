import Risch

/-!
# ADR 0060 stage S5b2: `fibreInfAt3` and `supportNK3` v2 (§11ac, signed off 2026-12-05 with conditions (a)–(d))

* (a) `fibreInfOf3 C = fibreInfAt3 C 0` (the lemma, checked on a fixture).
* `fibreInfAt3 C P` has `#ys = max (infN3, P)` at every place and passes `checkFibre` at every tested `P`.
* (b) **Negative control:** on `y² = x⁴ + 1` (two places at infinity) with `m∞ = (−6, 6)`, today's fixed precision
  (`fibreInfOf3`, `infN3 = 10`) fails `precPK3`; the precision `precNK3 = 27` passes.
* (b) **Low-precision forgery:** the same support at precision 12 fails `precPK3`, and at 13 passes (the threshold
  is tight), so a support truncated below the needed precision is rejected.
-/

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Risch.AlgC.M3

def q (cs : List ℚ) : PQ := ofList cs
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

def C0 : Curve := sup 2 (q [1, 0, 0, 0, 1])     -- y² = x⁴ + 1, g = 2
def C1 : Curve := sup 3 (q [1, 0, 0, 1])        -- y³ = x³ + 1, g = 3

def suppAt (C : Curve) (P : ℕ) : Risch.GC.K.WSuppK ℚ (Risch.GC.IrrCert × Option Risch.NumField.ZCert) :=
  Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 C P⟩

def mk (A : ℤ) : Mults := ⟨[], [-A, A]⟩

-- (a)
example : fibreInfOf3 C0 = fibreInfAt3 C0 0 := fibreInfOf3_eq_At C0
#guard infN3 (infData3 C0) == 10

-- precision and the generalized M3-S10
#guard (fibreInfAt3 C0 25).places.all (·.ys.length == 25)
#guard (fibreInfAt3 C0 3).places.all (·.ys.length == infN3 (infData3 C0))
#guard checkFibre C0.atInf (biInf C0) (fibreInfAt3 C0 0)
#guard checkFibre C0.atInf (biInf C0) (fibreInfAt3 C0 11)
#guard checkFibre C0.atInf (biInf C0) (fibreInfAt3 C0 30)
#guard checkFibre C1.atInf (biInf C1) (fibreInfAt3 C1 30)

-- (b) negative control: the fixed precision fails, `precNK3` passes
#guard precNK3 C0.n C0.infExp (mk 6) == 27
#guard !precPK3 C0 (suppAt C0 0) (mk 6)
#guard precPK3 C0 (suppAt C0 (precNK3 C0.n C0.infExp (mk 6))) (mk 6)

-- (b) low-precision forgery: one below the threshold fails, the threshold passes
#guard !precPK3 C0 (suppAt C0 12) (mk 6)
#guard precPK3 C0 (suppAt C0 13) (mk 6)

/-! ## M3-D13 v2 `gcertOf3` (§11aj): K4, K2∞, K6 and `checkMults` on the output, the dimension, and the M-1 guard -/

def C4 : Curve := sup 4 (q [1, 0, 0, 0, 0, 0, 1])   -- y⁴ = x⁶ + 1, e = 2, g′ = 7

/-- `checkLP`'s conjuncts after the support check (claim 5 as restated): shapes, K4, K2∞, K6, `checkMults`. -/
def okG1 (C : Curve) (ms : List ℤ) : Bool :=
  let mD : Mults := ⟨[], ms⟩
  let W := fibreInfAt3 C (precD C mD)
  let s : WSupp := ⟨[], W⟩
  let lc := lcG1 C W mD
  let n := C.n
  let SA := infCoords C (powB n) lc.N 1 lc.d
  checkMults s mD && lc.N.length == n && lc.S.length == n && lc.d.length == n &&
  meq (mmul lc.N lc.S n n n) (mid n) n n &&
  (s.inf.places.zip mD.inf).all (fun wm => SA.2.all fun a => memInf C SA.1 wm.1 wm.2 a) &&
  leftInv lc.Linf (psiInf C SA.1 SA.2 s.inf mD.inf)

/-- `Σ (dⱼ + 1)₊`, the certified dimension. -/
def dimG1 (C : Curve) (ms : List ℤ) : ℕ :=
  ((lcG1 C (fibreInfAt3 C (precD C ⟨[], ms⟩)) ⟨[], ms⟩).d.map fun d => (d + 1).toNat).sum

#guard okG1 C0 [0, 2] && dimG1 C0 [0, 2] == 2          -- Riemann–Roch: deg 2 + 1 − 1
#guard okG1 C0 [3, 1] && dimG1 C0 [3, 1] == 4
#guard okG1 C1 [0, 4] && dimG1 C1 [0, 4] == 8          -- deg 8 + 1 − 1
#guard okG1 C4 [0, 2]

/-- The fibre at infinity at exactly precision `N` (below `infN3`: truncated, for the M-1 guard). -/
def fibreExact (C : Curve) (N : ℕ) : FibreW :=
  let D := infData3 C
  ⟨pX, (infFactors3 D).map (infWq3 D N), sepsOf ((infFactors3 D).map (coordsInf3 D))⟩

def N2 : Mat := [[1, 0, -(q [0, 0, 0, 1]), 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

-- M-1 guard (review of §11ag): v₂ = y² − x³ on y⁴ = x⁶ + 1, m = (0, 2), P(D∞) = 17. An exact read of
-- `ord_{∞₊} v₂ = 6` needs N ≥ 19; the truncated read gives the true d₂ = −2 at 17.
#guard precD C4 ⟨[], [0, 2]⟩ == 17
#guard ((fibreExact C4 17).places.map fun w => ordInf C4 (powB 4) 1 w [-(q [0, 0, 0, 1]), 0, 1, 0]) == [none, some (-6)]
#guard ((fibreExact C4 19).places.map fun w => ordInf C4 (powB 4) 1 w [-(q [0, 0, 0, 1]), 0, 1, 0]) == [some 6, some (-6)]
#guard readD C4 (fibreExact C4 17) [0, 2] N2 (List.replicate 4 (-8)) 2 (-8) 1 == -2
-- no exponent in the window passes (a fibre at precision 2): the read falls back to `lo` (mutation M2, §11ap)
#guard readD C4 (fibreExact C4 2) [0, 2] N2 (List.replicate 4 (-5)) 2 (-5) 1 == -5
