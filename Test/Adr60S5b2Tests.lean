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
