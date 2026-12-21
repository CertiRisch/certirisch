import Risch.Analytic.EndpointProducer
import Risch.Analytic.SepWitProd

/-!
# ADR 0068 step (1), EP: endpoint integrability certificates (§17.17, signed off §17.18)

- **`checkEnd` on hand-built certificates** (the frozen draft's tests): `y² = 1 − x²` at `x = 1`, honest
  acceptances (`1/√(1 − x²)`, `√(1 − x²)`), honest refusals (`(1 − x²)^(−3/2)`, `1/(x − 1)`) and forgeries F1–F10.
- **Widened at the build (§17.18):** the left endpoint `x = −1` with the mirrored forgeries; a cube root (`1/∛x` at
  `0` on `y³ = x`, `G` of degree 3 in `Z`); `α = 1` through a degree-2 `G` (`(1 + √x)/x` at `0`), refused; the
  untrusted producer on every finite endpoint of the computed gaps; path tests of EP-A (`Ib1`, `y′` on `y³ − y = x²`,
  at a branch point) and of EP-U3 (`1/√(1 − x²)` through `toXY`/`inpOf3`), at both ends.
-/

open Risch Risch.G0 Risch.Build Risch.Route Risch.C7a Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.Analytic
  Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.Analytic.AC4.P3
  Risch.Analytic.AC4.EP Risch.Interval Risch.Sturm CompPoly Polynomial Filter Topology MeasureTheory

namespace Risch.Analytic.AC4.EP.Tests

open Risch Risch.Analytic Risch.Analytic.AC4 Risch.Analytic.AC4.EP Risch.AlgC Risch.GC Risch.Sturm CompPoly

def X : PQ := CPolynomial.X
/-- `y² = 1 − x²`. -/
def Cc : Curve := ⟨2, [X ^ 2 - 1, 0]⟩
/-- `1/y = y/(1 − x²)`, i.e. `1/√(1 − x²)`: integrable at `±1` (`α = 1/2`). -/
def Iinv : AlgInput := ⟨Cc, [0, 1], 1 - X ^ 2⟩
/-- `y`, i.e. `√(1 − x²)`: bounded at `±1`. -/
def Isq : AlgInput := ⟨Cc, [0, 1], 1⟩
/-- `y/(1 − x²)²`, i.e. `(1 − x²)^(−3/2)`: not integrable at `±1`. -/
def I32 : AlgInput := ⟨Cc, [0, 1], (1 - X ^ 2) ^ 2⟩
/-- `1/(x − 1)` (no `y`): not integrable at `1`. -/
def Ipole : AlgInput := ⟨Cc, [1], X - 1⟩

/-- `E` from the producer's gaps. -/
def E1 (inp : AlgInput) : PQ := ((ac4GapsOf inp).map (·.1)).getD 0
/-- The cell of `x = 1`. -/
def cell1 : Cell := .ivl 0 3
def s1 : PQ := X - 1

#guard (ac4GapsOf Iinv).map (fun p => p.2.filterMap (·.hi)) == some [.ivl (-3) 0, .ivl 0 3]

/-- The honest certificate for `1/√(1 − x²)` at `1`: `G = (1 − x²)Z² − 1`, `H = 1 − x²`, `d = 1`,
`q = −(x + 1)`, `qu = qv = −1/2`. -/
def certInv : EndCert where
  G := [-1, 0, 1 - X ^ 2]
  H := [1 - X ^ 2]
  s := s1
  sE := E1 Iinv / s1
  su := 0
  sv := 1
  d := 1
  q := -(X + 1)
  qu := CPolynomial.C (-1 / 2)
  qv := CPolynomial.C (-1 / 2)
  j := [0, 0]
  qs := [-1, 0]

#guard checkEnd Iinv (E1 Iinv) cell1 certInv

/-- `√(1 − x²)` at `1`: `G = Z² − (1 − x²)`, `H = 1`, `d = 0`, `c₀ = (x − 1)(x + 1)`. -/
def certSq : EndCert where
  G := [X ^ 2 - 1, 0, 1]
  H := [1]
  s := s1
  sE := E1 Isq / s1
  su := 0
  sv := 1
  d := 0
  q := 1
  qu := 0
  qv := 1
  j := [1, 0]
  qs := [X + 1, 0]

#guard checkEnd Isq (E1 Isq) cell1 certSq

-- Honest refusals (the integral diverges): `(1 − x²)^(−3/2)`, `G = (1 − x²)³Z² − 1`, `d = 3`; the exponent test
-- `3 < 0 + 2` fails.
def cert32 : EndCert where
  G := [-1, 0, (1 - X ^ 2) ^ 3]
  H := [(1 - X ^ 2) ^ 3]
  s := s1
  sE := E1 I32 / s1
  su := 0
  sv := 1
  d := 3
  q := (X + 1) ^ 3 * (-1)
  qu := CPolynomial.C (-1 / 8) * (X ^ 2 + 4 * X + 7)
  qv := CPolynomial.C (-1 / 8)
  j := [0, 0]
  qs := [-1, 0]

#guard !checkEnd I32 (E1 I32) cell1 cert32

/-- Every clause of `checkEnd` except the exponent test (test-side copy, for the non-vacuity controls). -/
def allButExp (inp : AlgInput) (E : PQ) (c : Cell) (w : EndCert) : Bool :=
  let m := w.G.length - 1
  [decide (1 ≤ m), w.G.getLastD 0 != 0,
    (bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C)))).all (fun z => z == 0),
    E == w.s * w.sE, w.su * w.s + w.sv * CPolynomial.derivative w.s == 1, rootInCell w.s c,
    w.G.getLastD 0 == w.s ^ w.d * w.q, w.qu * w.s + w.qv * w.q == 1, w.j.length == m, w.qs.length == m,
    (List.range m).all fun k => w.G.getD k 0 == w.s ^ w.j.getD k 0 * w.qs.getD k 0].all id

-- non-vacuity (item 12): the two honest refusals fail only the exponent test
#guard allButExp I32 (E1 I32) cell1 cert32

-- `1/(x − 1)`: `G = (x − 1)Z − 1`, `d = 1`; the exponent test `1 < 0 + 1` fails.
def certPole : EndCert where
  G := [-1, X - 1]
  H := []
  s := s1
  sE := E1 Ipole / s1
  su := 0
  sv := 1
  d := 1
  q := 1
  qu := 0
  qv := 1
  j := [0]
  qs := [-1]

#guard !checkEnd Ipole (E1 Ipole) cell1 certPole
#guard allButExp Ipole (E1 Ipole) cell1 certPole
-- and the honest certificates pass it too
#guard allButExp Iinv (E1 Iinv) cell1 certInv && allButExp Isq (E1 Isq) cell1 certSq

-- Forgeries near the honest certificate (rule 9b).
-- F1: `G` does not annihilate the integrand (`(1 − x²)Z² − 2`).
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with G := [-2, 0, 1 - X ^ 2] }
-- F2: `s` vanishes at the other endpoint (`x + 1`: no sign change on `(0, 3)`).
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with
  s := X + 1
  sE := E1 Iinv / (X + 1)
  q := -(X - 1)
  qu := CPolynomial.C (1 / 2)
  qv := CPolynomial.C (1 / 2) }
-- F3: the multiplicity understated for `(1 − x²)^(−3/2)` (`d = 1`; `q` then vanishes at `1`, so no Bézout
-- witness exists, and the one offered is refused).
#guard !checkEnd I32 (E1 I32) cell1 { cert32 with
  d := 1
  q := -(1 - X ^ 2) ^ 2 * (X + 1)
  qu := CPolynomial.C (-1 / 2)
  qv := CPolynomial.C (-1 / 2) }
-- F4: a trailing zero in `G` (non-canonical encoding).
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with
  G := [-1, 0, 1 - X ^ 2, 0]
  j := [0, 0, 0]
  qs := [-1, 0, 0] }
-- F5: the zero polynomial as `G`.
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with G := [0, 0, 0], H := [] }
-- F6: a wrong quotient `H`.
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with H := [1] }
-- F7: `jₖ` overstated (`c₀ = −1` claimed divisible by `s`).
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with j := [1, 0] }
-- F8: `s` not dividing `E`.
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with sE := 1 }
-- F9: `s` with a double root (`(x − 1)²`): no Bézout witness with `s′`.
#guard !checkEnd Iinv (E1 Iinv) cell1 { certInv with
  s := (X - 1) ^ 2
  sE := E1 Iinv / (X - 1) ^ 2
  d := 0
  q := 1 - X ^ 2 }

-- F10: a double root at a point cell. `1/(x − 1)` (not integrable) with the valid but non-minimal annihilator
-- `G = (x − 1)²Z² − 1` and `s = (x − 1)²`: in units of `s`, `d = 1`, `j₀ = 0`, and the exponent test `1 < 0 + 2`
-- passes. Only the Bézout witness for `s`, `s′` (a simple root) refuses it.
def certF10 : EndCert where
  G := [-1, 0, (X - 1) ^ 2]
  H := []
  s := (X - 1) ^ 2
  sE := E1 Ipole / (X - 1) ^ 2
  su := 0
  sv := 1
  d := 1
  q := 1
  qu := 0
  qv := 1
  j := [0, 0]
  qs := [-1, 0]

#guard !checkEnd Ipole (E1 Ipole) (.pt 1) certF10
-- non-vacuity: every other clause holds (the exponent test included)
#guard [E1 Ipole == certF10.s * certF10.sE, rootInCell certF10.s (.pt 1),
  (bAdd (endLhs Ipole certF10.G) (bScale (-1) (bMul certF10.H (curveList Ipole.C)))).all (· == 0),
  certF10.G.getLastD 0 == certF10.s ^ certF10.d * certF10.q, certF10.qu * certF10.s + certF10.qv * certF10.q == 1,
  decide (certF10.d < 0 + 2)].all id


-- F11: the root moved onto the cell's boundary (`.ivl 1 3`: `s(1)·s(3) = 0`, no sign change inside).
#guard !checkEnd Iinv (E1 Iinv) (.ivl 1 3) certInv
-- non-vacuity: every clause but the root's sign change holds
#guard [decide ((s1.eval 1) * (s1.eval 3) ≤ 0), !rootInCell s1 (.ivl 1 3),
  allButExp Iinv (E1 Iinv) cell1 certInv].all id

/-! ## Widened tests (§17.18) -/

/-! ### The left endpoint `x = −1` -/

/-- The cell of `x = −1`. -/
def cellm1 : Cell := .ivl (-3) 0

/-- `1/√(1 − x²)` at `−1`: `s = x + 1`, `cₙ = 1 − x² = s·(1 − x)`, `qu = qv = 1/2`. -/
def certInvL : EndCert where
  G := [-1, 0, 1 - X ^ 2]
  H := [1 - X ^ 2]
  s := X + 1
  sE := E1 Iinv / (X + 1)
  su := 0
  sv := 1
  d := 1
  q := 1 - X
  qu := CPolynomial.C (1 / 2)
  qv := CPolynomial.C (1 / 2)
  j := [0, 0]
  qs := [-1, 0]

#guard checkEnd Iinv (E1 Iinv) cellm1 certInvL
-- `√(1 − x²)` at `−1`
#guard checkEnd Isq (E1 Isq) cellm1 { certSq with
  s := X + 1
  sE := E1 Isq / (X + 1)
  qs := [X - 1, 0] }
-- mirrored refusals: `(1 − x²)^(−3/2)` and `1/(x + 1)` at `−1` fail only the exponent test
def cert32L : EndCert := { cert32 with
  s := X + 1
  sE := E1 I32 / (X + 1)
  q := (1 - X) ^ 3
  qu := CPolynomial.C (1 / 8) * (X ^ 2 - 4 * X + 7)
  qv := CPolynomial.C (1 / 8) }
#guard !checkEnd I32 (E1 I32) cellm1 cert32L && allButExp I32 (E1 I32) cellm1 cert32L
def IpoleL : AlgInput := ⟨Cc, [1], X + 1⟩
def certPoleL : EndCert := { certPole with
  G := [-1, X + 1]
  s := X + 1
  sE := E1 IpoleL / (X + 1) }
#guard !checkEnd IpoleL (E1 IpoleL) cellm1 certPoleL && allButExp IpoleL (E1 IpoleL) cellm1 certPoleL
#guard allButExp Iinv (E1 Iinv) cellm1 certInvL
-- mirrored forgeries: each endpoint's certificate at the other endpoint (no sign change of `s` in the cell)
#guard !checkEnd Iinv (E1 Iinv) cellm1 certInv && !checkEnd Iinv (E1 Iinv) cell1 certInvL
-- the Bézout witness for `(s, q)` copied from the right endpoint
#guard !checkEnd Iinv (E1 Iinv) cellm1 { certInvL with
  qu := CPolynomial.C (-1 / 2)
  qv := CPolynomial.C (-1 / 2) }

/-! ### A cube root: `1/∛x` at `0` -/

/-- `y³ = x`. -/
def C3 : Curve := ⟨3, [-X, 0, 0]⟩
/-- `1/y = y²/x`, i.e. `1/∛x`: integrable at `0` (`|f| ~ |x|^(−1/3)`). -/
def Icb : AlgInput := ⟨C3, [0, 0, 1], X⟩
/-- `y²/x²`, i.e. `x^(−4/3)`: not integrable at `0`. -/
def Icb4 : AlgInput := ⟨C3, [0, 0, 1], X ^ 2⟩
/-- The cell of `x = 0`. -/
def cell0 : Cell := .ivl (-1) 1

#guard (ac4GapsOf Icb).map (fun p => (p.1, p.2.filterMap (·.hi))) == some (-3 * X ^ 2, [cell0])

/-- `G = x·Z³ − 1` (degree 3 in `Z`): `xy⁶ − x³ = x(y³ + x)·(y³ − x)`, `d = 1`; the test `1 < 0 + 3` passes. -/
def certCb : EndCert where
  G := [-1, 0, 0, X]
  H := [X ^ 2, 0, 0, X]
  s := X
  sE := E1 Icb / X
  su := 0
  sv := 1
  d := 1
  q := 1
  qu := 0
  qv := 1
  j := [0, 0, 0]
  qs := [-1, 0, 0]

#guard checkEnd Icb (E1 Icb) cell0 certCb
-- `x^(−4/3)`: `G = x⁴Z³ − 1`, `d = 4`; the test `4 < 0 + 3` fails, and only it
def certCb4 : EndCert := { certCb with
  G := [-1, 0, 0, X ^ 4]
  H := [X ^ 5, 0, 0, X ^ 4]
  sE := E1 Icb4 / X
  d := 4 }
#guard !checkEnd Icb4 (E1 Icb4) cell0 certCb4 && allButExp Icb4 (E1 Icb4) cell0 certCb4
-- forgeries: `G = xZ² − 1` (degree 2: does not annihilate `1/∛x`), and `d` understated for `x^(−4/3)`
#guard !checkEnd Icb (E1 Icb) cell0 { certCb with
  G := [-1, 0, X]
  H := []
  j := [0, 0]
  qs := [-1, 0] }
#guard !checkEnd Icb4 (E1 Icb4) cell0 { certCb4 with d := 2, q := X ^ 2 }

/-! ### `α = 1` through a higher-degree `G`: `(1 + √x)/x` at `0`, refused -/

/-- `y² = x`. -/
def Cq : Curve := ⟨2, [-X, 0]⟩
/-- `(1 + y)/x`: `|f| ~ 1/|x|` near `0⁺`, not integrable. -/
def Ione : AlgInput := ⟨Cq, [1, 1], X⟩

/-- `G = x²Z² − 2xZ + (1 − x)` (`(xf − 1)² = x`), `d = 2`, `c₁ = s·(−2)`, `c₀ = 1 − x`: the test at `k = 0`,
`2 < 0 + 2`, fails (`α = 1`), as does `k = 1` (`2 < 1 + 1`). -/
def certOne : EndCert where
  G := [1 - X, -2 * X, X ^ 2]
  H := [X ^ 2]
  s := X
  sE := E1 Ione / X
  su := 0
  sv := 1
  d := 2
  q := 1
  qu := 0
  qv := 1
  j := [0, 1]
  qs := [1 - X, -2]

#guard !checkEnd Ione (E1 Ione) cell0 certOne
-- non-vacuity: every other clause holds
#guard allButExp Ione (E1 Ione) cell0 certOne
-- and `d = 1` (`α` understated to `1/2`) is refused: `x²` is not `x·q` with `q` coprime to `x`
#guard !checkEnd Ione (E1 Ione) cell0 { certOne with d := 1, q := X }

/-! ### The untrusted producer on every finite endpoint of the computed gaps -/

open Risch.Analytic.AC4.EP.Producer in
/-- For each finite gap endpoint: does the producer's certificate pass `checkEnd`? -/
def prodOk (inp : AlgInput) : Option (List Bool) := do
  let (E, gs) ← ac4GapsOf inp
  pure (gs.flatMap fun g => ([g.lo, g.hi].filterMap id).map fun c =>
    match endCertOf inp E c with
    | some w => checkEnd inp E c w
    | none => false)

#guard prodOk Iinv == some [true, true, true, true]
#guard prodOk Isq == some [true, true, true, true]
#guard prodOk Icb == some [true, true]
-- refusals (the integral diverges): the producer's certificate fails `checkEnd`
#guard prodOk I32 == some [false, false, false, false]
#guard prodOk Icb4 == some [false, false]
#guard prodOk Ione == some [false, false]

/-! ### Path tests -/

/-- `y³ − y − x² = 0` (AC4-MC's probe, genus 1). -/
def Cb : Curve := ⟨3, [-(X ^ 2), -1, 0]⟩
/-- `y′ = (8x + 18x³·y − 12x·y²)/(27x⁴ − 4)`, answered `integral` by `integrateMC` (`Test/Adr68MC.lean`). -/
def Ib1 : AlgInput := ⟨Cb, [8 * X, 18 * X ^ 3, -12 * X], 27 * X ^ 4 - 4⟩

theorem Ib1_valid : Ib1.C.Valid = true := by decide

def isIntegral {inp : AlgInput} : AlgResult2 inp → Bool
  | .integral _ => true
  | _ => false

#guard isIntegral (Risch.GC.C6c7.integrateMC Ib1)
-- the middle gap is `(−(4/27)^(1/4), (4/27)^(1/4))`: both ends are branch points (roots of `27x⁴ − 4`, where the
-- fibre `y³ − y − x²` has a double root), and the producer certifies both
#guard (ac4GapsOf Ib1).map (fun p => p.2.map fun g => (g.lo, g.hi)) ==
  some [(none, some (.ivl (-35 / 27) 0)), (some (.ivl (-35 / 27) 0), some (.ivl 0 (35 / 27))),
    (some (.ivl 0 (35 / 27)), none)]
#guard (27 * X ^ 4 - 4 : PQ).eval (-35 / 27) * (27 * X ^ 4 - 4 : PQ).eval 0 < 0
#guard prodOk Ib1 == some [true, true, true, true]
-- the producer's `G` has degree 3 in `Z` at the branch point
#guard (do let (E, _) ← ac4GapsOf Ib1; let w ← Producer.endCertOf Ib1 E (.ivl 0 (35 / 27)); pure w.G.length)
  == some 4

/-- **Path (EP-A) at a branch point:** `y′` on `y³ − y = x²`, answered `integral` by `integrateMC`, on a computed gap
whose left end is a root of `27x⁴ − 4`, with the producer's certificate there: the real antiderivative has a limit at
the branch point, and every integral from it is the difference. -/
theorem path_ep_Ib1_left (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {E : PQ}
    {gs : List Gap} (hw : ac4GapsOf Ib1 = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert}
    (_hce : Producer.endCertOf Ib1 E cl = some cert) (hok : checkEnd Ib1 E cl cert = true) :
    ∃ Y : ℂ → ℂ, BranchAlong Ib1.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn Ib1 Y s).re = F t - L := by
  obtain ⟨w, hw'⟩ : ∃ w, ac4Gaps Ib1 w = some (E, gs) := by
    unfold ac4GapsOf at hw
    cases hsw : sepWitOf Ib1.C with
    | none => simp [hsw] at hw
    | some w => rw [hsw] at hw; exact ⟨w, hw⟩
  obtain ⟨Y, hY, hYs, -, F, hF, L, hL, hI⟩ := endpoint_left_MC Ib1_valid a h hw' hg hc hlo hok
  exact ⟨Y, hY, hYs, F, hF, L, hL, hI⟩

/-- **Path (EP-A′) at a branch point:** the mirror, at the gap's right end. -/
theorem path_ep_Ib1_right (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC Ib1 = .integral a) {E : PQ}
    {gs : List Gap} (hw : ac4GapsOf Ib1 = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC Ib1.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert}
    (_hce : Producer.endCertOf Ib1 E cr = some cert) (hok : checkEnd Ib1 E cr cert = true) :
    ∃ Y : ℂ → ℂ, BranchAlong Ib1.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn Ib1 Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), (gFn Ib1 Y s).re = L - F t := by
  obtain ⟨w, hw'⟩ : ∃ w, ac4Gaps Ib1 w = some (E, gs) := by
    unfold ac4GapsOf at hw
    cases hsw : sepWitOf Ib1.C with
    | none => simp [hsw] at hw
    | some w => rw [hsw] at hw; exact ⟨w, hw⟩
  obtain ⟨Y, hY, hYs, -, F, hF, L, hL, hI⟩ := endpoint_right_MC Ib1_valid a h hw' hg hc hhi hok
  exact ⟨Y, hY, hYs, F, hF, L, hL, hI⟩

/-- `1/√(1 − x²)` as the user writes it. -/
def eInv : Expr := .exp (.mul (.rat (-1 / 2)) (.log (.add (.rat 1) (.neg (.zpow .x 2)))))

/-- The form-3 pipeline: each gap's sample with `a` there, and whether the producer certifies its finite ends. -/
def info3 (e : Expr) : Option (List (ℚ × ℚ) × List Bool) := do
  let p ← toXY e
  let inp ← inpOf3 p
  if !checkSrc3 p inp then none
  let (_, gs) ← ac4GapsOf inp
  let ok ← prodOk inp
  pure (gs.map fun g => (g.sample, p.a.1.num.eval g.sample / p.a.1.den.eval g.sample), ok)

-- three gaps, split at `±1`; `a = 1 − x² > 0` only at the middle sample, both of whose ends are certified
#guard info3 eInv == some ([(-4, -15), (0, 1), (4, -15)], [true, true, true, true])

/-- **Path (EP-U3):** `1/√(1 − x²)` through `toXY`, `inpOf3`, `checkSrc3` and the producer's gaps, on a gap where
`a > 0`, with the producer's certificate at its left end: any antiderivative of the user's integrand there has a
limit at the end, and every integral from it is the difference. -/
theorem path_ep_inv_left {p : XYProblem} (hp : toXY eInv = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) {E : PQ} {gs : List Gap} (hw : ac4GapsOf inp = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr eInv).DefinedAt (fun _ => 0) t)
    {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert} (_hce : Producer.endCertOf inp E cl = some cert)
    (hok : checkEnd inp E cl cert = true) {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t eInv) t) :
    ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, realValAt s eInv = F t - L := by
  obtain ⟨w, hw'⟩ : ∃ w, ac4Gaps inp w = some (E, gs) := by
    unfold ac4GapsOf at hw
    cases hsw : sepWitOf inp.C with
    | none => simp [hsw] at hw
    | some w => rw [hsw] at hw; exact ⟨w, hw⟩
  exact endpoint_left_form3 hp hi hs hw' hg hpos hd hlo hok hF

/-- **Path (EP-U3′):** the mirror, at the gap's right end. -/
theorem path_ep_inv_right {p : XYProblem} (hp : toXY eInv = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) {E : PQ} {gs : List Gap} (hw : ac4GapsOf inp = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr eInv).DefinedAt (fun _ => 0) t)
    {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert} (_hce : Producer.endCertOf inp E cr = some cert)
    (hok : checkEnd inp E cr cert = true) {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t eInv) t) :
    ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), realValAt s eInv = L - F t := by
  obtain ⟨w, hw'⟩ : ∃ w, ac4Gaps inp w = some (E, gs) := by
    unfold ac4GapsOf at hw
    cases hsw : sepWitOf inp.C with
    | none => simp [hsw] at hw
    | some w => rw [hsw] at hw; exact ⟨w, hw⟩
  exact endpoint_right_form3 hp hi hs hw' hg hpos hd hhi hok hF

end Risch.Analytic.AC4.EP.Tests

#print axioms Risch.Analytic.AC4.EP.checkEnd_bound
#print axioms Risch.Analytic.AC4.EP.endpoint_left_MC
#print axioms Risch.Analytic.AC4.EP.endpoint_right_MC
#print axioms Risch.Analytic.AC4.EP.endpoint_left_form3
#print axioms Risch.Analytic.AC4.EP.endpoint_right_form3
#print axioms Risch.Analytic.AC4.EP.Tests.path_ep_Ib1_left
#print axioms Risch.Analytic.AC4.EP.Tests.path_ep_Ib1_right
#print axioms Risch.Analytic.AC4.EP.Tests.path_ep_inv_left
#print axioms Risch.Analytic.AC4.EP.Tests.path_ep_inv_right
