import Risch

/-!
# ADR 0012, stage S3: the checkers and the run over `K` (Appendix B, Part G)

The signed-off draft's tests (ADR 0012, Appendix B as at `5a759ea`) on the library's names
(`Risch.G0K` for the draft's `Risch.Draft12`); the Part R/Q guards are in
`Test/QuadraticConst.lean`. Path tests through `rischG0K` with hand-written witnesses (stand-ins
for the S4 producer, ADR 0012 checklist item 6): `∫ dx/√(3x² + 2)` over `ℚ(√3)` (the point at
infinity), over `ℚ(√2)`, entry 2064 over `ℚ(√35)`; degenerate rows, forgeries, every refusal with
its honest control, and the statement-level controls (review H-1, re-review L-2).
-/


namespace Risch.G0K.Tests
open Risch Risch.G0 Risch.G0K CompPoly

instance : Fact (¬ IsSquare (3 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (2 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩
instance : Fact (¬ IsSquare (35 : ℚ)) := ⟨by rw [Rat.isSquare_iff]; decide +kernel⟩

/-- `x` in `ℚ(x)`: radicands are rational (v2, review M-2). -/
def xq : Lvl 0 := Lvl.x 0

/-- `d = 4` is a square: no `Field (QF 4)` instance can be built (its `Fact` is false). -/
example : IsSquare (4 : ℚ) := ⟨2, by norm_num⟩

def tag {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : G0KInput K} :
    G0KResult i → String
  | .integral .. => "integral"
  | .refused .noCertificate => "refused noCertificate"
  | .refused .certificateRejected => "refused certificateRejected"
  | .refused .sourceMismatch => "refused sourceMismatch"
  | .refused .noIntegral => "refused noIntegral"
  | .refused .integralRejected => "refused integralRejected"

/-- `ℚ(i)` (from the draft's Part R section, which is in `Test/QuadraticConst.lean`). -/
abbrev Ki := QF (-1)
def ii : Ki := QF.ω (-1)

/-! ### Part G: path tests (hand-written witnesses: stand-ins for the producer) -/

/-- A producer that always returns `w`. -/
def P {K : Type} [Field K] [DecidableEq K] [CharZero K] (w : G0KWitness K) :
    G0KInput K → Option (G0KWitness K) := fun _ => some w

-- (1) `∫ dx/√(3x² + 2)` over `ℚ(√3)`: the point at infinity, `t = y − √3·x`.
section S3
abbrev K3 := QF 3
def r3 : K3 := QF.ω 3
def t : LvlK K3 0 := LvlK.x 0
def c3 (q : K3) : LvlK K3 0 := LvlK.const q
def X1 : LvlK K3 0 := (2 - t ^ 2) / (2 * c3 r3 * t)
def Y1 : LvlK K3 0 := (t ^ 2 + 2) / (2 * t)
def inp1 : G0KInput K3 :=
  { n := 2, a := 3 * xq ^ 2 + 2, coord := [-(c3 r3) * t, 1],
    src := { steps := [], f := .inv .y }, f := Y1⁻¹ }
def cert1 : IntegralCert K3 := { v := 0, logs := [(⟨0, -1/3⟩, CPolynomial.X)] }
def w1 : G0KWitness K3 := { X := X1, Y := Y1, integral := some cert1 }
#guard checkParamK inp1 w1
#guard checkSrcK inp1 w1
#guard gOfK inp1 w1 == c3 ⟨0, -1/3⟩ / t
#guard tag (rischG0K (P w1) inp1) == "integral"
end S3

-- (2) `∫ dx/(x·√(3x² + 2))`: its residues are `±1/√2`, outside `ℚ(√3)`.
section S2
abbrev K2 := QF 2
def r2 : K2 := QF.ω 2
def t2 : LvlK K2 0 := LvlK.x 0
def c2 (q : K2) : LvlK K2 0 := LvlK.const q
-- Over `ℚ(√2)`, the point `(0, √2)`: `t = (y − √2)/x`.
def X2 : LvlK K2 0 := -(2 * c2 r2 * t2) / (t2 ^ 2 - 3)
def Y2 : LvlK K2 0 := -(c2 r2 * (t2 ^ 2 + 3)) / (t2 ^ 2 - 3)
def inp2 : G0KInput K2 :=
  { n := 2, a := 3 * xq ^ 2 + 2, coord := [-(c2 r2) / t2, 1 / t2],
    src := { steps := [], f := .inv (.mul .x .y) }, f := (X2 * Y2)⁻¹ }
def cert2 : IntegralCert K2 := { v := 0, logs := [(⟨0, 1/2⟩, CPolynomial.X)] }
def w2 : G0KWitness K2 := { X := X2, Y := Y2, integral := some cert2 }
#guard checkParamK inp2 w2
#guard checkSrcK inp2 w2
#guard tag (rischG0K (P w2) inp2) == "integral"
end S2

section S2b
-- The same integrand over `ℚ(√3)` (point at infinity): the producer finds no certificate…
def inp2b : G0KInput K3 := { inp1 with src := { steps := [], f := .inv (.mul .x .y) },
                                       f := (X1 * Y1)⁻¹ }
#guard tag (rischG0K (P { w1 with integral := none }) inp2b) == "refused noIntegral"
-- …and a forged one (`√3/2 · log t`, the `ℚ(√2)` answer's shape) is rejected.
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [(⟨0, 1/2⟩, CPolynomial.X)] } })
  inp2b) == "refused integralRejected"
end S2b

-- (3) `∫ dx/√(−4x² − 9)` over `ℚ(i)` (no real points): `t = y − 2i·x`.
section Si
def ti : LvlK Ki 0 := LvlK.x 0
def ci (q : Ki) : LvlK Ki 0 := LvlK.const q
def X3 : LvlK Ki 0 := (-9 - ti ^ 2) / (4 * ci ii * ti)
def Y3 : LvlK Ki 0 := (ti ^ 2 - 9) / (2 * ti)
def inp3 : G0KInput Ki :=
  { n := 2, a := -4 * xq ^ 2 - 9, coord := [-(2 * ci ii) * ti, 1],
    src := { steps := [], f := .inv .y }, f := Y3⁻¹ }
def w3 : G0KWitness Ki :=
  { X := X3, Y := Y3, integral := some { v := 0, logs := [(⟨0, 1/2⟩, CPolynomial.X)] } }
#guard checkParamK inp3 w3
#guard tag (rischG0K (P w3) inp3) == "integral"
end Si

-- (4) `K = ℚ` (honest control: the generic run over `ℚ`): `∫ dx/√(x² + 1)`.
section SQ
def tq : LvlK ℚ 0 := LvlK.x 0
def inp4 : G0KInput ℚ :=
  { n := 2, a := xq ^ 2 + 1, coord := [-tq, 1], src := { steps := [], f := .inv .y },
    f := ((tq ^ 2 + 1) / (2 * tq))⁻¹ }
def w4 : G0KWitness ℚ :=
  { X := (1 - tq ^ 2) / (2 * tq), Y := (tq ^ 2 + 1) / (2 * tq),
    integral := some { v := 0, logs := [(-1, CPolynomial.X)] } }
#guard tag (rischG0K (P w4) inp4) == "integral"
end SQ

-- (5) A rational pole as the point (v2, review M-1): Rubi line 2064,
-- `∫ (5 − x)/((2x + 3)²·√(3x² + 2)) dx` over `ℚ(√35)`, the point `(−3/2, √35/2)` over the pole
-- (`r(−3/2) = 35/4`), `t = (y − √35/2)/(x + 3/2)`. v1's prototype refused it ("no candidate K").
-- Witness data from the reviewer's untrusted generator (`~/scratch/review-adr12/scripts/
-- cert2064.py`); checked here by the draft's own run.
section S35
abbrev K35 := QF 35
def r35 : K35 := QF.ω 35
def t35 : LvlK K35 0 := LvlK.x 0
def c35 (q : K35) : LvlK K35 0 := LvlK.const q
def X35 : LvlK K35 0 := (-3 * t35 ^ 2 - 2 * c35 r35 * t35 - 9) / (2 * t35 ^ 2 - 6)
def Y35 : LvlK K35 0 := (-(c35 r35) * t35 ^ 2 - 18 * t35 - 3 * c35 r35) / (2 * t35 ^ 2 - 6)
def src35 : XYExpr := .mul (.add (.rat 5) (.neg .x)) (.inv (.mul (.pow (.add (.mul (.rat 2) .x) (.rat 3)) 2) .y))
def inp35 : G0KInput K35 :=
  { n := 2, a := 3 * xq ^ 2 + 2,
    coord := [-(c35 ⟨0, 1/2⟩) / (t35 + 3/2), 1 / (t35 + 3/2)],
    src := { steps := [], f := src35 }, f := (5 - X35) / ((2 * X35 + 3) ^ 2 * Y35) }
/-- `v = (−455t² − 117√35·t − 312)/(4900t + 1260√35)`, `41√35/1225 · log(35√35·t + 315)`. -/
def v35 : LvlK K35 0 :=
  (-455 * t35 ^ 2 - 117 * c35 r35 * t35 - 312) / (4900 * t35 + 1260 * c35 r35)
def cert35 : IntegralCert K35 :=
  { v := (show Frac K35 from v35).1,
    logs := [(⟨0, 41/1225⟩, CPolynomial.C (⟨315, 0⟩ : K35) +
                             CPolynomial.C (⟨0, 35⟩ : K35) * CPolynomial.X)] }
def w35 : G0KWitness K35 := { X := X35, Y := Y35, integral := some cert35 }
#guard checkParamK inp35 w35
#guard checkSrcK inp35 w35
#guard tag (rischG0K (P w35) inp35) == "integral"
-- the conjugate log coefficient, and the certificate without its rational part: rejected
#guard tag (rischG0K (P { w35 with integral := some { cert35 with
  logs := [(⟨0, -41/1225⟩, CPolynomial.C (⟨315, 0⟩ : K35) +
                           CPolynomial.C (⟨0, 35⟩ : K35) * CPolynomial.X)] } }) inp35) ==
  "refused integralRejected"
#guard tag (rischG0K (P { w35 with integral := some { cert35 with v := 0 } }) inp35) ==
  "refused integralRejected"
end S35

/-! ### Degenerate rows (checklist item 2) -/
section Deg
#guard tag (rischG0K (fun _ => none) inp1) == "refused noCertificate"
-- `n = 0`
#guard tag (rischG0K (P w1) { inp1 with n := 0 }) == "refused certificateRejected"
-- **forgery (rule 9b):** `n = 0`, `a = 1`, a constant `X = 5`, `Y = t`, `coord = [0, 1]`, source
-- `y`, stored `t`. Every other clause holds (`Y⁰ = 1 = a(X)`, `0·1 + 1·Y = t`, `degX 5 = 0 = n`)
-- and `g = t·X′ = 0` has the empty certificate, so without `1 ≤ n` the run would answer
-- `integral` for an arbitrary `y` (kills mutant Q8).
#guard tag (rischG0K (P { X := 5, Y := t, integral := some { v := 0, logs := [] } })
  { n := 0, a := 1, coord := [0, 1], src := { steps := [], f := .y }, f := t }) ==
  "refused certificateRejected"
-- a constant `X`
#guard tag (rischG0K (P { w1 with X := 1 }) inp1) == "refused certificateRejected"
-- `Y` off by a factor 2 (`Y² ≠ a(X)`)
#guard tag (rischG0K (P { w1 with Y := 2 * Y1 }) inp1) == "refused certificateRejected"
-- `Y` with the wrong sign: `Y² = a(X)` holds, the coordinate does not
#guard tag (rischG0K (P { w1 with Y := -Y1 }) inp1) == "refused certificateRejected"
-- the conjugate embedding in the coordinate (`t = y + √3·x`)
#guard tag (rischG0K (P w1) { inp1 with coord := [c3 r3 * t, 1] }) ==
  "refused certificateRejected"
-- the coordinate holds but `Y² ≠ a(X)`: the parametrization of `3x² + 5`, not of `3x² + 2`
-- (kills mutant Q1)
#guard tag (rischG0K (P { w1 with X := (5 - t ^ 2) / (2 * c3 r3 * t), Y := (t ^ 2 + 5) / (2 * t) })
  inp1) == "refused certificateRejected"
-- a source with a step (M1 has none)
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [⟨.log, .x⟩], f := .inv .y } }) ==
  "refused sourceMismatch"
-- a source naming a generator
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [], f := .gen 0 } }) ==
  "refused sourceMismatch"
-- a generator with the stored integrand `0` (kills mutant Q7: `gen` read as `0`)
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [], f := .gen 0 }, f := 0 }) ==
  "refused sourceMismatch"
-- an inverse of zero in the source (`1/(y − y)`)
#guard tag (rischG0K (P w1) { inp1 with src := { steps := [], f := .inv (.add .y (.neg .y)) } }) ==
  "refused sourceMismatch"
-- a stored integrand that is not the source in `t`
#guard tag (rischG0K (P w1) { inp1 with f := Y1 }) == "refused sourceMismatch"
-- the zero integrand: `integral`, with the empty certificate
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [] } })
  { inp1 with src := { steps := [], f := .rat 0 }, f := 0 }) == "integral"
-- a certificate with `G = 0`
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [(⟨0, -1/3⟩, 0)] } }) inp1) ==
  "refused integralRejected"
-- the empty certificate for a nonzero integrand
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [] } }) inp1) ==
  "refused integralRejected"
-- the conjugate coefficient (`+√3/3`): wrong
#guard tag (rischG0K (P { w1 with integral := some { v := 0, logs := [(⟨0, 1/3⟩, CPolynomial.X)] } })
  inp1) == "refused integralRejected"
-- a radicand that is a square over `K` (`3x² = (√3·x)²`): the attempted witness `X = t` has
-- degree 1, and a degree-2 one cannot satisfy the coordinate
#guard tag (rischG0K (P { w1 with X := t, Y := c3 r3 * t })
  { inp1 with a := 3 * xq ^ 2, coord := [0, c3 ⟨0, 1/3⟩] }) == "refused certificateRejected"
-- **an irrational radicand (v2, review M-2):** unrepresentable, since `a : Lvl 0 = ℚ(x)`. Its v1
-- forgery (P1: `y² = x² + √3` with the source `1/y`) now needs `Y² = X² + 3` or a different `a`;
-- a witness for `x² + √3` is rejected against the nearest rational radicand `x² + 3`:
def wP1 : G0KWitness K3 :=
  { X := (c3 r3 - t ^ 2) / (2 * t), Y := (t ^ 2 + c3 r3) / (2 * t),
    integral := some { v := 0, logs := [(-1, CPolynomial.X)] } }
def inpP1 : G0KInput K3 :=
  { n := 2, a := xq ^ 2 + 3, coord := [-t, 1], src := { steps := [], f := .inv .y },
    f := ((t ^ 2 + c3 r3) / (2 * t))⁻¹ }
#guard tag (rischG0K (P wP1) inpP1) == "refused certificateRejected"
-- `ofQ` reads the coefficients in `K` (not the zero map, not `x ↦ 0`)
#guard (ofQ (3 * xq ^ 2 + 2) : LvlK K3 0) == 3 * t ^ 2 + 2
#guard (ofQ (xq⁻¹) : LvlK K3 0) == t⁻¹
end Deg

/-! ### Statement-level controls (v2, review H-1)

Each mutant of the run that v1's K1 could not see makes v2's K1 false: the run would answer
`integral` with a certificate whose identity fails in `K(t)`, hence (by `checkIntegral_complete`
and the injective, derivation-compatible `ρ`) in every realization. The guards check the `K(t)`
side; `ρ`'s part is K1's proof (S3). -/
section StmtControls
-- Q5 (skip `checkIntegral`): the conjugate coefficient's identity is false in `K(t)`.
#guard !checkIntegral (show Frac K3 from gOfK inp1 w1).1
  { v := 0, logs := [(⟨0, 1/3⟩, CPolynomial.X)] }
-- Q6 (no `X′` factor, `g := f`), the run Q6 accepts (re-review L-2): source `y`, stored
-- `f = Y1 = t/2 + 1/t`. `v = t²/4`, `log t` certifies `f`, so Q6 answers `integral` with it, but it
-- does not certify `g = Y1·X1′`, so v2's `Holds` is false.
def inpQ6 : G0KInput K3 := { inp1 with src := { steps := [], f := .y }, f := Y1 }
def vQ6 : LvlK K3 0 := t ^ 2 / 4
def certQ6 : IntegralCert K3 := { v := (show Frac K3 from vQ6).1, logs := [(1, CPolynomial.X)] }
#guard checkIntegral (show Frac K3 from inpQ6.f).1 certQ6 &&
  !checkIntegral (show Frac K3 from gOfK inpQ6 w1).1 certQ6
-- Its honest control: the certificate of `g = −(t² + 2)²/(4√3·t³)`,
-- `v = −√3(t⁴ − 4)/(24t²)`, `−(1/√3)·log t`, is accepted by the run; `certQ6` is rejected by it.
def vQ6g : LvlK K3 0 := c3 ⟨0, -1/24⟩ * (t ^ 4 - 4) / t ^ 2
def certQ6g : IntegralCert K3 :=
  { v := (show Frac K3 from vQ6g).1,
    logs := [(⟨0, -1/3⟩, CPolynomial.X)] }
#guard checkIntegral (show Frac K3 from gOfK inpQ6 w1).1 certQ6g
#guard tag (rischG0K (P { w1 with integral := some certQ6g }) inpQ6) == "integral"
#guard tag (rischG0K (P { w1 with integral := some certQ6 }) inpQ6) == "refused integralRejected"
-- Q9 (skip `checkSrcK`): stored `f = y` (not the source `1/y`); its certificate certifies `y·X′`,
-- and K1's identity would equate `1/y` with `∫ y`; the source in `t` is not the stored `f`:
#guard toTK w1 (.inv .y) != some Y1
-- X2 (`agree` deleted): with `√3 ↦ −√3` on the `ev` side only, `ρ(X) = −x`, so `ρ(t)′` changes
-- sign and the transported identity reads `g = −(v′ + Σ…)`: false in `K(t)` for `g ≠ 0`.
#guard !checkIntegral (show Frac K3 from -gOfK inp1 w1).1 cert1
-- Q4 / Q7 (no `steps = []`, `gen ↦ 0`): v2's `Holds` requires `steps = []` and no generator.
#guard (XYExpr.gen 0).hasGen && !(XYExpr.inv .y).hasGen && !src35.hasGen
end StmtControls

end Risch.G0K.Tests
