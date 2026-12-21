import Risch.Analytic.Coverage4c
import Risch.Analytic.Coverage4d

/-!
# ADR 0068 step (1), EP: continuity at the computed intervals' endpoints (frozen draft, proofs `sorry`)

At a finite endpoint `a` of one of AC-4's computed gaps, where the integrand has an integrable singularity (or none),
every antiderivative on the gap has a one-sided limit at `a`, and the definite integral from `a` is its difference.
Integrability is certified by **`checkEnd`** (new trusted check, witnesses only, exact arithmetic, no gcds):

* an annihilating polynomial `G(x, Z) = Σ cₖ(x) Zᵏ` of the integrand `f = num(y)/den`, checked by the identity
  `Σₖ cₖ·num(y)ᵏ·den^(n−k) = H·curve` in `ℚ[x][y]` (`H` a witness);
* a polynomial `s` with a simple root at `a` (`s ∣ E`, `u·s + v·s′ = 1`, a sign change of `s` across the cell, or
  `s(r) = 0` at a point cell `r`);
* multiplicities: `cₙ = s^d·q` with `u′·s + v′·q = 1` (so `q(a) ≠ 0`), and `cₖ = s^(jₖ)·qₖ` for `k < n`;
* the exponent test `d < jₖ + (n − k)` for every `k < n` with `cₖ ≠ 0`; then (Fujiwara's bound)
  `|f(t)| ≤ K·|t − a|^(−α)` near `a` with `α = maxₖ (d − jₖ)/(n − k) < 1`.

The user-level statements (EP-U3) take *any* antiderivative of the user's integrand on the gap, so they apply to
every route's reading (the class runs' AC-4/P3 readings, the routed G0 reading) unchanged.
-/

open Polynomial Filter Topology MeasureTheory Set
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC4.EP

open Risch Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.G0 Risch.GCRoute
  Risch.Analytic.AC4.P3
open CompPoly

/-! ## Generic analysis (EP-G, EP-F, EP-B) -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **EP-G (left endpoint).** An antiderivative on `(a, b)` of a function integrable on every `[a, c]` has a limit at
`a⁺`, and every integral from `a` is its difference. -/
theorem limit_left_of_integrable {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c) :
    ∃ L, Tendsto F (𝓝[>] a) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in a..c, f t = F c - L := by
  sorry

/-- **EP-G′ (right endpoint).** -/
theorem limit_right_of_integrable {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b) :
    ∃ L, Tendsto F (𝓝[<] b) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in c..b, f t = L - F c := by
  sorry

/-- **EP-F (Fujiwara's bound).** A root `z` of `Σ_{k ≤ n} cₖ zᵏ` with `cₙ ≠ 0` and `‖cₖ/cₙ‖ ≤ M^(n−k)` for `k < n`
satisfies `‖z‖ ≤ 2M`. -/
theorem fujiwara {n : ℕ} (c : ℕ → ℂ) (hn : c n ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k < n, ‖c k / c n‖ ≤ M ^ (n - k)) {z : ℂ} (hz : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = 0) :
    ‖z‖ ≤ 2 * M := by
  sorry

/-- **EP-B (left).** A growth bound `‖f t‖ ≤ K·(t − a)^(−α)` near `a⁺` with `α < 1`, and continuity on `(a, b)`, give
integrability on every `[a, c]`. -/
theorem integrable_left_of_bound {f : ℝ → V} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1) (hb : ∀ t ∈ Ioo a b, t - a < δ → ‖f t‖ ≤ K * (t - a) ^ (-α)) :
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c := by
  sorry

/-- **EP-B′ (right).** -/
theorem integrable_right_of_bound {f : ℝ → V} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1) (hb : ∀ t ∈ Ioo a b, b - t < δ → ‖f t‖ ≤ K * (b - t) ^ (-α)) :
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b := by
  sorry

/-! ## D-EC. The endpoint certificate and its check (trusted; for sign-off) -/

/-- **D-EC1.** Witnesses only (rule 9c): nothing here is problem data; `n`, the identity's left side and every
comparison are computed from the input, `E` and the cell. -/
structure EndCert where
  /-- `c₀, …, cₙ`: the annihilating polynomial `G(x, Z) = Σ cₖ Zᵏ`. -/
  G : List PQ
  /-- The quotient: `Σₖ cₖ·num(y)ᵏ·den^(n−k) = H·curve`. -/
  H : List PQ
  /-- A polynomial with a simple root at the endpoint. -/
  s : PQ
  /-- `E = s·sE`. -/
  sE : PQ
  /-- Bézout for `s`, `s′`: `su·s + sv·s′ = 1`. -/
  su : PQ
  sv : PQ
  /-- `cₙ = s^d·q`, with Bézout `qu·s + qv·q = 1`. -/
  d : ℕ
  q : PQ
  qu : PQ
  qv : PQ
  /-- `cₖ = s^(jₖ)·qsₖ` for `k < n`. -/
  j : List ℕ
  qs : List PQ

/-- `pᵏ` in `ℚ[x][y]`. -/
def bPow (p : List PQ) : ℕ → List PQ
  | 0 => [1]
  | k + 1 => bMul (bPow p k) p

/-- The identity's left side `Σₖ cₖ·den^(n−k)·num(y)ᵏ`, computed from the input and `G`. -/
def endLhs (inp : AlgInput) (G : List PQ) : List PQ :=
  let n := G.length - 1
  (List.range (n + 1)).foldr (fun k acc => bAdd (bScale (G.getD k 0 * inp.den ^ (n - k)) (bPow inp.num k)) acc) []

/-- `s` has a root in the cell: `s(r) = 0` at a point cell, a sign change across an open cell. -/
def rootInCell (s : PQ) : Cell → Bool
  | .pt r => s.eval r == 0
  | .ivl l u => decide (s.eval l * s.eval u < 0)

/-- **D-EC2 `checkEnd`.** Accepts when every witness checks and the exponent test holds. -/
def checkEnd (inp : AlgInput) (E : PQ) (c : Cell) (w : EndCert) : Bool :=
  let n := w.G.length - 1
  decide (1 ≤ n) && w.G.getLastD 0 != 0 &&
  (bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C)))).all (· == 0) &&
  E == w.s * w.sE && w.su * w.s + w.sv * CPolynomial.derivative w.s == 1 && rootInCell w.s c &&
  w.G.getLastD 0 == w.s ^ w.d * w.q && w.qu * w.s + w.qv * w.q == 1 &&
  w.j.length == n && w.qs.length == n &&
  (List.range n).all fun k =>
    w.G.getD k 0 == w.s ^ w.j.getD k 0 * w.qs.getD k 0 &&
    (w.G.getD k 0 == 0 || decide (w.d < w.j.getD k 0 + (n - k)))

/-! ## EP-W. `checkEnd`'s soundness (for sign-off) -/

/-- **EP-W.** If `checkEnd` accepts at one of a gap's end cells, then near that endpoint `a` (inside the gap) the
integrand, read at **any** root of the fibre, is bounded by `K·|t − a|^(−α)` with `α < 1`. -/
theorem checkEnd_bound {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) {c : Cell} (hc : g.lo = some c ∨ g.hi = some c) {cert : EndCert}
    (hce : checkEnd inp E c cert = true) :
    ∃ δ > 0, ∃ K α : ℝ, α < 1 ∧ ∀ Y : ℂ → ℂ, ∀ t ∈ g.set E, |t - cellRoot E c| < δ →
      (fibreC inp.C t).IsRoot (Y t) → ‖gFn inp Y t‖ ≤ K * |t - cellRoot E c| ^ (-α) := by
  sorry

/-! ## EP-A. `integrateMC`'s real reading at an endpoint (for sign-off) -/

/-- **EP-A (left endpoint).** AC4-MCR's real antiderivative has a limit at the gap's left endpoint, and every
integral from it is the difference. -/
theorem endpoint_left_MC {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ))
    {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert} (hce : checkEnd inp E cl cert = true) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn inp Y s).re = F t - L := by
  sorry

/-- **EP-A′ (right endpoint).** -/
theorem endpoint_right_MC {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ))
    {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert} (hce : checkEnd inp E cr cert = true) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), (gFn inp Y s).re = L - F t := by
  sorry

/-! ## EP-U3. The user's integrand (form 3), any antiderivative (for sign-off) -/

/-- **EP-U3 (left endpoint).** For a form-3 input (`p(x)^(k/n)`, `p > 0` on the gap) defined on the whole gap, and
**any** antiderivative `F` of the user's integrand there (from any route's reading): `F` has a limit at the left
endpoint, and every integral of the user's integrand from it is the difference. -/
theorem endpoint_left_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t)
    {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert} (hce : checkEnd inp E cl cert = true)
    {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t) :
    ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, realValAt s e = F t - L := by
  sorry

/-- **EP-U3′ (right endpoint).** -/
theorem endpoint_right_form3 {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t)
    {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert} (hce : checkEnd inp E cr cert = true)
    {F : ℝ → ℝ} (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t) :
    ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), realValAt s e = L - F t := by
  sorry

end Risch.Analytic.AC4.EP

/-! ## Tests (draft): `checkEnd` on hand-built certificates -/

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

end Risch.Analytic.AC4.EP.Tests
