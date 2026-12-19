import Risch.Analytic.Coverage2P
import Risch.Sturm.Isolate
import Risch.GC.C6c.SemSound5
import Risch.AlgC.M3.CompleteM3

/-!
# ADR 0068, stage AC-4 part 1: interval readings for class C's runs (frozen draft v1, for sign-off)

Part 1 of AC-4 (the lead, 2026-12-19): P1 (the runs' interval readings), P2 (existence of the branch), P4 (real
branches, and the positive root of `wⁿ = T` where `T > 0`) and P6 (the intervals computed: Sturm cells of `D·den`,
`D` from a checked separability witness). P5 (the real form) is part 2; P3 (reading back through C7a's forms) waits
for C7a.

Definitions for sign-off: D-B (bivariate arithmetic, executable), D-SW `SepWit`, `sepRes`, `checkSep`,
D-GAP `Gap`, `gapsOf`, `Gap.sample`, `Gap.set`, `cellRoot`, D-IV `ac4Gaps`.
Statements for sign-off: AC4-W, AC4-G, AC4-S, AC4-E, AC4-N, AC4-M (three instances each), AC4-R, AC4-RX, AC4-P.
Proofs are `sorry` here; the tests below are proved from the statements or are `#guard`s.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC4

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.AlgC Risch.GC Risch.AlgC.M2 Risch.Sturm
open CompPoly

/-! ## D-B. Polynomials in `y` with coefficients in `ℚ[x]` (executable; lists, lowest degree first) -/

/-- Sum, coefficientwise. -/
def bAdd : List PQ → List PQ → List PQ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: bAdd p q

/-- Product by one coefficient. -/
def bScale (c : PQ) (p : List PQ) : List PQ := p.map (c * ·)

/-- Product (schoolbook). -/
def bMul : List PQ → List PQ → List PQ
  | [], _ => []
  | a :: p, q => bAdd (bScale a q) (0 :: bMul p q)

/-- Derivative in `y`. -/
def bDer (p : List PQ) : List PQ :=
  (p.drop 1).zipIdx.map fun (c, i) => CPolynomial.C ((i + 1 : ℕ) : ℚ) * c

/-- The curve's polynomial `yⁿ + Σ lowᵢ yⁱ` as a list. -/
def curveList (C : Curve) : List PQ := (List.range C.n).map (fun i => C.low.getD i 0) ++ [1]

/-! ## D-SW. Separability witnesses -/

/-- **D-SW.** A separability witness: `A`, `B ∈ ℚ[x][y]`. Only these are supplied (rule 9c); `D` is computed. -/
structure SepWit where
  A : List PQ
  B : List PQ

/-- `A·f + B·f_y`, computed from the curve and the witness. -/
def sepRes (C : Curve) (w : SepWit) : List PQ :=
  bAdd (bMul w.A (curveList C)) (bMul w.B (bDer (curveList C)))

/-- **checkSep.** Accepts when `A·f + B·f_y` is a nonzero polynomial `D` in `x` alone (every coefficient of `y¹`,
`y²`, … is zero); returns `D`. -/
def checkSep (C : Curve) (w : SepWit) : Option PQ :=
  match sepRes C w with
  | [] => none
  | d :: rest => if d != 0 && rest.all (· == 0) then some d else none

/-! ## D-GAP. The open intervals between consecutive real roots, from Sturm cells -/

/-- The real root of `E` in a cell (the point itself, or the unique root of an open cell; `0` if none). -/
def cellRoot (E : PQ) (c : Cell) : ℝ :=
  open Classical in
  if h : ∃ x ∈ c.set, (toR E).eval x = 0 then h.choose else 0

/-- **D-GAP.** A gap: between the roots of two consecutive cells (`none`: unbounded on that side). -/
structure Gap where
  lo : Option Cell
  hi : Option Cell
  deriving DecidableEq, Repr

/-- The gaps of a cell list: before the first, between consecutive cells, after the last (`[⟨none, none⟩]` if no
cell). -/
def gapsOf : List Cell → List Gap
  | [] => [⟨none, none⟩]
  | c :: cs => ⟨none, some c⟩ :: (List.zip (c :: cs) cs).map (fun (a, b) => ⟨some a, some b⟩) ++
      [⟨some ((c :: cs).getLast (List.cons_ne_nil _ _)), none⟩]

/-- The cell's bound facing a gap above it (its upper end) and below it (its lower end). -/
def cellUpper : Cell → ℚ | .pt r => r | .ivl _ u => u
def cellLower : Cell → ℚ | .pt r => r | .ivl l _ => l

/-- **Gap.sample.** A rational point of the gap (computable; printed and used as the base point `t₀`). -/
def Gap.sample (g : Gap) : ℚ :=
  match g.lo, g.hi with
  | none, none => 0
  | none, some b => cellLower b - 1
  | some a, none => cellUpper a + 1
  | some a, some b => (cellUpper a + cellLower b) / 2

/-- **Gap.set.** The gap's real points: strictly between the two cells' roots. -/
def Gap.set (E : PQ) (g : Gap) : Set ℝ :=
  {x | (∀ a, g.lo = some a → cellRoot E a < x) ∧ (∀ b, g.hi = some b → x < cellRoot E b)}

/-- **D-IV.** AC-4's intervals for an input and a separability witness: the gaps of `D·den`'s Sturm cells. `none`
when the witness is refused or `D·den = 0`. -/
def ac4Gaps (inp : AlgInput) (w : SepWit) : Option (PQ × List Gap) := do
  let D ← checkSep inp.C w
  let E := D * inp.den
  if E == 0 then none else some (E, gapsOf (isolate E))

/-! ## Statements -/

/-- **AC4-W.** A checked witness gives separable fibres wherever `D ≠ 0`. -/
theorem checkSep_sound {C : Curve} {w : SepWit} {D : PQ} (h : checkSep C w = some D) {z : ℂ}
    (hz : polyFn D z ≠ 0) : (fibreC C z).Separable := by
  sorry

/-- **AC4-G.** The gaps of a nonzero `E`: each is an open, preconnected set containing its sample, with no real zero
of `E`; and every real non-zero of `E` lies in a gap. -/
theorem gaps_spec {E : PQ} (hE : E ≠ 0) :
    (∀ g ∈ gapsOf (isolate E), IsOpen (g.set E) ∧ IsPreconnected (g.set E) ∧ ((g.sample : ℚ) : ℝ) ∈ g.set E ∧
      ∀ t ∈ g.set E, (toR E).eval t ≠ 0) ∧
    ∀ t : ℝ, (toR E).eval t ≠ 0 → ∃ g ∈ gapsOf (isolate E), t ∈ g.set E := by
  sorry

/-- **AC4-S (P1, P2, P6).** On each computed gap, through each root `c` of the fibre at the gap's sample point: a
branch continued along the gap, and for an `integral` answer holding in every realization, one antiderivative of
`gFn inp Y` on the whole gap, differing from the answer's formula by constants across `exclAlg` (AC-2a-P-S's
conclusion). -/
theorem interval_gap {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      let Z := exclAlg a Y (g.set E)
      (∀ x ∈ g.set E, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) Z ℓ →
          (∀ t ∈ g.set E \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
          ∀ t₁ ∈ g.set E \ Z, ∀ t₂ ∈ g.set E \ Z,
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  sorry

/-- **AC4-E.** Continuous logarithms exist along every branch continued along a computed gap (non-vacuity of
AC4-S's `ℓ`). -/
theorem logs_exist_gap {inp : AlgInput} (a : AlgAntider2) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ∃ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ := by
  sorry

/-- **AC4-N.** For a `notElementary` answer holding in every realization: on each computed gap, along any branch
continued along it, no function elementary on the gap is an antiderivative of `gFn inp Y`. -/
theorem notElementary_gap {inp : AlgInput}
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.notElementary : AlgResult2 inp).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  sorry

/-- **AC4-M.** The instances: milestone 3, milestone 4 and `integrateMC0` (C7a's three runs), `integral` and
`notElementary`. -/
theorem interval_gap_M3 {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h3 : Risch.AlgC.M3.integrateM3 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  sorry

theorem interval_gap_M4 {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h4 : Risch.AlgC.M4.P8.integrateM4 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  sorry

theorem interval_gap_MC0 {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h0 : Risch.GC.C6c.integrateMC0 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  sorry

theorem notElementary_gap_runs {inp : AlgInput}
    (hr : Risch.AlgC.M3.integrateM3 inp = .notElementary ∨ Risch.AlgC.M4.P8.integrateM4 inp = .notElementary ∨
      Risch.GC.C6c.integrateMC0 inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z := by
  sorry

/-- **AC4-R (P4).** A branch continued along a preconnected set of separable fibres that is real at one point is real
on the whole set (the curve has rational coefficients). -/
theorem branchAlong_real {C : Curve} {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hsep : ∀ t ∈ J, (fibreC C t).Separable) {Y : ℂ → ℂ} (hY : BranchAlong C J Y) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hre : (Y t₀).im = 0) : ∀ t ∈ J, (Y t).im = 0 := by
  sorry

/-- **AC4-RX.** Through every real root at a point of the set, a real branch along it. -/
theorem real_branch_exists (inp : AlgInput) (hv : inp.C.Valid = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) (hsep : ∀ t ∈ J, (fibreC inp.C t).Separable) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {c : ℝ}
    (hc : (fibreC inp.C t₀).IsRoot (c : ℂ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ Y t₀ = c ∧ ∀ t ∈ J, (Y t).im = 0 := by
  sorry

/-- **AC4-P (P4, form 3 at the input's level).** On `wⁿ = T`, along a preconnected open set where `T > 0`, the
positive real root `t ↦ T(t)^(1/n)` is a continued branch. (C7a's form 3 reads `y = w/Q`; that read-back is P3.) -/
theorem positive_root_along {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hpos : ∀ t ∈ J, 0 < (toR T).eval t) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C J Y ∧ ∀ t ∈ J, Y t = (((toR T).eval t) ^ ((1 : ℝ) / inp.C.n) : ℝ) := by
  sorry

end Risch.Analytic.AC4
