import Risch

/-!
# ADR 0039 M0: sanity tests and controls for D1–D4 (S1–S5, S8, S12)

Part 1's draft tests (ADR 0039 Appendix B) for the definitions merged at M0, with the re-check's
M0 notes: `QNone` (a sound reader that is not lawful, the completeness law's control) lives here,
not in `Risch/` (L-1); the `#guard_msgs` text is toolchain-sensitive (L-2, noted below). D5's
tests (`rootOkC_ofQ`) come with D5 at M1.
-/

namespace Risch.S2.T
open Risch Risch.Run Risch.S2

def frameL {K : Type} [Field K] [CharZero K] [ConstSpan K] (F : List K) (a : K) : List ℚ :=
  List.ofFn (ConstSpan.frame F a)

/-- **Rank check (v2, review L-1):** two frames are ℚ-linearly independent iff some 2×2 minor is
nonzero (no `q` with `b = q·a` or `a = q·b`). -/
def indep2 (a b : List ℚ) : Bool :=
  (List.range a.length).any fun i => (List.range a.length).any fun j =>
    a.getD i 0 * b.getD j 0 != a.getD j 0 * b.getD i 0

/-! ## D1 on `ℚ` (through `ConstCoords`) -/
#guard frameL ([] : List ℚ) (3 / 4) == [3 / 4]
#guard frameL ([1 / 2] : List ℚ) 0 == [0]

/-! ## D2/D3 on `ℚ(c)` -/
abbrev c : QT 0 := cvar 0 0
abbrev F1 : List (QT 0) := [c, 1 / (c + 1)]

-- `ℚ`-linear on the span
#guard frameL F1 (2 * c) == (frameL F1 c).map (2 * ·)
#guard frameL F1 (c + 1 / (c + 1)) == List.zipWith (· + ·) (frameL F1 c) (frameL F1 (1 / (c + 1)))
#guard frameL F1 (c - 3 * (1 / (c + 1))) ==
  List.zipWith (· - ·) (frameL F1 c) ((frameL F1 (1 / (c + 1))).map (3 * ·))
-- injective on the span: independent elements get ℚ-independent frames (a nonzero 2×2 minor;
-- v2, review L-1), `0` gets `0`
#guard indep2 (frameL F1 c) (frameL F1 (1 / (c + 1)))
#guard (frameL F1 (c - c)).all (· == 0)
-- the rank check has teeth: proportional frames (`c` and `2c`) are not independent
#guard !indep2 (frameL F1 c) (frameL F1 (2 * c))
-- degenerate families: empty, zero element, a constant
#guard (frameL ([] : List (QT 0)) 0).all (· == 0)
#guard frameL [(5 : QT 0)] 5 == (frameL [(5 : QT 0)] 1).map (5 * ·)
#guard (frameL [(0 : QT 0)] 0).all (· == 0)
-- a rational constant `c` is NOT a rational number: the frame tells `c` from `1`
#guard frameL [c, 1] c != frameL [c, 1] 1

/-! ## L-4 (v2): `QT` is a `def`, so `ConstSpan` is an instance on `QT k`, not on the tower levels

**Toolchain note (ADR 0039 Part 1 re-check, L-2):** the `#guard_msgs` below pins Lean's
"failed to synthesize" text as printed by the pinned toolchain (Lean 4.35). A toolchain bump may
change the wording; then update the expected text, keeping what it checks: synthesis of
`ConstSpan (Lvl 2)` **fails**. -/
#synth ConstSpan (QT 2)
/--
error: failed to synthesize
  ConstSpan (Lvl 2)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth ConstSpan (Lvl 2)

/-! ## Two indeterminates `ℚ(c₁, c₂)` -/
abbrev c1 : QT 1 := cvar 1 0
abbrev c2 : QT 1 := cvar 1 1
abbrev F2 : List (QT 1) := [c1, c2, c1 * c2]
#guard c1 != c2
#guard frameL F2 (c1 + c2) == List.zipWith (· + ·) (frameL F2 c1) (frameL F2 c2)
-- pairwise ℚ-independent frames (v2, L-1: a rank check, not "frames differ")
#guard indep2 (frameL F2 c1) (frameL F2 c2) && indep2 (frameL F2 c2) (frameL F2 (c1 * c2)) &&
  indep2 (frameL F2 c1) (frameL F2 (c1 * c2))
#guard !indep2 (frameL F2 c1) (frameL F2 (3 * c1))

-- nested coefficients of positive degree (`c₂·c₁²`: the coefficient `c₁²` must be framed with its
-- own degree; the mutant that frames only constant coefficients maps it to `0`)
#guard (frameL [c2 * c1 ^ 2] (c2 * c1 ^ 2)).any (· != 0)
#guard frameL [c2 * c1 ^ 2, c2 * c1] (c2 * c1 ^ 2) != frameL [c2 * c1 ^ 2, c2 * c1] (c2 * c1)

/-! ## D4: the reader (today's `lvlToRat` on `ℚ(c)` = `Lvl 0`) -/
#guard ToRat.toRat? ((3 / 4 : ℚ) : QT 0) == some (3 / 4)
#guard ToRat.toRat? c == none
#guard ToRat.toRat? (c / c) == some 1
#guard ToRat.toRat? (c1 * c2) == none

/-! ## D4 on `NF P`: `√2` is not rational, `3/4` is -/
open Risch.GC Risch.NumField CompPoly in
def m2 : PQ := ofList [-2, 0, 1]
open Risch.GC Risch.NumField CompPoly in
abbrev P2 := nfParams m2 (by decide +kernel)
open Risch.NumField in
#guard nfToRat (NF.gen : NF P2) == none
open Risch.NumField in
#guard nfToRat ((3 : NF P2) / 4) == some (3 / 4)
open Risch.NumField in
#guard nfToRat (NF.gen * NF.gen : NF P2) == some 2

/-! ## S1: the `ConstCoords` fields keep a `ConstSpan` instance -/
#synth ConstSpan ℚ
example (d : ℚ) [Fact (¬ IsSquare d)] : ConstSpan (QF d) := inferInstance
example (a b : ℚ) [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] : ConstSpan (BQ a b) :=
  inferInstance
open Risch.NumField in
example {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] :
    ConstSpan (NF P) := inferInstance

/-! ## The completeness law is needed (moved from `Risch/` at M0; re-check L-1) -/

/-- **The completeness law is needed (v2, review M-2): a sound reader that is not complete.** On a
type synonym of `ℚ` the reader that answers `none` everywhere is sound but not `ToRatLawful`; with it
`intLimFrom` would answer a false `.no` at `c = 1`. Refuted here, so a `ratCast := True` mutant
(CP7) breaks this proof. -/
def QNone : Type := ℚ
instance : Field QNone := inferInstanceAs (Field ℚ)
instance : CharZero QNone := inferInstanceAs (CharZero ℚ)
instance : ToRat QNone := ⟨fun _ => none⟩

theorem qNone_sound : ∀ (a : QNone) (q : ℚ), ToRat.toRat? a = some q → a = (q : QNone) :=
  fun _ _ h => by cases h

theorem qNone_not_lawful : ¬ ToRatLawful QNone := fun h => by
  have := h.ratCast 1
  cases this

/-! ## Statements -/
example : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := evalQT_zero_none
-- S7's hypothesis is dependence itself (v2, M-4): a nonzero value, and an injective family of
-- transcendentals that is dependent
example : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 1 := evalQT_one_none
example : ¬ ∃ ρ : QT 1 →+* QT 0, ρ (cvar 1 0) = cvar 0 0 ∧ ρ (cvar 1 1) = cvar 0 0 ^ 2 :=
  evalQT_square_none
-- the completeness law is needed (v2, M-2): a sound reader that is not lawful
example : ¬ ToRatLawful QNone := qNone_not_lawful
-- S5 (v2): the fraction reader is lawful over a lawful one
example : ToRatLawful (Frac (Lvl 0)) := toRatLawful_frac
-- S4: the lawful level reader
example (n : ℕ) : ToRatLawful (Lvl n) := inferInstance
-- S2, S3 (proved at M0) through the instance on `ℚ(c)`
example (F : List (QT 0)) (c : Fin F.length → ℚ)
    (h : ConstSpan.frame F (∑ i, (c i : QT 0) * F.get i) = 0) : ∑ i, (c i : QT 0) * F.get i = 0 :=
  ConstSpan.frame_inj F c h
-- S12 (proved at M0)
open Risch.NumField in
example {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (a : NF P) (q : ℚ) :
    nfToRat a = some q ↔ a = (q : NF P) := nfToRat_lawful a q

end Risch.S2.T
