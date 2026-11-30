import Risch.AlgC.Spec
import Risch.GCInt5b.Defs
import Risch.AlgC.M1.Scope

/-!
# ADR 0058 part B, stage B1: the answer type A-D2′ and the scope `S₂`

Signed off with part B v3 (2026-11-30): ADR 0058 part B Appendix A, B.1–B.2, verbatim.
* M2-D1 `S2`; A-D2′ `AlgAntider2`, A-D3′ `AlgResult2`, A-D5′ `AlgResult2.Holds` (with `blockVal`),
  A-S4′, A-D6′ `CompleteOn2`;
* `toR2` (milestone 1's answers as A-D3′ answers), M2-S0 `toR2_holds`, M2-S0b
  `completeOn2_of_completeOn`.
-/

universe u

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.NumField
open scoped Differential

/-! ## B.1 The scope -/

/-- **M2-D1 (v1 text). Milestone 2's scope `S₂`.** G5's curves, any residues (algebraic over ℚ:
the input is over ℚ), with or without a rational base point. A predicate on the input alone (R1). -/
def S2 (inp : AlgInput) : Prop := Risch.AlgC.M1.superM1 inp.C = true ∧ inp.den ≠ 0

/-! ## B.2 The answer type A-D2′ -/

/-- **A-D2′.** `v + Σ_b Σ_{μ_b(ρ) = 0} Σ_{(c, u) ∈ b} c(ρ)·log u(ρ)`. -/
structure AlgAntider2 where
  v : AElt
  blocks : List (PQ × List (PQ × AElt))
deriving Inhabited

/-- **A-D3′.** -/
inductive AlgResult2 (inp : AlgInput) where
  | integral (a : AlgAntider2)
  | notElementary
  | refused (why : AlgRefuse)
deriving Inhabited

section Meaning

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- A block's value: `Σ_{ρ ∈ roots μ} Σ_{(c, u)} c(ρ)·u(ρ)′/u(ρ)` in `L`. -/
noncomputable def blockVal (R : AlgReal inp Ck L) (b : PQ × List (PQ × AElt)) : L :=
  ∑ ρ ∈ rootsZ Ck b.1,
    (b.2.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum

/-- **A-D5′.** -/
def AlgResult2.Holds (R : AlgReal inp Ck L) : AlgResult2 inp → Prop
  | .integral a =>
      (∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1)) ∧
      R.kx 0 a.v.den ≠ 0 ∧
      (∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval 0 a.v)′ + (a.blocks.map (blockVal R)).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

set_option linter.unusedSectionVars false in
/-- **A-S4′.** -/
theorem holds2_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider2)
    (h : (AlgResult2.integral a : AlgResult2 inp).Holds R) :
    ∀ b ∈ a.blocks, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1) :=
  h.1

end Meaning

/-- **A-D6′.** -/
structure CompleteOn2 (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult2 inp) : Prop where
  sound : ∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (run inp).Holds R
  total : ∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why
  refused_of_invalid : ∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why
  refused_meaning : ∀ inp why, run inp = .refused why → why.Meaning S inp

/-- Milestone 1's answers as A-D3′ answers: the single `μ` becomes one block. -/
def toR2 {inp : AlgInput} : AlgResult inp → AlgResult2 inp
  | .integral a => .integral ⟨a.v, [(a.μ, a.logs)]⟩
  | .notElementary => .notElementary
  | .refused w => .refused w

/-- The roots of `z` are `{0}`. -/
lemma rootsZ_pX (Ck : Type u) [Field Ck] [CharZero Ck] : rootsZ Ck pX = {0} := by
  classical
  simp [rootsZ, toPoly_pX, Polynomial.map_X, Polynomial.roots_X]

/-- `z` at `ρ` is `ρ`. -/
lemma cval_pX {Ck : Type u} [Field Ck] [CharZero Ck] (ρ : Ck) : cval ρ pX = ρ := by
  simp [cval, toPoly_pX]

/-- **M2-S0 (v1 text).** On milestone 1's answers with `μ = z`, A-D5′ is A-D5. -/
theorem toR2_holds {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (r : AlgResult inp) (hμ : ∀ a, r = .integral a → a.μ = pX) :
    (toR2 r).Holds R ↔ r.Holds R := by
  cases r with
  | notElementary => exact Iff.rfl
  | refused w => exact Iff.rfl
  | integral a =>
    have ha : a.μ = pX := hμ a rfl
    simp only [toR2, AlgResult2.Holds, AlgResult.Holds, List.mem_singleton, forall_eq,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, blockVal, ha,
      rootsZ_pX, Finset.mem_singleton, forall_eq, Finset.sum_singleton, cval_pX]
    constructor
    · rintro ⟨⟨hm, hi⟩, hv, hl, hg⟩
      exact ⟨hm, hi, 0, rfl, hv, hl, hg⟩
    · rintro ⟨hm, hi, ρ, hρ, hv, hl, hg⟩
      subst hρ
      exact ⟨⟨hm, hi⟩, hv, hl, hg⟩

/-- **M2-S0b (v1 text).** A milestone 1 run whose answers have `μ = z` is complete for A-D6′ on
the same scope. -/
theorem completeOn2_of_completeOn (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp)
    (h : CompleteOn S run) (hμ : ∀ inp a, run inp = .integral a → a.μ = pX) :
    CompleteOn2 S (fun inp => toR2 (run inp)) where
  sound inp Ck L _ _ _ _ _ _ _ R := (toR2_holds R (run inp) (hμ inp)).2 (h.sound inp Ck L R)
  total inp hv hS why hw := by
    cases hr : run inp with
    | integral a => simp [hr, toR2] at hw
    | notElementary => simp [hr, toR2] at hw
    | refused w => simp only [hr, toR2, AlgResult2.refused.injEq] at hw; exact h.total inp hv hS w (hw ▸ hr)
  refused_of_invalid inp hv := by
    obtain ⟨why, hw⟩ := h.refused_of_invalid inp hv
    exact ⟨why, by simp [hw, toR2]⟩
  refused_meaning inp why hw := by
    cases hr : run inp with
    | integral a => simp [hr, toR2] at hw
    | notElementary => simp [hr, toR2] at hw
    | refused w =>
      simp only [hr, toR2, AlgResult2.refused.injEq] at hw
      exact h.refused_meaning inp why (hw ▸ hr)

end Risch.AlgC.M2
