import Risch.Analytic.BranchReal
import Risch.Analytic.Antideriv

/-!
# ADR 0067, stage A8-G: the germ reading of `AlgResult2`

At a branch `Y` of `y` at `z₀` (D-Br), an answer's elements are read as germs through the realization
`ℂ(z, Y)` (D-GR). D-LB `AlgLogBranches`: local logarithms of an `integral` answer's log arguments; D-GH
`GermHolds`: what an answer says as germs (`integral`: the antiderivative germ's derivative is the
integrand's germ, for every choice of local logarithms; `notElementary`: no elementary germ at `z₀` has the
integrand's germ as derivative). `germ_holds`: an answer that holds in every realization holds as germs at
every branch; `germ_M1`..`germ_M4`: milestones 1–4's answers hold as germs (milestone 1 through `toR2`).

D-LB and D-GH signed off by the lead, 2026-12-14 (ADR 0067 §15, §16). Statement check:
`Test/Adr67Statements.lean` (the A8-G block), `scripts/test_adr67_statements.py`.
-/

open Polynomial
open scoped Differential

noncomputable section

namespace Risch.Analytic.A8

open Risch Risch.Analytic Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.GCInt
open scoped Differential

section Reading

variable {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y)

/-- An answer's element `e` at a root `ρ` of its constant field, as a germ: `e(ρ)(z, Y)`. -/
def germOf (ρ : ℂ) (e : AElt) : M z₀ :=
  letI := branchDiff z₀ hY
  ((germReal z₀ inp Y hY).eval ρ e : M z₀)

/-- The integrand as a germ: `g(z, Y) = (Σ numᵢ(z) Yⁱ)/den(z)`. -/
def gGerm : M z₀ :=
  letI := branchDiff z₀ hY
  ((germReal z₀ inp Y hY).gVal : M z₀)

/-- **D-LB.** Local logarithms of an `integral` answer's log arguments: for every block `b`,
root `ρ` of `μ_b` and term `(c, u)` of `b`, an analytic germ `ℓ b ρ cu` with `exp (ℓ b ρ cu) = u(ρ)(z, Y)`. -/
def AlgLogBranches (a : AlgAntider2) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → M z₀) : Prop :=
  ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
    ℓ b ρ cu ∈ AnG z₀ ∧ expAn z₀ (ℓ b ρ cu) = germOf hY ρ cu.2

/-- The antiderivative germ `v(z, Y) + Σ_b Σ_{μ_b(ρ) = 0} Σ_{(c, u) ∈ b} c(ρ)·ℓ b ρ (c, u)`. -/
def algAntiGerm (a : AlgAntider2) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → M z₀) : M z₀ :=
  germOf hY 0 a.v + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
    (b.2.map fun cu => algebraMap ℂ (M z₀) (Risch.AlgC.cval ρ cu.1) * ℓ b ρ cu).sum).sum

/-- **D-GH.** What an `AlgResult2` answer says as germs at the branch `Y`:
`integral`: for every choice of local logarithms, the antiderivative germ's derivative is the integrand's
germ; `notElementary`: no elementary germ at `z₀` (ADR 0040's `IsElementaryGerm`) has the integrand's
germ as derivative; `refused`: nothing. -/
def GermHolds : AlgResult2 inp → Prop
  | .integral a => ∀ ℓ, AlgLogBranches hY a ℓ → (algAntiGerm hY a ℓ)′ = gGerm hY
  | .notElementary => ¬ ∃ G : M z₀, IsElementaryGerm z₀ G ∧ G′ = gGerm hY
  | .refused _ => True

/-- **A8-G (the germ reading).** An `AlgResult2` answer that holds in every realization (what
`CompleteOn2.sound` gives) holds as germs at every branch of `y` at every point. -/
theorem germ_holds (r : AlgResult2 inp)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), r.Holds R) :
    GermHolds hY r := by
  let _ := branchDiff z₀ hY
  have hR := h ℂ (branchField z₀ Y) (germReal z₀ inp Y hY)
  cases r with
  | refused w => trivial
  | notElementary =>
    rintro ⟨G, hG, hG'⟩
    exact hR (hasElemAny_of_elemOver (branchField z₀ Y) (branch_closed z₀ hY) _
      ⟨G, elemOver_mono (ratZ_le_branch z₀ Y) hG, hG'⟩)
  | integral a =>
    intro ℓ hℓ
    obtain ⟨-, -, -, hg⟩ := hR
    let φ : branchField z₀ Y →+* M z₀ := (branchField z₀ Y).val
    have hφd : ∀ w : branchField z₀ Y, φ (w′) = (φ w)′ := fun w => rfl
    have hφc : ∀ c : ℂ, φ (algebraMap ℂ _ c) = algebraMap ℂ (M z₀) c := fun c => rfl
    show _ = φ (germReal z₀ inp Y hY).gVal
    rw [hg, map_add, hφd, map_list_sum, List.map_map, algAntiGerm, map_add, map_list_sum, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    simp only [Function.comp_apply, blockVal, map_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun cu hcu => ?_)
    obtain ⟨hA, hE⟩ := hℓ b hb ρ hρ cu hcu
    have hl : (ℓ b ρ cu)′ = (φ ((germReal z₀ inp Y hY).eval ρ cu.2))′ /
        φ ((germReal z₀ inp Y hY).eval ρ cu.2) := by
      rw [← logDeriv_expAn z₀ hA, hE]; rfl
    simp only [Function.comp_apply, Derivation.leibniz, const_deriv, smul_eq_mul, mul_zero, add_zero,
      map_div₀, map_mul, hφc, hφd, hl]
    ring

end Reading

/-! ## A8-G for milestones 1–4 -/

/-- Milestone 1's `integral` answers have `μ = z` (from `solveRest_mu`, `resBranch_mu`). -/
theorem integrateM1_mu {inp : AlgInput} {a : AlgAntider}
    (h : Risch.AlgC.M1.integrateM1 inp = .integral a) : a.μ = pX := by
  unfold Risch.AlgC.M1.integrateM1 at h
  split_ifs at h
  · exact solveRest_mu h
  · exact resBranch_mu h

theorem germ_M1 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (toR2 (Risch.AlgC.M1.integrateM1 inp)) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R =>
    (toR2_holds R _ fun _ ha => integrateM1_mu ha).2 (Risch.AlgC.M1.completeOn_M1.sound inp Ck L R)

theorem germ_M2 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (integrateM2 inp) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R => completeOn_M2.sound inp Ck L R

theorem germ_M3 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (Risch.AlgC.M3.integrateM3 inp) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R => Risch.AlgC.M3.completeOn_M3.sound inp Ck L R

theorem germ_M4 {z₀ : ℂ} {inp : AlgInput} {Y : M z₀} (hY : CurveBranch z₀ inp Y) :
    GermHolds hY (Risch.AlgC.M4.P8.integrateM4 inp) :=
  germ_holds hY _ fun Ck L _ _ _ _ _ _ _ R => Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R

end Risch.Analytic.A8
