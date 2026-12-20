
/-! ## Tests (draft, part 2): sanity checks of the definitions, proved from the pins -/

namespace Risch.Analytic.AC4.TestsB

open Risch Risch.Analytic Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.AlgC Risch.AlgC.M2 Risch.GCInt Risch.GC

-- no log blocks: the real form is `Re v`, and there are no jumps (D-RA, D-RJ are not vacuous: see the next tests)
example (v : AElt) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) (t : ℝ) :
    realAlgFn ⟨v, []⟩ Y θ t = (evalFn 0 v Y t).re := realAlgFn_nil v Y θ t
example (v : AElt) : realJumpLattice ⟨v, []⟩ = ⊥ := realJumpLattice_nil v

-- the real form is the real part of the complex antiderivative with logarithms `log|u| + iθ`
example (a : AlgAntider2) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) (t : ℝ) :
    realAlgFn a Y θ t =
      (algAntiFn a Y (fun b ρ cu s => (Real.log ‖evalFn ρ cu.2 Y s‖ : ℂ) + θ b ρ cu s * Complex.I) t).re :=
  realAlgFn_eq_re a Y θ t

-- complex jumps have real parts in the real lattice
example (a : AlgAntider2) (w : ℂ) (hw : w ∈ algJumpLattice a) : w.re ∈ realJumpLattice a :=
  re_mem_realJumpLattice a hw

-- continuous logarithms give continuous arguments
example (a : AlgAntider2) (Y : ℂ → ℂ) (J Z : Set ℝ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ)
    (h : ContLogAlg a Y J Z ℓ) : ContArgAlg a Y J Z (fun b ρ cu t => (ℓ b ρ cu t).im) :=
  contArg_of_contLog h

end Risch.Analytic.AC4.TestsB
