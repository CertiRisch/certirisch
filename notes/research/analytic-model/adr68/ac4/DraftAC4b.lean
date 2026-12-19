import Risch.Analytic.SepWitProd

/-!
# ADR 0068, stage AC-4 part 2: the real form (P5) (frozen draft v1, for sign-off)

Along a **real** branch on a computed gap (part 1's AC4-RX), the `integral` reading of C7a's runs has a real form,
on the pattern of ADR 0073's `loc_real` (`realFormG`):

  `realAlgFn a Y θ t = Re v(t, Y t) + Σ_b Σ_{μ_b(ρ)=0} Σ_{(c,u) ∈ b} (Re c(ρ)·log|u(ρ)(t, Y t)| − Im c(ρ)·θ(t))`

with `θ` continuous arguments of the log arguments off the excluded set. A real conjugate pair `ρ, ρ̄` gives
`2·(Re c·log|u| − Im c·θ)`, the `log` plus `arctan` part of a printed formula.

Definitions for sign-off: D-CA `ContArgAlg`, D-RA `realAlgFn`, D-RJ `realJumpLattice`.
Statements for sign-off: AC4-RF `real_interval_gap`, AC4-RA `args_exist_gap`, AC4-RM `real_interval_gap_runs`.
Proved here (they pin the definitions; the proofs-on mutants rely on them): `realAlgFn_eq_re`, `realAlgFn_nil`,
`realJumpLattice_nil`, `re_mem_realJumpLattice`.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC4

open Risch Risch.Analytic Risch.Analytic.A8 Risch.Analytic.AC1 Risch.Analytic.AC2 Risch.AlgC Risch.GC Risch.AlgC.M2
open Risch.GCInt
open CompPoly

/-! ## Definitions -/

/-- **D-CA.** Continuous arguments along `J \ Z` of an answer's log arguments, read along `Y`:
`u = |u|·e^{iθ}` with `θ` continuous. -/
def ContArgAlg (a : AlgAntider2) (Y : ℂ → ℂ) (J Z : Set ℝ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) :
    Prop :=
  ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
    ContinuousOn (θ b ρ cu) (J \ Z) ∧
      ∀ t ∈ J \ Z, evalFn ρ cu.2 Y t = ‖evalFn ρ cu.2 Y t‖ * Complex.exp (θ b ρ cu t * Complex.I)

/-- **D-RA.** The answer's real form along `Y`, with arguments `θ`. -/
def realAlgFn (a : AlgAntider2) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) (t : ℝ) : ℝ :=
  (evalFn 0 a.v Y t).re + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
    (b.2.map fun cu => (Risch.AlgC.cval ρ cu.1).re * Real.log ‖evalFn ρ cu.2 Y t‖ -
      (Risch.AlgC.cval ρ cu.1).im * θ b ρ cu t).sum).sum

/-- **D-RJ.** The real jump lattice: `−2π·Σ ℤ·Im c(ρ)`, the real parts of `algJumpLattice`. -/
def realJumpLattice (a : AlgAntider2) : AddSubgroup ℝ :=
  AddSubgroup.closure {w | ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
    w = -(2 * Real.pi) * (Risch.AlgC.cval ρ cu.1).im}

/-! ## Pins of the definitions (proved) -/

theorem list_sum_re {α : Type*} (l : List α) (f : α → ℂ) : (l.map f).sum.re = (l.map fun x => (f x).re).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

/-- The real form is the real part of the complex antiderivative with the logarithms `log|u| + iθ`. -/
theorem realAlgFn_eq_re (a : AlgAntider2) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ)
    (t : ℝ) :
    realAlgFn a Y θ t =
      (algAntiFn a Y (fun b ρ cu s => (Real.log ‖evalFn ρ cu.2 Y s‖ : ℂ) + θ b ρ cu s * Complex.I) t).re := by
  simp only [realAlgFn, algAntiFn, Complex.add_re, list_sum_re, Complex.re_sum]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun b _ => Finset.sum_congr rfl fun ρ _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun cu _ => ?_)
  simp [Complex.mul_re]

/-- With no log blocks, the real form is `Re v`. -/
theorem realAlgFn_nil (v : AElt) (Y : ℂ → ℂ) (θ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℝ) (t : ℝ) :
    realAlgFn ⟨v, []⟩ Y θ t = (evalFn 0 v Y t).re := by
  simp [realAlgFn]

/-- With no log blocks, there are no jumps. -/
theorem realJumpLattice_nil (v : AElt) : realJumpLattice ⟨v, []⟩ = ⊥ := by
  rw [realJumpLattice, AddSubgroup.closure_eq_bot_iff]
  rintro w ⟨b, hb, -⟩
  exact absurd hb (by simp)

/-- The real part of a complex jump is a real jump. -/
theorem re_mem_realJumpLattice (a : AlgAntider2) {w : ℂ} (hw : w ∈ algJumpLattice a) :
    w.re ∈ realJumpLattice a := by
  have hle : (algJumpLattice a).map Complex.reAddGroupHom ≤ realJumpLattice a := by
    rw [algJumpLattice, AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨w, ⟨b, hb, ρ, hρ, cu, hcu, rfl⟩, rfl⟩
    exact ⟨b, hb, ρ, hρ, cu, hcu, by simp⟩
  exact hle ⟨w, hw, rfl⟩

/-- Continuous logarithms give continuous arguments: `θ = Im ℓ`. -/
theorem contArg_of_contLog {a : AlgAntider2} {Y : ℂ → ℂ} {J Z : Set ℝ}
    {ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ} (h : ContLogAlg a Y J Z ℓ) :
    ContArgAlg a Y J Z (fun b ρ cu t => (ℓ b ρ cu t).im) := by
  intro b hb ρ hρ cu hcu
  obtain ⟨hc, he⟩ := h b hb ρ hρ cu hcu
  refine ⟨Complex.continuous_im.comp_continuousOn hc, fun t ht => ?_⟩
  rw [← he t ht, Complex.norm_exp]
  conv_lhs => rw [← Complex.re_add_im (ℓ b ρ cu t), Complex.exp_add]
  rw [Complex.ofReal_exp]

/-! ## Statements -/

/-- **AC4-RF.** On a computed gap, along a branch real on the gap: the integrand is real there, and for an `integral`
answer holding in every realization there is one real antiderivative `F` on the whole gap that differs from the
real form, for every choice of continuous arguments, by a locally constant function off the excluded set, with
jumps in `realJumpLattice`. -/
theorem real_interval_gap {inp : AlgInput} (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) (hre : ∀ t ∈ g.set E, (Y t).im = 0) :
    let Z := exclAlg a Y (g.set E)
    (∀ t ∈ g.set E, (gFn inp Y t).im = 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
      ∀ θ, ContArgAlg a Y (g.set E) Z θ →
        (∀ t ∈ g.set E \ Z, ∀ᶠ y in 𝓝 t, F y - realAlgFn a Y θ y = F t - realAlgFn a Y θ t) ∧
        ∀ t₁ ∈ g.set E \ Z, ∀ t₂ ∈ g.set E \ Z,
          (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  sorry

/-- **AC4-RA.** Continuous arguments exist along every branch continued along a computed gap (non-vacuity of
AC4-RF's `θ`). -/
theorem args_exist_gap {inp : AlgInput} (a : AlgAntider2) {w : SepWit} {E : PQ} {gs : List Gap}
    (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y) :
    ∃ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ := by
  obtain ⟨ℓ, hℓ⟩ := logs_exist_gap a hw hg hY
  exact ⟨_, contArg_of_contLog hℓ⟩

/-- **AC4-RM.** C7a's three runs: through every real root `c` of the fibre at a gap's sample, a real branch carrying
AC4-RF's real reading of an `integral` answer. -/
theorem real_interval_gap_runs {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (hr : Risch.AlgC.M3.integrateM3 inp = .integral a ∨ Risch.AlgC.M4.P8.integrateM4 inp = .integral a ∨
      Risch.GC.C6c.integrateMC0 inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) :
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t ∧ (gFn inp Y t).im = 0) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a := by
  sorry

end Risch.Analytic.AC4
