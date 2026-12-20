import Risch.Analytic.SepWitProd

/-!
# ADR 0068, stage AC-4 part 2: the real form (P5)

Along a **real** branch on a computed gap (part 1's AC4-RX), the `integral` reading of C7a's runs has a real form,
on the pattern of ADR 0073's `loc_real` (`realFormG`):

  `realAlgFn a Y θ t = Re v(t, Y t) + Σ_b Σ_{μ_b(ρ)=0} Σ_{(c,u) ∈ b} (Re c(ρ)·log|u(ρ)(t, Y t)| − Im c(ρ)·θ(t))`

with `θ` continuous arguments of the log arguments off the excluded set. A real conjugate pair `ρ, ρ̄` gives
`2·(Re c·log|u| − Im c·θ)`, the `log` plus `arctan` part of a printed formula.

Signed off (the lead, 2026-12-19; ADR 0068 §17.6, frozen draft sha256 13c57357…): definitions D-CA `ContArgAlg`,
D-RA `realAlgFn`, D-RJ `realJumpLattice`; statements AC4-RF `real_interval_gap`, AC4-RA `args_exist_gap`, AC4-RM
`real_interval_gap_runs` (texts unchanged). The pins `realAlgFn_eq_re`, `realAlgFn_nil`, `realJumpLattice_nil`,
`re_mem_realJumpLattice` and `contArg_of_contLog` fix the definitions' meaning.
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
  intro Z
  obtain ⟨ho, hcn, -, -, hden⟩ := ac4Gaps_gap hw hg
  obtain ⟨-, Fc, hFc, hℓ⟩ := algAnti_along (g.set E) ho hcn hden a h hY
  refine ⟨fun t ht => ?_, fun t => (Fc t).re, fun t ht => ?_, fun θ hθ => ?_⟩
  · -- the integrand is real along a real branch
    have hYc : starRingEnd ℂ (Y t) = Y t := Complex.conj_eq_iff_im.2 (hre t ht)
    refine Complex.conj_eq_iff_im.1 ?_
    simp only [gFn, map_div₀, map_sum, map_mul, map_pow, hYc, polyFn_real, Complex.conj_ofReal]
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hFc t ht)
  · -- the logarithms `log|u| + iθ`
    set ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ :=
      fun b ρ cu s => (Real.log ‖evalFn ρ cu.2 Y s‖ : ℂ) + θ b ρ cu s * Complex.I with hℓdef
    have hL : ContLogAlg a Y (g.set E) Z ℓ := by
      intro b hb ρ hρ cu hcu
      obtain ⟨hθc, hθe⟩ := hθ b hb ρ hρ cu hcu
      have hnz : ∀ s ∈ g.set E \ Z, kxFn ρ cu.2.den s ≠ 0 ∧ evalFn ρ cu.2 Y s ≠ 0 := fun s hs => by
        refine ⟨fun h0 => hs.2 ⟨hs.1, Or.inr ⟨b, hb, ρ, hρ, cu, hcu, Or.inl h0⟩⟩,
          fun h0 => hs.2 ⟨hs.1, Or.inr ⟨b, hb, ρ, hρ, cu, hcu, Or.inr h0⟩⟩⟩
      have hu : ContinuousOn (fun s : ℝ => evalFn ρ cu.2 Y s) (g.set E \ Z) := fun s hs =>
        ((evalFn_analytic ρ cu.2 (hY s hs.1).1 (hnz s hs).1).continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
      refine ⟨?_, fun s hs => ?_⟩
      · exact (Complex.continuous_ofReal.comp_continuousOn
          ((hu.norm).log fun s hs => norm_ne_zero_iff.2 (hnz s hs).2)).add
          ((Complex.continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const)
      · rw [hℓdef, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hnz s hs).2)]
        exact (hθe s hs).symm
    obtain ⟨hloc, hjump⟩ := hℓ ℓ hL
    have hre' : ∀ y, (Fc y).re - realAlgFn a Y θ y = (Fc y - algAntiFn a Y ℓ y).re := fun y => by
      rw [realAlgFn_eq_re, Complex.sub_re]
    refine ⟨fun t ht => (hloc t ht).mono fun y hy => ?_, fun t₁ h₁ t₂ h₂ => ?_⟩
    · show (Fc y).re - realAlgFn a Y θ y = (Fc t).re - realAlgFn a Y θ t
      rw [hre', hre', hy]
    · show (Fc t₂).re - realAlgFn a Y θ t₂ - ((Fc t₁).re - realAlgFn a Y θ t₁) ∈ realJumpLattice a
      rw [hre', hre', ← Complex.sub_re]
      exact re_mem_realJumpLattice a (hjump t₁ h₁ t₂ h₂)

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
  obtain ⟨ho, hcn, hs, hsep, -⟩ := ac4Gaps_gap hw hg
  obtain ⟨Y, hY, hYs, hre⟩ := real_branch_exists inp hv ho hcn hsep hs hc
  have h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R :=
    fun Ck L _ _ _ _ _ _ _ R => by
      rcases hr with h | h | h
      · exact h ▸ Risch.AlgC.M3.completeOn_M3.sound inp Ck L R
      · exact h ▸ Risch.AlgC.M4.P8.completeOn_M4.sound inp Ck L R
      · exact h ▸ Risch.GC.C6c.integrateMC0_sound inp Ck L R
  obtain ⟨him, F, hF, hθ⟩ := real_interval_gap a h hw hg hY hre
  exact ⟨Y, hY, hYs, hre, F, fun t ht => ⟨hF t ht, him t ht⟩, fun θ h => (hθ θ h).2⟩

end Risch.Analytic.AC4
