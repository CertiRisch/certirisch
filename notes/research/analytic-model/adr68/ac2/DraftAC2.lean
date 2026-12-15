import Risch
import Risch.Analytic.Coverage

/-!
# ADR 0068, stage AC-2 (draft v1, for sign-off): definitions and statements of AC-2a and AC-2c

Definitions for sign-off: D-YJ `branchFn`, D-EF `kxFn`/`evalFn`/`gFn` (an answer's elements and the integrand along a
branch function), D-CL `ContLogAlg`, D-AF `algAntiFn`, D-ZA `exclAlg`, D-ΛA `algJumpLattice`. The main statements'
proofs are `sorry` in this draft (scratch only); the sanity tests of the definitions are proved.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.AC2

open Risch Risch.Analytic Risch.AlgC Risch.AlgC.M2 Risch.GC Risch.GCInt Risch.Analytic.A8 Risch.Analytic.AC1

/-! ## D-YJ: A8-B's branch as a function -/

/-- **D-YJ.** `c·exp(log(T(z)/T(a))/n)`: a branch of `yⁿ = T` near every real point where `T(z)/T(a)` is in the slit
plane (in particular on any interval through `a` free of real zeros of `T`, when `cⁿ = T(a)`). -/
def branchFn (T : PQ) (n : ℕ) (a : ℝ) (c : ℂ) (z : ℂ) : ℂ :=
  c * Complex.exp (Complex.log (polyFn T z / polyFn T a) / n)

/-! ## D-EF: an answer's elements and the integrand along a branch function -/

/-- **D-EF.** A polynomial in `x` with coefficients in `ℚ[z]`, at `z = ρ`, as a function (`AlgReal.kx`). -/
def kxFn (ρ : ℂ) (a : List PQ) (t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range a.length, Risch.AlgC.cval ρ (a.getD j 0) * t ^ j

/-- **D-EF.** An `AElt` at `z = ρ` along `Y` (`AlgReal.eval`). -/
def evalFn (ρ : ℂ) (e : AElt) (Y : ℂ → ℂ) (t : ℂ) : ℂ :=
  (∑ i ∈ Finset.range e.num.length, kxFn ρ (e.num.getD i []) t * Y t ^ i) / kxFn ρ e.den t

/-- **D-EF.** The integrand `(Σ numᵢ(x) yⁱ)/den(x)` along `Y` (`AlgReal.gVal`). -/
def gFn (inp : AlgInput) (Y : ℂ → ℂ) (t : ℂ) : ℂ :=
  (∑ i ∈ Finset.range inp.num.length, polyFn (inp.num.getD i 0) t * Y t ^ i) / polyFn inp.den t

/-! ## D-CL, D-AF, D-ZA, D-ΛA: the antiderivative along an interval -/

/-- **D-CL.** Continuous logarithms along `J \ Z` of an answer's log arguments, read along `Y`. -/
def ContLogAlg (a : AlgAntider2) (Y : ℂ → ℂ) (J Z : Set ℝ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) :
    Prop :=
  ∀ b ∈ a.blocks, ∀ ρ ∈ rootsZ ℂ b.1, ∀ cu ∈ b.2,
    ContinuousOn (ℓ b ρ cu) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ b ρ cu t) = evalFn ρ cu.2 Y t

/-- **D-AF.** The answer's antiderivative along `J`: `v(t, Y(t)) + Σ_b Σ_{μ_b(ρ)=0} Σ_{(c,u) ∈ b} c(ρ)·ℓ(t)`. -/
def algAntiFn (a : AlgAntider2) (Y : ℂ → ℂ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) (t : ℝ) : ℂ :=
  evalFn 0 a.v Y t + (a.blocks.map fun b => ∑ ρ ∈ rootsZ ℂ b.1,
    (b.2.map fun cu => Risch.AlgC.cval ρ cu.1 * ℓ b ρ cu t).sum).sum

/-- **D-ZA.** The excluded set: points of `J` where a log argument or a denominator of the answer vanishes. -/
def exclAlg (a : AlgAntider2) (Y : ℂ → ℂ) (J : Set ℝ) : Set ℝ :=
  {t ∈ J | kxFn 0 a.v.den t = 0 ∨ ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
    kxFn ρ cu.2.den t = 0 ∨ evalFn ρ cu.2 Y t = 0}

/-- **D-ΛA.** The jump lattice: `2πi·Σ ℤ·c(ρ)`. -/
def algJumpLattice (a : AlgAntider2) : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ b ∈ a.blocks, ∃ ρ ∈ rootsZ ℂ b.1, ∃ cu ∈ b.2,
    w = 2 * Real.pi * Complex.I * Risch.AlgC.cval ρ cu.1}

/-! ## Sanity tests of the definitions (proved) -/

/-- D-ΛA is not everything: with no blocks the lattice is `0` (so jumps are claimed only where logs exist). -/
theorem algJumpLattice_nil (v : AElt) : algJumpLattice ⟨v, []⟩ = ⊥ := by
  rw [algJumpLattice, AddSubgroup.closure_eq_bot_iff]
  rintro w ⟨b, hb, -⟩
  simp at hb

/-- D-AF with no blocks is `v` along `Y`. -/
theorem algAntiFn_nil (v : AElt) (Y : ℂ → ℂ) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ) (t : ℝ) :
    algAntiFn ⟨v, []⟩ Y ℓ t = evalFn 0 v Y t := by
  simp [algAntiFn]

/-- D-YJ is A8-B's branch: on `C3` (`y² = 1 + x³`) at `a = 0`, `branchFn` is a branch at `0`. -/
theorem branchFn_C3_branch :
    ∃ h : AnalyticAt ℂ (branchFn (-(ofList [-1, 0, 0, -1])) 2 0 1) 0,
      CurveBranch (0 : ℂ) inpN (mk (0 : ℂ) _ h.meromorphicAt) := by
  set T : PQ := -(ofList [-1, 0, 0, -1])
  have hT : Risch.G5.superF inpN.C = some T := rfl
  have hval : ∀ z : ℂ, polyFn T z = 1 + z ^ 3 := fun z => by
    have hneg : CompPoly.CPolynomial.toPoly (-(ofList [-1, 0, 0, -1] : PQ)) =
        -CompPoly.CPolynomial.toPoly (ofList [-1, 0, 0, -1]) := by
      rw [← CompPoly.CPolynomial.ringEquiv_apply, map_neg, CompPoly.CPolynomial.ringEquiv_apply]
    simp only [T, polyFn, hneg, toPoly_ofList, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
    simp
    ring
  have hT0 : polyFn T 0 ≠ 0 := by rw [hval]; norm_num
  have hn : (2 : ℕ) = inpN.C.n := rfl
  have hq : AnalyticAt ℂ (fun z => polyFn T z / polyFn T ((0 : ℝ) : ℂ)) 0 := (polyFn_analytic T 0).div_const
  have hs : (fun z => polyFn T z / polyFn T ((0 : ℝ) : ℂ)) 0 ∈ Complex.slitPlane := by
    simp only [Complex.ofReal_zero, div_self hT0]; exact Complex.one_mem_slitPlane
  have hA : AnalyticAt ℂ (branchFn T 2 0 1) 0 :=
    analyticAt_const.mul ((hq.clog hs).div_const.cexp)
  refine ⟨hA, ?_⟩
  rw [CurveBranch, curveEval_superF (0 : ℂ) hT, ← hn, mk_pow, sub_eq_zero, mk_eq_mk]
  filter_upwards [((polyFn_analytic T 0).continuousAt.eventually_ne hT0).filter_mono
    nhdsWithin_le_nhds] with z hz
  simp only [Pi.pow_apply, branchFn, one_mul, Complex.ofReal_zero, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log (polyFn T z / polyFn T 0) / ((2 : ℕ) : ℂ)) =
      Complex.log (polyFn T z / polyFn T 0) by field_simp,
    Complex.exp_log (div_ne_zero hz hT0), hval 0]
  norm_num

/-! ## AC-2a: A8-G form (b) on superelliptic curves -/

/-- **AC-2a-S.** An answer holding in every realization is, along A8-B's branch continued on `J` (an open interval
free of real zeros of `T` and of `den`), one antiderivative of the integrand on all of `J`, up to locally constant
jumps in `algJumpLattice a` across the excluded set, which is closed and discrete in `J`. -/
theorem algAnti_interval {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  sorry

/-- **AC-2a-E.** The hypotheses can be met: continuous logarithms exist on every such `J` (as A6c's
`cross_reps_exist`). -/
theorem algLogs_exist {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (a : AlgAntider2) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    ∃ ℓ, ContLogAlg a (branchFn T inp.C.n t₀ c) J (exclAlg a (branchFn T inp.C.n t₀ c) J) ℓ := by
  sorry

/-- **AC-2a-M.** The milestone corollaries: milestones 2 and 3 directly, milestone 1 through `toR2`, milestone 4 on
its S3 part (all superelliptic: `superM1` and `S3` give `superF`). -/
theorem interval_M3 {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (a : AlgAntider2)
    (h3 : Risch.AlgC.M3.integrateM3 inp = .integral a)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := exclAlg a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg a Y J Z ℓ →
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a := by
  sorry

/-! ## AC-2c: `integrateRational` with no excluded points -/

/-- **AC-2c.** On an open interval free of the integrand's poles, the log arguments have no zero, so the real form
is one antiderivative on all of `J`, up to one constant. -/
theorem integrateRational_real_all (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    (∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C := by
  sorry

end Risch.Analytic.AC2
