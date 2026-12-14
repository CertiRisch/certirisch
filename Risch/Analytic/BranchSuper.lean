import Risch.Analytic.BranchReal

/-!
# ADR 0067, stage A8-B: branches of `yⁿ = T(x)`

For a superelliptic curve (`superF C = some T`: `C` is `yⁿ = T`, `n ≥ 2`; G5's reading, used by milestones 1–3's
scopes) and a point `z₀` with `T(z₀) ≠ 0`: a branch exists (A8-B `superF_branch`), and the branches are exactly
`ω·Y` with `ωⁿ = 1` (A8-B-all `superF_branches`), `n` distinct germs. Every input on such a curve with `T ≠ 0` has
a realization over `ℂ` (A8-B-R); so every input in milestone 1's and 2's scopes (`superM1`) and in milestone 3's
(`S3`) does (A8-B-NV): their realization-based claims are not vacuous on any input of their scopes.

Signed off by the lead, 2026-12-14 (ADR 0067 §17, `polyFn` included). Statement check: `Test/Adr67Statements.lean`
(the A8-B block), `scripts/test_adr67_statements.py`.
-/

open Polynomial
open scoped Differential

noncomputable section

namespace Risch.Analytic.A8

open Risch Risch.Analytic Risch.AlgC Risch.GC

/-- `S(z)` as a function (`S` mapped to `ℂ[z]`). -/
def polyFn (S : PQ) (z : ℂ) : ℂ := ((CompPoly.CPolynomial.toPoly S).map (algebraMap ℚ ℂ)).eval z

theorem polyFn_analytic (S : PQ) (z₀ : ℂ) : AnalyticAt ℂ (polyFn S) z₀ :=
  (Polynomial.differentiable _).analyticAt z₀

variable (z₀ : ℂ)

/-- The germ of `p(z)` is `p` evaluated at `z` in the germ field. -/
theorem mk_eval_map (p : ℚ[X]) :
    mk z₀ (fun z => (p.map (algebraMap ℚ ℂ)).eval z)
        ((Polynomial.differentiable _).analyticAt z₀).meromorphicAt =
      p.eval₂ (algebraMap ℚ (M z₀)) (X z₀) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C, eq_ratCast (algebraMap ℚ (M z₀)), ← map_ratCast (algebraMap ℂ (M z₀))]
    simp only [Polynomial.map_C, eval_C, eq_ratCast]
    rfl
  | add p q hp hq =>
    rw [eval₂_add, ← hp, ← hq, mk_add, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp
  | monomial k a h =>
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at h ⊢
    rw [show X z₀ ^ (k + 1) = X z₀ ^ k * X z₀ from pow_succ _ _, ← mul_assoc, ← h, X, mk_mul, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp [pow_succ, mul_assoc]

/-- `S(z)` in the germ field. -/
theorem mk_polyFn (S : PQ) :
    mk z₀ (polyFn S) (polyFn_analytic S z₀).meromorphicAt =
      (CompPoly.CPolynomial.toPoly S).eval₂ (algebraMap ℚ (M z₀)) (X z₀) :=
  mk_eval_map z₀ _

/-- `f(z, Y) = Yⁿ − T(z)` on a superelliptic curve. -/
theorem curveEval_superF {C : Curve} {T : PQ} (hT : Risch.G5.superF C = some T) (Y : M z₀) :
    curveEval z₀ C Y = Y ^ C.n - mk z₀ (polyFn T) (polyFn_analytic T z₀).meromorphicAt := by
  rw [mk_polyFn, curveEval, Risch.G5.toPoly_of_superF C hT]
  simp [eval₂_sub, eval₂_X_pow, eval₂_C]

theorem mk_polyFn_ne (T : PQ) (hT0 : polyFn T z₀ ≠ 0) :
    mk z₀ (polyFn T) (polyFn_analytic T z₀).meromorphicAt ≠ 0 :=
  mk_ne_zero z₀ (polyFn_analytic T z₀) hT0

/-- **A8-B.** At a point with `T(z₀) ≠ 0`, `yⁿ = T` has a branch: `c·exp(log(T(z)/T(z₀))/n)` with `cⁿ = T(z₀)`. -/
theorem superF_branch {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (hT0 : polyFn T z₀ ≠ 0) :
    ∃ Y : M z₀, CurveBranch z₀ inp Y := by
  set n := inp.C.n
  have hn : 2 ≤ n := Risch.G5.two_le_n_of_superF hT
  set c : ℂ := Complex.exp (Complex.log (polyFn T z₀) / n)
  have hq : AnalyticAt ℂ (fun z => polyFn T z / polyFn T z₀) z₀ := (polyFn_analytic T z₀).div_const
  have hs : (fun z => polyFn T z / polyFn T z₀) z₀ ∈ Complex.slitPlane := by
    simp only [div_self hT0]; exact Complex.one_mem_slitPlane
  have hY : AnalyticAt ℂ (fun z => c * Complex.exp (Complex.log (polyFn T z / polyFn T z₀) / n)) z₀ :=
    analyticAt_const.mul ((hq.clog hs).div_const.cexp)
  refine ⟨mk z₀ _ hY.meromorphicAt, ?_⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [CurveBranch, curveEval_superF z₀ hT, mk_pow, sub_eq_zero, mk_eq_mk]
  filter_upwards [((polyFn_analytic T z₀).continuousAt.eventually_ne hT0).filter_mono
    nhdsWithin_le_nhds] with z h
  simp only [Pi.pow_apply, mul_pow, c, ← Complex.exp_nat_mul]
  rw [mul_div_cancel₀ _ hn0, mul_div_cancel₀ _ hn0, Complex.exp_log hT0,
    Complex.exp_log (div_ne_zero h hT0)]
  field_simp

/-- **A8-B-all.** At a point with `T(z₀) ≠ 0`, the branches of `yⁿ = T` are exactly `ω·Y`, `ωⁿ = 1`, for any one
branch `Y`; and `Y ≠ 0`, so these are `n` distinct germs. -/
theorem superF_branches {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T) (hT0 : polyFn T z₀ ≠ 0)
    {Y : M z₀} (hY : CurveBranch z₀ inp Y) (W : M z₀) :
    Y ≠ 0 ∧ (CurveBranch z₀ inp W ↔ ∃ ω : ℂ, ω ^ inp.C.n = 1 ∧ W = algebraMap ℂ (M z₀) ω * Y) := by
  have hn : 2 ≤ inp.C.n := Risch.G5.two_le_n_of_superF hT
  rw [CurveBranch, curveEval_superF z₀ hT, sub_eq_zero] at hY
  rw [CurveBranch, curveEval_superF z₀ hT, sub_eq_zero]
  have hY0 : Y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hY
    exact mk_polyFn_ne z₀ T hT0 hY.symm
  refine ⟨hY0, fun hW => ?_, ?_⟩
  · set q := W / Y
    have hqn : q ^ inp.C.n = 1 := by rw [div_pow, hW, ← hY, div_self (pow_ne_zero _ hY0)]
    have hq0 : q ≠ 0 := by rintro h; rw [h, zero_pow (by omega)] at hqn; exact zero_ne_one hqn
    have hd : q′ = 0 := by
      have := congrArg (fun a => a′) hqn
      simp only [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (Nat.cast_ne_zero.2 (by omega))
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (pow_ne_zero _ hq0)
        · exact h
    obtain ⟨ω, hω⟩ := constants z₀ q hd
    refine ⟨ω, (algebraMap ℂ (M z₀)).injective ?_, ?_⟩
    · rw [map_pow, hω, hqn, map_one]
    · rw [hω, div_mul_cancel₀ _ hY0]
  · rintro ⟨ω, hω, rfl⟩
    rw [mul_pow, ← map_pow, hω, map_one, one_mul, hY]

/-- **A8-B-R.** Every input on `yⁿ = T` has a realization at every point with `T(z₀) ≠ 0`. -/
theorem realization_superF {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (hT0 : polyFn T z₀ ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) := by
  obtain ⟨Y, hY⟩ := superF_branch z₀ hT hT0
  let _ := branchDiff z₀ hY
  exact ⟨branchField z₀ Y, inferInstance, inferInstance, inferInstance, inferInstance, ⟨germReal z₀ inp Y hY⟩⟩

/-- A point with `T(z₀) ≠ 0` exists when `T ≠ 0`. -/
theorem exists_polyFn_ne (T : PQ) (hT : CompPoly.CPolynomial.toPoly T ≠ 0) : ∃ z₀ : ℂ, polyFn T z₀ ≠ 0 := by
  by_contra h
  push Not at h
  apply hT
  have : (CompPoly.CPolynomial.toPoly T).map (algebraMap ℚ ℂ) = 0 :=
    Polynomial.funext fun z => by rw [eval_zero]; exact h z
  exact (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).1 this

/-- **A8-B-R′.** Every input on `yⁿ = T` with `T ≠ 0` has a realization over `ℂ`. -/
theorem realization_superF' {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (hT0 : CompPoly.CPolynomial.toPoly T ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) :=
  let ⟨z₀, hz⟩ := exists_polyFn_ne T hT0
  realization_superF z₀ hT hz

theorem toPoly_ne_of_natDegree {T : PQ} (h : 1 ≤ T.natDegree) : CompPoly.CPolynomial.toPoly T ≠ 0 := by
  intro h0
  have h1 := CompPoly.CPolynomial.natDegree_toPoly T
  rw [h0, natDegree_zero] at h1
  omega

/-- **A8-B-NV (milestones 1 and 2).** Every input whose curve is in `superM1` (milestone 1's `S1`, `S1b` and
milestone 2's `S2`) has a realization over `ℂ`. -/
theorem realization_superM1 (inp : AlgInput) (h : Risch.AlgC.M1.superM1 inp.C = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) := by
  obtain ⟨T, -, -, hT, -, -, hd, -⟩ := Risch.AlgC.M1.superM1_data h
  exact realization_superF' hT (toPoly_ne_of_natDegree (by omega))

/-- **A8-B-NV (milestone 3).** Every input in milestone 3's scope `S3` (and so the `S3` part of `S4`) has a
realization over `ℂ`. -/
theorem realization_S3 (inp : AlgInput) (h : Risch.AlgC.M3.S3 inp) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L) (_ : CharZero L),
      Nonempty (AlgReal inp ℂ L) := by
  obtain ⟨hk, -⟩ := h
  unfold Risch.AlgC.M3.kumIn at hk
  cases hn : Risch.AlgC.M3.normC inp.C with
  | none => simp [hn] at hk
  | some p =>
    obtain ⟨C', Q⟩ := p
    rw [hn] at hk
    obtain ⟨T, S, hT, hSQ, rfl⟩ := Risch.AlgC.M3.normC_eq hn
    have hn2 := Risch.G5.two_le_n_of_superF hT
    obtain ⟨hTSQ, hQ0⟩ := Risch.AlgC.M3.normSQ_facts hn2 hSQ
    obtain ⟨S', -, -, hS', -, -, hd⟩ := Risch.AlgC.M1.kumSqf_data hk
    rw [Risch.AlgC.M3.superF_supC hn2] at hS'
    cases hS'
    have hS0 := toPoly_ne_of_natDegree (T := S) (by omega)
    have hQ0' : CompPoly.CPolynomial.toPoly Q ≠ 0 := fun h0 =>
      hQ0 ((CompPoly.CPolynomial.ringEquiv).injective (by rw [map_zero]; exact h0))
    refine realization_superF' hT ?_
    rw [hTSQ, ← CompPoly.CPolynomial.ringEquiv_apply, map_mul, map_pow]
    exact mul_ne_zero hS0 (pow_ne_zero _ hQ0')

end Risch.Analytic.A8
