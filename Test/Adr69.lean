import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage R1: tests

Bronstein's Example 2.8.1 (pp. 63–64): the chain of p. 64's table, the definite integral (2.14) from R-D, the
classical (2.18) as a control; degenerate chains; R-A's control without its hypothesis; the run on Bronstein's
integrand pinned by `#guard` (the run-level path test is `Test/Kernel/Adr69Rioboo.lean`).
-/

open Polynomial Filter Topology

noncomputable section

namespace Risch.Analytic.A6r.Tests

open Risch Risch.Analytic Risch.Analytic.A6r Risch.Analytic.A6b Risch.Build Risch.Interval
open Polynomial hiding X
local notation "Xp" => Polynomial.X

/-! Bronstein, Example 2.8.1 (pp. 63–64): `∫₁² (x⁴ − 3x² + 6)/(x⁶ − 5x⁴ + 5x² + 4) dx = arctan 5 + arctan 8 ≈ 2.81`,
with `A = x³ − 3x`, `B = x² − 2` and the chain of p. 64's table. -/

/-- The integrand. -/
def fB (x : ℝ) : ℝ := (x ^ 4 - 3 * x ^ 2 + 6) / (x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4)

def AB : ℝ[X] := Xp ^ 3 - C 3 * Xp
def BB : ℝ[X] := Xp ^ 2 - C 2
/-- `(x⁵ − 3x³ + x)/2`. -/
def P1 : ℝ[X] := C (1 / 2) * Xp ^ 5 - C (3 / 2) * Xp ^ 3 + C (1 / 2) * Xp

/-- p. 64's table: `(x³ − 3x, x² − 2) → (x²/2 − 1/2, x/2) → (2x, 2)`, `P = (x⁵ − 3x³ + x)/2, x³, x`. -/
theorem chainB : RiobooChain AB BB [P1, Xp ^ 3, Xp] := by
  refine RiobooChain.step (C := C (1 / 2) * Xp) (D := C (1 / 2) * Xp ^ 2 - C (1 / 2)) (G := 1) one_ne_zero
    (one_dvd _) (one_dvd _) ?_ ?_ ?_
  · refine Polynomial.funext fun x => ?_; simp [AB, BB]; ring
  · refine Polynomial.funext fun x => ?_; simp [AB, BB, P1]; ring
  · refine RiobooChain.step (C := C 2) (D := C 2 * Xp) (G := 1) one_ne_zero (one_dvd _) (one_dvd _) ?_ ?_ ?_
    · refine Polynomial.funext fun x => ?_; simp; ring
    · refine Polynomial.funext fun x => ?_; simp; ring
    · exact RiobooChain.div (by simp) (by refine Polynomial.funext fun x => ?_; simp)

/-- The integrand is `(B·A′ − A·B′)/(A² + B²)` for this pair. -/
theorem fB_eq (x : ℝ) : fB x = (BB.eval x * (derivative AB).eval x - AB.eval x * (derivative BB).eval x) /
    (AB.eval x ^ 2 + BB.eval x ^ 2) := by
  simp [fB, AB, BB]; ring_nf

/-- **Path test (R-D, DI-G's `λ = 0` case): Bronstein's (2.14).** -/
theorem bronstein_integral : ∫ x in (1 : ℝ)..2, fB x = Real.arctan 5 + Real.arctan 8 := by
  have hnz : ∀ x : ℝ, AB.eval x ≠ 0 ∨ BB.eval x ≠ 0 := fun x => by
    by_cases hB : BB.eval x = 0
    · left
      have hx2 : x ^ 2 = 2 := by simp [BB] at hB; linarith
      have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx2
      simp only [AB, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      have : x ^ 3 - 3 * x = -x := by
        have : x ^ 3 = x * x ^ 2 := by ring
        rw [this, hx2]; ring
      rw [this]; exact neg_ne_zero.2 hx0
    · exact Or.inr hB
  have hden : ∀ x : ℝ, x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4 ≠ 0 := fun x => by
    have h := hnz x
    simp only [AB, BB, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h
    have : x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4 = (x ^ 3 - 3 * x) ^ 2 + (x ^ 2 - 2) ^ 2 := by ring
    rw [this]
    rcases h with h | h <;> positivity
  have hd : ∀ x : ℝ, HasDerivAt (atanSum [P1, Xp ^ 3, Xp]) (fB x) x := fun x => by
    rw [fB_eq]; exact chainB.hasDerivAt (hnz x)
  have hc : Continuous fB := by
    unfold fB; exact Continuous.div (by fun_prop) (by fun_prop) hden
  rw [Risch.Analytic.A6c.cross_integral isPreconnected_univ hc.continuousOn (fun x _ => hd x)
    (Set.mem_univ 1) (Set.mem_univ 2)]
  have h12 : Real.arctan 2 + Real.arctan (1 / 2) = Real.pi / 2 := by
    rw [one_div, Real.arctan_inv_of_pos (by norm_num)]; ring
  simp only [atanSum, P1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_add, eval_sub,
    eval_mul, eval_pow, eval_C, eval_X]
  norm_num [Real.arctan_one, Real.arctan_neg]
  linarith

/-- **Control (Bronstein's (2.18), p. 61).** The classical `arctan((x³ − 3x)/(x² − 2))` read by the fundamental
theorem of calculus gives `π/4 − arctan 2 ≈ −0.32`, which is not the integral. -/
theorem naive_wrong : Real.pi / 4 - Real.arctan 2 ≠ ∫ x in (1 : ℝ)..2, fB x := by
  rw [bronstein_integral]
  have h2 : Real.pi / 4 < Real.arctan 2 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have h5 : 0 < Real.arctan 5 := Real.arctan_pos.2 (by norm_num)
  have h8 : 0 < Real.arctan 8 := Real.arctan_pos.2 (by norm_num)
  linarith


/-! ## Degenerate settings (ADR 0069 §9.6, item 2) -/

/-- `A = 0`: `div` with `P = 0`. -/
theorem chain_A_zero (B : ℝ[X]) (hB : B ≠ 0) : RiobooChain 0 B [0] := .div hB (by ring)

/-- `B = 0`, `A ≠ 0`: `swap` then `div` with `P = 0`. -/
theorem chain_B_zero (A : ℝ[X]) (hA : A ≠ 0) : RiobooChain A 0 [0] := .swap (.div hA (by simp))

/-- Every chain's pair has a nonzero member. -/
theorem chain_ne_zero {A B : ℝ[X]} {Ps : List ℝ[X]} (h : RiobooChain A B Ps) : A ≠ 0 ∨ B ≠ 0 := by
  induction h with
  | div hB _ => exact Or.inr hB
  | swap _ ih =>
    rcases ih with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  | @step A B C D G P Ps hG _ _ hbez _ _ _ =>
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hbez
    exact hG (by simpa using hbez.symm)

/-- `A = B = 0`: no chain. -/
theorem no_chain_zero (Ps : List ℝ[X]) : ¬ RiobooChain 0 0 Ps := fun h => by
  rcases chain_ne_zero h with h | h <;> exact h rfl

/-- **Control (R-A without its hypothesis `h0`).** `A = B = X` has a chain (`div`, `P = 1`), but on `(−1, 1)`, through
the common zero `0`, no constant `c − arctan 1` is an argument of `(1 + i)·x`: the argument jumps by `π` at `0`. -/
theorem chain_XX : RiobooChain Xp Xp [1] := .div Polynomial.X_ne_zero (by ring)

theorem contArg_XX_false :
    ¬ ∃ c : ℝ, ContArg (Set.Ioo (-1) 1) (fun x => (((Xp : ℝ[X]).eval x : ℝ) : ℂ) + (((Xp : ℝ[X]).eval x : ℝ) : ℂ) * Complex.I)
      (fun x => c - atanSum [1] x) := by
  rintro ⟨c, -, hc⟩
  have h1 := hc (1 / 2) (by norm_num [Set.mem_Ioo])
  have h2 := hc (-1 / 2) (by norm_num [Set.mem_Ioo])
  simp only [eval_X] at h1 h2
  have hn : ‖((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I‖ =
      ‖((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I‖ := by
    rw [show ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I =
      -(((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring, norm_neg]
  have : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I = ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
    have hconst : ∀ y, atanSum [1] y = Real.arctan 1 := fun y => by simp [atanSum]
    rw [h1, h2, hn, hconst, hconst]
  have := congrArg Complex.re this
  simp at this
  norm_num at this

/-! The run on Bronstein's integrand (an `Expr`); its root sum is `R = Z² + 1/4`, `S = (x³ − 3x) + 2Z·(x² − 2)` over
`ℚ(x)`, so `S(i/2) = A + iB`: the path test above is the run's. Pinned by `#guard` (stand-ins; the kernel run is
measured at the build). -/

def xp (n : ℤ) : Expr := .zpow .x n
def eB : Expr := .mul (.add (.add (xp 4) (.mul (.rat (-3)) (xp 2))) (.rat 6))
  (.inv (.add (.add (.add (xp 6) (.mul (.rat (-5)) (xp 4))) (.mul (.rat 5) (xp 2))) (.rat 4)))

#guard match integrateExpr eB with
  | .ran _ o _ (.integral c _) => decide (o.n = 0) && decide (c.v = 0) && c.logs.isEmpty &&
      match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1 / 4) && decide (rs.R.coeff 1 = 0) &&
          decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n ^ 3 - 3 * Lvl.x o.n) && decide (rs.S.coeff 1 = 2 * Lvl.x o.n ^ 2 - 4)
      | _ => false
  | _ => false

end Risch.Analytic.A6r.Tests

#print axioms Risch.Analytic.A6r.Tests.chainB
#print axioms Risch.Analytic.A6r.Tests.bronstein_integral
#print axioms Risch.Analytic.A6r.Tests.naive_wrong
#print axioms Risch.Analytic.A6r.Tests.no_chain_zero
#print axioms Risch.Analytic.A6r.Tests.chain_A_zero
#print axioms Risch.Analytic.A6r.Tests.chain_B_zero
#print axioms Risch.Analytic.A6r.Tests.contArg_XX_false
