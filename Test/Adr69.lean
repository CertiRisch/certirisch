import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage R1: tests

Bronstein's Example 2.8.1 (pp. 63–64): the chain of p. 64's table, the definite integral (2.14) from R-D, the
classical (2.18) as a control; degenerate chains; R-A's control without its hypothesis; the run on Bronstein's
integrand pinned by `#guard`, and the run-level path test `path_rioboo_of` from that shape. The shape is a recorded
stand-in (ADR 0069 §11): the kernel check of the run passed but measured 100.4 s and 25.1 GB under the lock, over
`Test/Kernel/`'s limits (120 s, 12 GB).
-/

open Polynomial Filter Topology

noncomputable section

namespace Risch.Analytic.A6r.Tests

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6r Risch.Analytic.A6b Risch.Build Risch.Interval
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

/-- `A`, `B` have no common real zero. -/
theorem AB_BB_ne (x : ℝ) : AB.eval x ≠ 0 ∨ BB.eval x ≠ 0 := by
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

theorem den_ne (x : ℝ) : x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4 ≠ 0 := by
  have h := AB_BB_ne x
  simp only [AB, BB, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h
  have : x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4 = (x ^ 3 - 3 * x) ^ 2 + (x ^ 2 - 2) ^ 2 := by ring
  rw [this]
  rcases h with h | h <;> positivity

/-- `Σ arctan P` between `1` and `2`: Bronstein's value. -/
theorem atanSumB_val : atanSum [P1, Xp ^ 3, Xp] 2 - atanSum [P1, Xp ^ 3, Xp] 1 = Real.arctan 5 + Real.arctan 8 := by
  have h12 : Real.arctan 2 + Real.arctan (1 / 2) = Real.pi / 2 := by
    rw [one_div, Real.arctan_inv_of_pos (by norm_num)]; ring
  simp only [atanSum, P1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_add, eval_sub,
    eval_mul, eval_pow, eval_C, eval_X]
  norm_num [Real.arctan_one, Real.arctan_neg]
  linarith

/-- **Path test (R-D, DI-G's `λ = 0` case): Bronstein's (2.14).** -/
theorem bronstein_integral : ∫ x in (1 : ℝ)..2, fB x = Real.arctan 5 + Real.arctan 8 := by
  have hd : ∀ x : ℝ, HasDerivAt (atanSum [P1, Xp ^ 3, Xp]) (fB x) x := fun x => by
    rw [fB_eq]; exact chainB.hasDerivAt (AB_BB_ne x)
  have hc : Continuous fB := by
    unfold fB; exact Continuous.div (by fun_prop) (by fun_prop) den_ne
  rw [Risch.Analytic.A6c.cross_integral isPreconnected_univ hc.continuousOn (fun x _ => hd x)
    (Set.mem_univ 1) (Set.mem_univ 2), atanSumB_val]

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

/-! ## The run-level path test, from the run's certificate shape (the `#guard` above; a recorded stand-in, ADR 0069
§11) -/

/-- `toPoly` of a polynomial evaluated through a ring hom (as `Test/Kernel/Adr50Roots.lean`). -/
theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1), ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

/-- The roots of `R = Z² + c₀`, given two distinct ones (as `Test/Kernel/Adr50Roots.lean`). -/
theorem rootsC_quad {n : ℕ} (rs : RootSumX n) (c₀ : ℚ) (hd : rs.R.natDegree = 2)
    (h0 : rs.R.coeff 0 = c₀) (h1 : rs.R.coeff 1 = 0) (h2 : rs.R.coeff 2 = 1) (a b : ℂ)
    (hab : a ≠ b) (ha : a ^ 2 + c₀ = 0) (hb : b ^ 2 + c₀ = 0) : rootsC rs = {a, b} := by
  classical
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : (CompPoly.CPolynomial.toPoly rs.R).natDegree = 2 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  have hne : P ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 fun h => ?_
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hev : ∀ z : ℂ, P.eval z = z ^ 2 + c₀ := fun z => by
    rw [hP, toPoly_eval rs.R (algebraMap ℚ ℂ), hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]
    rw [eq_ratCast (algebraMap ℚ ℂ) c₀]; push_cast; ring
  have hmem : ∀ z : ℂ, z ^ 2 + (c₀ : ℂ) = 0 → z ∈ rootsC rs := fun z hz => by
    simp only [rootsC, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots' ).2 ⟨hne, by rw [Polynomial.IsRoot, hev, hz]⟩
  have hsub : ({a, b} : Finset ℂ) ⊆ rootsC rs := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hmem _ ha, hmem _ hb]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hab]
  calc (rootsC rs).card ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ (CompPoly.CPolynomial.toPoly rs.R).natDegree := Polynomial.natDegree_map_le
    _ = 2 := hdeg

theorem I2_ne : Complex.I / 2 ≠ -(Complex.I / 2) := by
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

/-- The chain for `S(−i/2) = A − iB`: p. 64's table with `C`, `G`, `P` negated. -/
theorem chainBm : RiobooChain AB (-BB) [-P1, -(Xp ^ 3), -Xp] := by
  refine RiobooChain.step (C := -(C (1 / 2) * Xp)) (D := C (1 / 2) * Xp ^ 2 - C (1 / 2)) (G := -1)
    (by simp) ⟨-AB, by ring⟩ ⟨BB, by ring⟩ ?_ ?_ ?_
  · refine Polynomial.funext fun x => ?_; simp [AB, BB]; ring
  · refine Polynomial.funext fun x => ?_; simp [AB, BB, P1]; ring
  · refine RiobooChain.step (C := -C 2) (D := C 2 * Xp) (G := -1) (by simp) ⟨-(C (1 / 2) * Xp ^ 2 - C (1 / 2)), by ring⟩
      ⟨C (1 / 2) * Xp, by ring⟩ ?_ ?_ ?_
    · refine Polynomial.funext fun x => ?_; simp; ring
    · refine Polynomial.funext fun x => ?_; simp; ring
    · exact RiobooChain.div (by simp) (by refine Polynomial.funext fun x => ?_; simp)

/-- The run's root-sum terms as functions of real `t`: `S(α) = t³ − 3t + (2t² − 4)·α`. -/
def Sfun (n : ℕ) : RootSumX n → ℂ → ℝ → ℂ := fun _ α t => ((t ^ 3 - 3 * t : ℝ) : ℂ) + ((2 * t ^ 2 - 4 : ℝ) : ℂ) * α
def Af (n : ℕ) : RootSumX n → ℂ → ℝ[X] := fun _ _ => AB
def Bf (n : ℕ) : RootSumX n → ℂ → ℝ[X] := fun _ α => if α = Complex.I / 2 then BB else -BB
def Psf (n : ℕ) : RootSumX n → ℂ → List ℝ[X] :=
  fun _ α => if α = Complex.I / 2 then [P1, Xp ^ 3, Xp] else [-P1, -(Xp ^ 3), -Xp]

theorem atanSum_neg (x : ℝ) : atanSum [-P1, -(Xp ^ 3), -Xp] x = -atanSum [P1, Xp ^ 3, Xp] x := by
  simp only [atanSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_neg, Real.arctan_neg]
  ring

/-- The integrand's denominator. -/
def denE : Expr := .add (.add (.add (xp 6) (.mul (.rat (-5)) (xp 4))) (.mul (.rat 5) (xp 2))) (.rat 4)

theorem eB_conditions : eB.conditions = [Expr.Cond.nonzero denE] := by decide

theorem eB_cond (s : ℝ) : ∀ cd ∈ eB.conditions, cd.RealHoldsAt s := by
  rw [eB_conditions]
  intro cd hcd
  rw [List.mem_singleton] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, denE, xp, realValAt]
  have := den_ne s
  convert this using 1
  simp [zpow_ofNat]
  ring

/-- **Path test (R-F on the run): Bronstein's (2.14) read off `integrateExpr`'s certificate.** Given the run's
certificate shape (`#guard` above, a recorded stand-in): with the run's maps, the
representatives `S(α)` and the chains for `±i/2`, R-F gives `∫₁² = G_ℝ(θ_R)(2) − G_ℝ(θ_R)(1)`, and that difference
is `arctan 5 + arctan 8`. -/
theorem path_rioboo_of {rc : RepCert} {o : RepOut} {h : repOf eB rc = .ok o}
    {c : TowerIntegralCert o.T o.top} {hc : checkTowerIntegral o.T o.top c = true} {rs : RootSumX o.n}
    (hr : integrateExpr eB = .ran rc o h (.integral c hc)) (hv : c.v = 0) (hl : c.logs = [])
    (hroots : c.roots = [rs]) (hRd : rs.R.natDegree = 2) (hR0 : rs.R.coeff 0 = 1 / 4) (hR1 : rs.R.coeff 1 = 0)
    (hR2 : rs.R.coeff 2 = 1) (hSd : rs.S.natDegree = 1) (hS0 : rs.S.coeff 0 = Lvl.x o.n ^ 3 - 3 * Lvl.x o.n)
    (hS1 : rs.S.coeff 1 = 2 * Lvl.x o.n ^ 2 - 4) :
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧
    ∫ x in (1 : ℝ)..2, realValAt x eB =
      realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 2 -
        realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 1 ∧
    realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 2 -
        realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n) (fun rs α x => -atanSum (Psf o.n rs α) x) 1 =
      Real.arctan 5 + Real.arctan 8 := by
  have hR : rootsC rs = {Complex.I / 2, -(Complex.I / 2)} :=
    rootsC_quad rs (1 / 4) hRd hR0 hR1 hR2 _ _ I2_ne (by ring_nf; rw [Complex.I_sq]; ring)
      (by ring_nf; rw [Complex.I_sq]; ring)
  have hmem : ∀ α ∈ rootsC rs, α = Complex.I / 2 ∨ α = -(Complex.I / 2) := fun α hα => by
    rw [hR] at hα; simpa using hα
  have hSeq : ∀ α ∈ rootsC rs, ∀ s : ℝ, Sfun o.n rs α s =
      (((Af o.n rs α).eval s : ℝ) : ℂ) + (((Bf o.n rs α).eval s : ℝ) : ℂ) * Complex.I := by
    intro α hα s
    rcases hmem α hα with rfl | rfl
    · simp only [Sfun, Af, Bf, AB, BB, ite_true]; simp; ring
    · simp only [Sfun, Af, Bf, AB, BB, I2_ne.symm, ite_false]; simp; ring
  choose φ hφ using fun s (_ : s ∈ (Set.univ : Set ℝ)) =>
    (integral_germ_real eB rc o h c hc hr s (eB_cond s)).2.1
  have hval : ∀ t, realForm c (fun _ => 0) (fun _ _ => 0) (Sfun o.n)
      (fun rs α x => -atanSum (Psf o.n rs α) x) t = atanSum [P1, Xp ^ 3, Xp] t := fun t => by
    simp only [realForm, hl, hroots, hR, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
      add_zero, Complex.zero_re, zero_add]
    rw [Finset.sum_pair I2_ne]
    simp [Psf, I2_ne.symm, atanSum_neg]
    ring
  refine ⟨hR, ?_, by rw [hval, hval]; exact atanSumB_val⟩
  refine realForm_rioboo_integral eB rc o h c hc hr Set.univ isOpen_univ isPreconnected_univ
    (fun s _ => eB_cond s) φ (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) ∅ (by simp)
    (fun _ => 0) (fun _ _ => 0) (Sfun o.n) ?_ (by simp [hl]) ?_ (by simp [hl]) ?_ (Af o.n) (Bf o.n) (Psf o.n) ?_
    (a := 1) (b := 2) ⟨trivial, id⟩ ⟨trivial, id⟩ (by simp)
  · rw [hv]; intro t ht
    exact ⟨fun _ => 0, analyticAt_const, by show φ t ht.1 0 = _; rw [map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  · intro rs' hrs' α _ t ht
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    have hx : φ t ht.1 (Lvl.x o.n) = X (t : ℂ) := (hφ t ht.1).1.2.1
    have hA : AnalyticAt ℂ (fun z => z ^ 3 - 3 * z + (2 * z ^ 2 - 4) * α) (t : ℂ) := by fun_prop
    refine ⟨_, hA, ?_, Eventually.of_forall fun s => by simp [Sfun]⟩
    have hdeg : (CompPoly.CPolynomial.toPoly rs'.S).natDegree = 1 := by
      rw [← CompPoly.CPolynomial.natDegree_toPoly, hSd]
    show ((CompPoly.CPolynomial.toPoly rs'.S).map (φ t ht.1)).eval (algebraMap ℂ (M (t : ℂ)) α) = _
    rw [toPoly_eval rs'.S (φ t ht.1), hdeg, Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1]
    simp only [map_sub, map_mul, map_pow, map_ofNat, hx, pow_zero, mul_one, pow_one]
    rw [show (3 : M (t : ℂ)) = algebraMap ℂ (M (t : ℂ)) 3 from (map_ofNat _ 3).symm,
      show (2 : M (t : ℂ)) = algebraMap ℂ (M (t : ℂ)) 2 from (map_ofNat _ 2).symm,
      show (4 : M (t : ℂ)) = algebraMap ℂ (M (t : ℂ)) 4 from (map_ofNat _ 4).symm]
    rfl
  · intro rs' hrs' α hα s _ h0
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    rw [hSeq α hα s] at h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    rcases AB_BB_ne s with hne | hne
    · exact hne (by simpa [Af] using h1)
    · rcases hmem α hα with rfl | rfl
      · exact hne (by simpa [Bf] using h2)
      · exact hne (by simpa [Bf, I2_ne.symm] using h2)
  · intro rs' hrs' α hα _
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    refine ⟨?_, fun s _ => hSeq α hα s⟩
    rcases hmem α hα with rfl | rfl
    · simpa [Af, Bf, Psf] using chainB
    · simpa [Af, Bf, Psf, I2_ne.symm] using chainBm

end Risch.Analytic.A6r.Tests

#print axioms Risch.Analytic.A6r.Tests.chainB
#print axioms Risch.Analytic.A6r.Tests.bronstein_integral
#print axioms Risch.Analytic.A6r.Tests.naive_wrong
#print axioms Risch.Analytic.A6r.Tests.no_chain_zero
#print axioms Risch.Analytic.A6r.Tests.chain_A_zero
#print axioms Risch.Analytic.A6r.Tests.chain_B_zero
#print axioms Risch.Analytic.A6r.Tests.contArg_XX_false
#print axioms Risch.Analytic.A6r.Tests.chainBm
#print axioms Risch.Analytic.A6r.Tests.path_rioboo_of
