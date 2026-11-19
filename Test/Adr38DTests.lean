import Risch.G5.RedBasic

/-!
# ADR 0038 amendment D: sanity tests for the definitions D-D1–D-D3 (C2)

The definitions are not computable (`ℚ̄_p`, its residue field), so the evidence is proved lemmas,
which the amendment's proofs-on mutants must break (`notes/decisions/0038D-mutants.json`):
* the draft's sanity lemmas (Appendix A, v2c): orders at ordinary points, branch points and `∞` on
  `y³ = F` and `y² = x³ + 1`, including on `C̄` itself (`ordK_red_e31_branch`); the `gcd ≠ 1` controls
  on `y² = x⁴ + 1` (`ordK_x_inf_x4`, `ordK_ysubx2_inf_x4`); `ā` on an instance (`redFn_p`);
* the review's `RevD.lean` and the re-review's `RevD2.lean` (Appendix B, v2c), kept as permanent tests.
-/

namespace Risch.G5

open Polynomial Valued Risch.GC

section Sanity

variable {K : Type*} [Field K]

/-- `x − ξ` at an affine point `(ξ, η)`, `η ≠ 0`: order `1` (any `n ≥ 1`). -/
lemma ordK_x_sub (n : ℕ) (hn : 0 < n) (F : K[X]) (ξ η : K) (hη : η ≠ 0) :
    ordK n F (fun k => if (k : ℕ) = 0 then X - C ξ else 0) (some (ξ, η)) = 1 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin n, shiftK ((fun k : Fin n => if (k : ℕ) = 0 then X - C ξ else 0) k) ξ *
      brK n F ξ η ^ (k : ℕ)) = PowerSeries.X := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [shiftK]
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this, shiftK]
    · simp
  rw [hsum, PowerSeries.order_X]
  rfl

/-- The constant `1` at an affine non-branch point: order `0`. -/
lemma ordK_one_aff (n : ℕ) (hn : 0 < n) (F : K[X]) (ξ η : K) (hη : η ≠ 0) :
    ordK n F (fun k => if (k : ℕ) = 0 then 1 else 0) (some (ξ, η)) = 0 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin n, shiftK ((fun k : Fin n => if (k : ℕ) = 0 then (1 : K[X]) else 0) k) ξ *
      brK n F ξ η ^ (k : ℕ)) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [shiftK]
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this, shiftK]
    · simp
  rw [hsum, PowerSeries.order_one]
  rfl

/-- The norm of `y` on `y³ = F` is `F`. -/
lemma nrmK_y3 (F : K[X]) : nrmK 3 F (fun k => if (k : ℕ) = 1 then 1 else 0) = F := by
  simp [nrmK, Matrix.det_fin_three, mulMatK]

/-- The norm of `x` on `y³ = F` is `x³`. -/
lemma nrmK_x3 (F : K[X]) : nrmK 3 F (fun k => if (k : ℕ) = 0 then X else 0) = X ^ 3 := by
  simp [nrmK, Matrix.det_fin_three, mulMatK]
  ring

/-- `x` at `∞` on `y³ = F`: order `−3`. -/
lemma ordK_x_inf3 (F : K[X]) : ordK 3 F (fun k => if (k : ℕ) = 0 then X else 0) none = ((-3 : ℤ) : WithTop ℤ) := by
  simp only [ordK, nrmK_x3, pow_ne_zero 3 X_ne_zero, ite_false, natDegree_X_pow]
  rfl

/-- `y` at `∞` on `y³ = F` (`F ≠ 0`): order `−deg F`. -/
lemma ordK_y_inf3 (F : K[X]) (hF : F ≠ 0) :
    ordK 3 F (fun k => if (k : ℕ) = 1 then 1 else 0) none = ((-(F.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  simp only [ordK, nrmK_y3, hF, ite_false]

/-- `y` at a branch point `(ξ, 0)`, `ξ` a simple root of `F`, on `y³ = F`: order `1`. -/
lemma ordK_y_branch3 (F : K[X]) (ξ : K) (hroot : F.IsRoot ξ) (hsimple : ¬ F.derivative.IsRoot ξ) :
    ordK 3 F (fun k => if (k : ℕ) = 1 then 1 else 0) (some (ξ, 0)) = 1 := by
  simp only [ordK, ne_eq, not_true_eq_false, ite_false, nrmK_y3]
  have h1 : (shiftK F ξ).order = 1 := by
    rw [shiftK, ← taylor_apply]
    refine PowerSeries.order_eq_nat.2 ⟨?_, fun i hi => ?_⟩
    · rw [Polynomial.coeff_coe, taylor_coeff_one]; exact hsimple
    · obtain rfl : i = 0 := by omega
      rw [Polynomial.coeff_coe, taylor_coeff_zero]; exact hroot
  rw [h1]; rfl

/-- **Control (`gcd ≠ 1`, the lead 2026-11-18).** On `y² = x⁴ + 1` (`gcd(2, 4) = 2`) there are two
places at infinity, each unramified over `x = ∞`, where `x` has order `−1`. `ordK` at `∞` gives `−2`
(their sum), the order at neither. -/
lemma ordK_x_inf_x4 :
    ordK 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then X else 0) none = ((-2 : ℤ) : WithTop ℤ) := by
  have hN : nrmK 2 (X ^ 4 + 1 : ℚ[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then (X : ℚ[X]) else 0) = X ^ 2 := by
    rw [nrmK, Matrix.det_fin_two]; simp only [mulMatK]; norm_num; ring
  simp only [ordK, hN, pow_ne_zero 2 X_ne_zero, ite_false, natDegree_X_pow]
  rfl

/-- **Control (`gcd ≠ 1`).** `y − x²` on `y² = x⁴ + 1`: its norm is `x⁴ − (x⁴ + 1) = −1`, so `ordK` at
`∞` is `0`, while its orders at the two places at infinity are `2` (where `y ∼ x²`:
`y − x² = 1/(y + x²)`) and `−2` (where `y ∼ −x²`). -/
lemma ordK_ysubx2_inf_x4 :
    ordK 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) none = 0 := by
  have hN : nrmK 2 (X ^ 4 + 1 : ℚ[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then -X ^ 2 else 1) = -1 := by
    rw [nrmK, Matrix.det_fin_two]; simp only [mulMatK]; norm_num; ring
  simp only [ordK, hN, neg_eq_zero, one_ne_zero, ite_false, natDegree_neg, natDegree_one]
  rfl

/-- The curve equation, on an instance: `(2, 3)` is on `y² = x³ + 1`. -/
lemma onCurveK_e31 : onCurveK 2 ((X ^ 3 + 1 : ℚ[X])) (some ((2 : ℚ), (3 : ℚ))) := by
  simp [onCurveK]; norm_num

end Sanity

section SanityPadic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **On `C̄` itself (v2, review L-1).** The reduction of `y² = x³ + 1`, at its branch point
`(−1, 0)`: `x + 1` has order `2` (its norm is `(x + 1)²`), in every residue characteristic. -/
lemma ordK_red_e31_branch :
    ordK 2 (redPoly (p := p) (X ^ 3 + 1)) (fun k => if (k : ℕ) = 0 then redPoly (p := p) (X + 1) else 0)
      (some (-1, 0)) = 2 := by
  have h1 : redPoly (p := p) (X + 1 : Polynomial ℚ) = X + 1 := by
    have h := redPoly_map_int (p := p) (X + 1 : Polynomial ℤ)
    rwa [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one] at h
  have hF : redPoly (p := p) (X ^ 3 + 1 : Polynomial ℚ) = X ^ 3 + 1 := by
    have h := redPoly_map_int (p := p) (X ^ 3 + 1 : Polynomial ℤ)
    rwa [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h
  rw [hF, h1]
  simp only [ordK, ne_eq, not_true_eq_false, ite_false]
  have hN : nrmK 2 (X ^ 3 + 1 : (𝓀[𝕂])[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then (X + 1 : (𝓀[𝕂])[X]) else 0) =
      (X + 1) ^ 2 := by
    rw [nrmK, Matrix.det_fin_two]
    simp only [mulMatK]
    norm_num
    ring
  rw [hN]
  have : (shiftK ((X + 1 : (𝓀[𝕂])[X]) ^ 2) (-1)).order = 2 := by
    rw [shiftK]
    have : (((X + 1 : (𝓀[𝕂])[X]) ^ 2).comp (X + C (-1))) = X ^ 2 := by simp
    rw [this, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.order_X_pow]
    rfl
  rw [this]; rfl

/-- **`ā` on an instance (v2).** `a = p/x` (`b = p`, `q = x`, `n = 1`): the numerator's content is
`1`, so `ā = (1, x)` (pins `pCont`'s value, `primB`'s sign, and which input is the denominator). -/
lemma redFn_p : redFn (p := p) (fun _ : Fin 1 => Polynomial.C (p : ℚ)) X = (fun _ => 1, X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : pCont p (fun _ : Fin 1 => Polynomial.C (p : ℚ)) = 1 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 => (Polynomial.C (p : ℚ)).support) = {⟨0, 0⟩} := by
      rw [Polynomial.support_C hp0]; rfl
    rw [pCont, hs, Finset.inf_singleton]
    simp only [Polynomial.coeff_C_zero, padicValRat.self (Fact.out : p.Prime).one_lt]
    rfl
  have hcX : pCont p (fun _ : Fin 1 => (X : Polynomial ℚ)) = 0 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 => (X : Polynomial ℚ).support) = {⟨0, 1⟩} := by
      rw [Polynomial.support_X]; rfl
    rw [pCont, hs, Finset.inf_singleton, Polynomial.coeff_X_one, padicValRat.one]
    rfl
  have hr1 : redPoly (p := p) (1 : Polynomial ℚ) = 1 := by
    have h := redPoly_map_int (p := p) 1
    rwa [Polynomial.map_one, Polynomial.map_one] at h
  ext k
  · simp only [redFn, primB, hc]
    rw [← Polynomial.C_mul, zpow_neg_one, inv_mul_cancel₀ hp0, Polynomial.C_1, hr1]
  · simp only [redFn, primB, hcX, neg_zero, zpow_zero, Polynomial.C_1, one_mul, redPoly_X]

end SanityPadic

end Risch.G5

/-! # ADR 0038 amendment D tests (v2). The definitions are not computable (`ℚ̄_p`, its residue
field); the evidence is proved lemmas (proofs-on mutants): the draft's sanity lemmas and these.

From the review (`notes/reviews/2026-11-18-adr38D.md`, its `RevD.lean`, kept as permanent tests;
L-1, M-2, H-1): the branch exercised on both sheets, `redPoly` by value on a coefficient other than
`0`, `1`, the reducible-reduction control (M-2: `y² = p·x³ + 1` reduces to `y² = 1`, where the
primitive `y − 1` has order `⊤`: D-S1 needs `goodRed5`), and a nonzero polynomial with order `0` at a
non-root (H-1: why a transcendental point lies over no place). Only `rev_redPoly_two`'s proof changed
(L-2's `redPoly`). -/

namespace Risch.G5

open Polynomial

section RevBranch

variable {K : Type*} [Field K]

/-- Square roots in `K⟦t⟧` with a nonzero constant term are unique given that term (`2 ≠ 0`). -/
lemma rev_sq_unique (h2 : (2 : K) ≠ 0) {Y G : PowerSeries K} (hY : Y ^ 2 = G ^ 2)
    (h0 : PowerSeries.constantCoeff Y = PowerSeries.constantCoeff G)
    (hG : PowerSeries.constantCoeff G ≠ 0) : Y = G := by
  have : (Y - G) * (Y + G) = 0 := by rw [mul_comm, ← sq_sub_sq, hY, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_add, h0, map_zero, ← two_mul] at hc
    exact hG ((mul_eq_zero.1 hc).resolve_left h2)

/-- `brK 2 F ξ η` is the square root `G` when one exists. -/
lemma rev_brK_two (h2 : (2 : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0) (G : PowerSeries K)
    (hG : G ^ 2 = shiftK F ξ) (hG0 : PowerSeries.constantCoeff G = η) : brK 2 F ξ η = G := by
  have h : ∃ Y : PowerSeries K, Y ^ 2 = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η := ⟨G, hG, hG0⟩
  obtain ⟨h1, h2'⟩ := brK_spec 2 F ξ η h
  exact rev_sq_unique h2 (h1.trans hG.symm) (h2'.trans hG0.symm) (hG0 ▸ hη)

/-- **The branch is exercised (review L-1).** `y − 1` on `y² = x²` at `(1, 1)`: order `1`
(`Y = 1 + t`). The draft's sanity lemmas read only `brK ^ 0`. -/
lemma rev_ordK_y_sub_sheet (h2 : (2 : K) ≠ 0) :
    ordK 2 (X ^ 2 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) (some (1, 1)) = 1 := by
  have hB : brK 2 (X ^ 2 : K[X]) 1 1 = 1 + PowerSeries.X := by
    refine rev_brK_two h2 _ _ _ one_ne_zero _ ?_ (by simp)
    simp [shiftK, add_comm]
  simp only [ordK, ne_eq, one_ne_zero, not_false_eq_true, ite_true, hB]
  have hs : (∑ k : Fin 2, shiftK ((fun k : Fin 2 => if (k : ℕ) = 0 then (-1 : K[X]) else 1) k) 1 *
      (1 + PowerSeries.X) ^ (k : ℕ)) = PowerSeries.X := by
    simp [Fin.sum_univ_two, shiftK]
  rw [hs, PowerSeries.order_X]; rfl

/-- The other sheet: `y − 1` at `(1, −1)`: order `0`. -/
lemma rev_ordK_y_sub_other (h2 : (2 : K) ≠ 0) :
    ordK 2 (X ^ 2 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) (some (1, -1)) = 0 := by
  have hB : brK 2 (X ^ 2 : K[X]) 1 (-1) = -(1 + PowerSeries.X) := by
    refine rev_brK_two h2 _ _ _ (neg_ne_zero.2 one_ne_zero) _ ?_ (by simp)
    rw [neg_sq]; simp [shiftK, add_comm]
  simp only [ordK, ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true, ite_true, hB]
  have hs : (∑ k : Fin 2, shiftK ((fun k : Fin 2 => if (k : ℕ) = 0 then (-1 : K[X]) else 1) k) 1 *
      (-(1 + PowerSeries.X)) ^ (k : ℕ)) = -(2 : PowerSeries K) - PowerSeries.X := by
    simp [Fin.sum_univ_two, shiftK]; ring
  rw [hs]
  have : (-(2 : PowerSeries K) - PowerSeries.X).order = 0 := by
    by_contra hne
    have := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne
    simp at this
    exact h2 this
  rw [this]; rfl

/-- **Open question 3's weaker D-S1 is false (review M-2).** On `y² = 1` (the reduction of
`y² = p·x³ + 1`, whose leading coefficient is not a unit), the primitive `b = y − 1` has order `⊤`
at `(ξ, 1)`: its reduction is a zero divisor. -/
lemma rev_ordK_reducible (h2 : (2 : K) ≠ 0) (ξ : K) :
    ordK 2 (1 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) (some (ξ, 1)) = ⊤ := by
  have hB : brK 2 (1 : K[X]) ξ 1 = 1 := by
    refine rev_brK_two h2 _ _ _ one_ne_zero _ ?_ (by simp)
    simp [shiftK]
  simp only [ordK, ne_eq, one_ne_zero, not_false_eq_true, ite_true, hB]
  have hs : (∑ k : Fin 2, shiftK ((fun k : Fin 2 => if (k : ℕ) = 0 then (-1 : K[X]) else 1) k) ξ *
      (1 : PowerSeries K) ^ (k : ℕ)) = 0 := by
    simp [Fin.sum_univ_two, shiftK]
  rw [hs, PowerSeries.order_zero]; rfl

/-- Its norm is `0` too (`1 − F` with `F = 1`), so the recipe at a branch point would also give `⊤`. -/
lemma rev_nrmK_reducible : nrmK 2 (1 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) = 0 := by
  simp [nrmK, Matrix.det_fin_two, mulMatK]


/-- **D-S2's failure at a transcendental point (review H-1).** At an affine point `(ξ, η)`, `η ≠ 0`,
a polynomial `π(x)` with `π(ξ) ≠ 0` has order `0`. For `ξ ∈ ℚ̄_p` transcendental over `ℚ`, this holds
for every nonzero `π ∈ ℚ[x]`, but every finite place contains some nonzero `π(x)`. -/
lemma rev_ordK_poly_nonroot (n : ℕ) (hn : 0 < n) (F : K[X]) (ξ η : K) (hη : η ≠ 0) (π : K[X])
    (hπ : π.eval ξ ≠ 0) :
    ordK n F (fun k => if (k : ℕ) = 0 then π else 0) (some (ξ, η)) = 0 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin n, shiftK ((fun k : Fin n => if (k : ℕ) = 0 then π else 0) k) ξ *
      brK n F ξ η ^ (k : ℕ)) = shiftK π ξ := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this, shiftK]
    · simp
  rw [hsum]
  have : (shiftK π ξ).order = 0 := by
    by_contra hne
    have h0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne
    rw [shiftK, ← taylor_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, taylor_coeff_zero] at h0
    exact hπ h0
  rw [this]; rfl

end RevBranch

section RevPadic

open Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `redPoly` on a coefficient other than `0`, `1` (review L-1: `redPoly_X` alone does not pin
`rd`'s argument). -/
lemma rev_redPoly_two : redPoly (p := p) (Polynomial.C (2 : ℚ)) = Polynomial.C (2 : 𝓀[𝕂]) := by
  have h := redPoly_map_int (p := p) (Polynomial.C 2)
  rwa [Polynomial.map_C, Polynomial.map_C, eq_intCast, eq_intCast, Int.cast_ofNat, Int.cast_ofNat] at h

end RevPadic

end Risch.G5


/-! # Re-review guards (amendment D v2 re-review, `notes/reviews/2026-11-18-adr38Dv2.md`, its
`RevD2.lean`, kept as permanent tests; L-1, L-3, L-5): D8 by value (`rev_overPl_vanish`), `ā` on a
two-coefficient instance (Y1, Y2: `rev_redFn_two`), and the `gcd ≠ 1` norm at `∞`. Copied
unchanged; `rev_overPl_vanish`'s second `first` alternative is unused on the draft (a linter
warning) and is kept on purpose: it keeps the proof valid under Y3, so Y3 is not caught by brittleness. -/

namespace Risch.G5

open Polynomial Risch.GC Valued

section RevD2

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D8 guard.** A point over a finite place is a zero of every element of the place's prime in `R`.
False when `OverPl` drops its vanishing condition (every on-curve point over every finite place). -/
lemma rev_overPl_vanish (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ξ η : 𝕂)
    (hP : OverPl (p := p) C f (.inl v) (some (ξ, η)))
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hv : Place.val C (.inl v) z < 1) :
    (∑ k : Fin C.n, (toKK (p := p) (b k)).eval ξ * η ^ (k : ℕ)) = 0 :=
  by first | exact hP.2 z b hz hv | exact hP.2 z b hz hv.le

/-- **`ā` on a two-coefficient instance.** `a = (p·x + p²)/(p·x)`: the numerator's content is the
*least* valuation (`1`, not `2`) and the denominator is made primitive too, so `ā = (x, x)`
(`p` reduces to `0`). -/
lemma rev_redFn_two :
    redFn (p := p) (fun _ : Fin 1 => Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2))
      (Polynomial.C (p : ℚ) * X) = (fun _ => X, X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpk : ((p : ℕ) : 𝓀[𝕂]) = 0 := CharP.cast_eq_zero _ p
  have hv1 : padicValRat p (p : ℚ) = 1 := padicValRat.self (Fact.out : p.Prime).one_lt
  have hv2 : padicValRat p ((p : ℚ) ^ 2) = 2 := by
    rw [padicValRat.pow (q := (p : ℚ)), hv1]; norm_num
  have hsupp : (Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2)).support = {0, 1} := by
    ext i
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Finset.mem_insert, Finset.mem_singleton]
    rcases i with _ | _ | i <;> simp [hp0]
  have hc : pCont p (fun _ : Fin 1 => Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2)) = 1 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 =>
        (Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2)).support) = {⟨0, 0⟩, ⟨0, 1⟩} := by
      rw [hsupp]; decide
    rw [pCont, hs, Finset.inf_insert, Finset.inf_singleton]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num [hv1, hv2]
  have hsuppq : (Polynomial.C (p : ℚ) * X).support = {1} := by
    rw [Polynomial.support_C_mul_X hp0]
  have hcq : pCont p (fun _ : Fin 1 => Polynomial.C (p : ℚ) * X) = 1 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 => (Polynomial.C (p : ℚ) * X).support) = {⟨0, 1⟩} := by
      rw [hsuppq]; rfl
    rw [pCont, hs, Finset.inf_singleton, Polynomial.coeff_C_mul_X, ite_eq_left_iff.2 (fun h => absurd rfl h), hv1]
    rfl
  have hX : redPoly (p := p) ((X : Polynomial ℚ) + Polynomial.C (p : ℚ)) = X := by
    have h := redPoly_map_int (p := p) (X + ((p : ℕ) : ℤ[X]))
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_natCast, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_natCast, CharP.cast_eq_zero (𝓀[𝕂])[X] p, add_zero] at h
    rw [← h, ← map_natCast Polynomial.C p]
  ext k
  · simp only [redFn, primB, hc]
    rw [← hX]; congr 1
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, zpow_neg_one,
      inv_mul_cancel₀ hp0, Polynomial.C_1, one_mul]
    congr 1
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
  · simp only [redFn, primB, hcq]
    rw [← mul_assoc, ← Polynomial.C_mul, zpow_neg_one, inv_mul_cancel₀ hp0,
      Polynomial.C_1, one_mul, redPoly_X]

end RevD2

section RevGcd

/-- **`gcd ≠ 1` control (the lead's decision).** On `y² = x⁴ + 1` the norm of `y − x²` is `−1`, so
`ordK` at `∞` is `0`; the orders at the two places at infinity are `2` and `−2` (argued). -/
lemma rev_ordK_inf_gcd2 :
    ordK 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) none = 0 := by
  have hN : nrmK 2 (X ^ 4 + 1 : ℚ[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then -X ^ 2 else 1) = -1 := by
    rw [nrmK, Matrix.det_fin_two]; simp only [mulMatK]; norm_num; ring
  simp only [ordK, hN, neg_eq_zero, one_ne_zero, ite_false, natDegree_neg, natDegree_one]
  rfl

end RevGcd

end Risch.G5
