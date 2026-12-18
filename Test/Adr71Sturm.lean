import Risch.Sturm.Isolate

/-!
# ADR 0071 tests: F3's controls (§6, §13) and probes (§7)

The controls prove each perturbed statement false on a concrete instance. The probes are compiled `#guard`s against
the expected cells (lead, 2026-12-17), so each can fail.
-/

open Polynomial CompPoly Risch.Sturm

namespace Risch.Sturm.Adr71Test

/-! ## Helpers: `toR` of explicit polynomials, and `sturmVar` through the computable sequence -/

noncomputable def toRHom : QP →+* ℝ[X] := (Polynomial.mapRingHom (algebraMap ℚ ℝ)).comp CPolynomial.toPolyRingHom

theorem toRHom_apply (q : QP) : toRHom q = toR q := by
  simp [toRHom, toR, CPolynomial.toPolyRingHom_apply]

theorem toR_X : toR (CPolynomial.X : QP) = X := by rw [toR, CPolynomial.X_toPoly, Polynomial.map_X]

theorem toR_C (c : ℚ) : toR (CPolynomial.C c : QP) = C (c : ℝ) := by
  rw [toR, CPolynomial.C_toPoly, Polynomial.map_C]; rfl

theorem sturmVar_toR (p : QP) (x : ℚ) :
    sturmVar (sturmSeq (toR p) (derivative (toR p))) (x : ℝ) = varC (sturmSeqC p (CPolynomial.derivative p)) x := by
  rw [varC_eq, sturmSeqC_toR, toR_derivative]

/-- `X²(X − 2)`. -/
def pM : QP := CPolynomial.X ^ 2 * (CPolynomial.X - CPolynomial.C 2)

theorem toR_pM : toR pM = X ^ 2 * (X - C 2) := by
  rw [← toRHom_apply, pM, map_mul, map_pow, map_sub, toRHom_apply, toRHom_apply, toR_X, toR_C]; norm_num

theorem eval_pM (x : ℝ) : (toR pM).eval x = x ^ 2 * (x - 2) := by rw [toR_pM]; simp

theorem toR_pM_ne : toR pM ≠ 0 := fun h => by have := eval_pM 1; rw [h] at this; norm_num at this

theorem mem_roots_pM (x : ℝ) : x ∈ (toR pM).roots.toFinset ↔ x = 0 ∨ x = 2 := by
  rw [Multiset.mem_toFinset, mem_roots toR_pM_ne, IsRoot.def, eval_pM]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.1 h)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-! ## Controls (§6, §13) -/

/-- **F3-S′ as originally signed is false** (§13, the permanent control): `p = X²(X − 2)` on `(−3, 0]`, one root,
`sturmVar` difference 2 (every entry vanishes at the multiple root `0`). -/
theorem ctl_Ioc_multiple_root : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), a < b → p.eval a ≠ 0 →
    ((p.roots.toFinset.filter fun x => a < x ∧ x ≤ b).card : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b := by
  intro h
  have h' := h (toR pM) toR_pM_ne ((-3 : ℚ) : ℝ) ((0 : ℚ) : ℝ) (by norm_num) (by rw [eval_pM]; norm_num)
  rw [sturmVar_toR, sturmVar_toR] at h'
  have v1 : varC (sturmSeqC pM (CPolynomial.derivative pM)) (-3) = 2 := by decide +kernel
  have v2 : varC (sturmSeqC pM (CPolynomial.derivative pM)) 0 = 0 := by decide +kernel
  have hf : ((toR pM).roots.toFinset.filter fun x => ((-3 : ℚ) : ℝ) < x ∧ x ≤ ((0 : ℚ) : ℝ)) = {0} := by
    ext x
    simp only [Finset.mem_filter, mem_roots_pM, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · rw [h1] at h2; norm_num at h2
    · rintro rfl; norm_num
  rw [v1, v2, hf] at h'
  norm_num at h'

/-- **F3-S without `p.eval a ≠ 0` is false** (§6, instance corrected at the build: `X² − X` on `(0, 1)` violates
`p.eval b ≠ 0`, and at a simple root the formula still holds). `p = X²(X − 2)` on `(0, 1)`: no root, difference
`0 − 1 = −1`. -/
theorem ctl_Ioo_without_ha : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), a < b → p.eval b ≠ 0 →
    ((p.roots.toFinset.filter fun x => a < x ∧ x < b).card : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b := by
  intro h
  have h' := h (toR pM) toR_pM_ne ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) (by norm_num) (by rw [eval_pM]; norm_num)
  rw [sturmVar_toR, sturmVar_toR] at h'
  have v1 : varC (sturmSeqC pM (CPolynomial.derivative pM)) 0 = 0 := by decide +kernel
  have v2 : varC (sturmSeqC pM (CPolynomial.derivative pM)) 1 = 1 := by decide +kernel
  have hf : ((toR pM).roots.toFinset.filter fun x => ((0 : ℚ) : ℝ) < x ∧ x < ((1 : ℚ) : ℝ)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, mem_roots_pM, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) <;> norm_num
  rw [v1, v2, hf] at h'
  norm_num at h'

/-- `X`. -/
def pX : QP := CPolynomial.X

theorem toR_pX : toR pX = X := toR_X

/-- **F3-S without `a < b` is false** (§6): `p = X` on `(1, −1)`: no root, difference `0 − 1`. -/
theorem ctl_Ioo_without_lt : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), p.eval a ≠ 0 → p.eval b ≠ 0 →
    ((p.roots.toFinset.filter fun x => a < x ∧ x < b).card : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b := by
  intro h
  have h' := h (toR pX) (by rw [toR_pX]; exact X_ne_zero) ((1 : ℚ) : ℝ) ((-1 : ℚ) : ℝ)
    (by rw [toR_pX]; norm_num) (by rw [toR_pX]; norm_num)
  rw [sturmVar_toR, sturmVar_toR] at h'
  have v1 : varC (sturmSeqC pX (CPolynomial.derivative pX)) 1 = 0 := by decide +kernel
  have v2 : varC (sturmSeqC pX (CPolynomial.derivative pX)) (-1) = 1 := by decide +kernel
  have hf : ((toR pX).roots.toFinset.filter fun x => ((1 : ℚ) : ℝ) < x ∧ x < ((-1 : ℚ) : ℝ)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ h1 h2
    norm_num at h1 h2
    linarith
  rw [v1, v2, hf] at h'
  norm_num at h'

/-- `X²`. -/
def pS : QP := CPolynomial.X ^ 2

theorem toR_pS : toR pS = X ^ 2 := by rw [← toRHom_apply, pS, map_pow, toRHom_apply, toR_X]

/-- **F3-S counting with multiplicity is false** (§6): `p = X²` on `(−1, 1)`: two roots with multiplicity, Sturm
gives 1. -/
theorem ctl_Ioo_multiplicity : ¬ ∀ (p : ℝ[X]), p ≠ 0 → ∀ (a b : ℝ), a < b → p.eval a ≠ 0 → p.eval b ≠ 0 →
    (((p.roots.filter fun x => a < x ∧ x < b).card : ℕ) : ℤ) =
      sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b := by
  intro h
  have h' := h (toR pS) (by rw [toR_pS]; exact pow_ne_zero _ X_ne_zero) ((-1 : ℚ) : ℝ) ((1 : ℚ) : ℝ)
    (by norm_num) (by rw [toR_pS]; norm_num) (by rw [toR_pS]; norm_num)
  rw [sturmVar_toR, sturmVar_toR] at h'
  have v1 : varC (sturmSeqC pS (CPolynomial.derivative pS)) (-1) = 1 := by decide +kernel
  have v2 : varC (sturmSeqC pS (CPolynomial.derivative pS)) 1 = 0 := by decide +kernel
  rw [v1, v2, toR_pS, roots_X_pow, two_nsmul, Multiset.filter_add, Multiset.filter_singleton] at h'
  norm_num at h'

/-- **D-SVinf without `(-1) ^ natDegree` is false** (§6): with `sturmVarBot` read from the bare leading coefficients,
the count would be `0` for every `p`; but `X² − 1` has the root `1`. -/
theorem ctl_bot_without_sign : ¬ ∀ (p : ℝ[X]), p ≠ 0 →
    (p.roots.toFinset.card : ℤ) = ((sturmSeq p (derivative p)).map leadingCoeff).signVariations -
      sturmVarTop (sturmSeq p (derivative p)) := by
  intro h
  have hp : (X ^ 2 - 1 : ℝ[X]) ≠ 0 := fun h0 => by
    have := congrArg (eval 0) h0; simp at this
  have h' := h _ hp
  rw [sturmVarTop, sub_self] at h'
  have h1 : (1 : ℝ) ∈ (X ^ 2 - 1 : ℝ[X]).roots.toFinset := by simp [mem_roots hp]
  have := Finset.card_pos.2 ⟨1, h1⟩
  omega

/-- **F3-I without `p ≠ 0` is false** (§6): `isolate 0` is finite (here `[]`), but every real is a root of `0`. -/
theorem ctl_isolate_zero : ¬ ∀ x : ℝ, (toR 0).eval x = 0 → ∃ c ∈ isolate 0, x ∈ c.set := by
  intro h
  have h0 : isolate 0 = [] := by decide +kernel
  obtain ⟨c, hc, -⟩ := h 0 (by simp [toR])
  rw [h0] at hc
  simp at hc

/-- The unscaled step (CompPoly's `mod` without the rescaling). -/
def sturmSeqU (p q : QP) : List QP :=
  if p = 0 then [] else p :: sturmSeqU q (-(p.mod q))
termination_by if p = 0 then 0 else if q = 0 then 1 else 2 + q.natDegree
decreasing_by
  rename_i hp
  by_cases hq : q = 0
  · simp [hq, hp]
  · by_cases hr : -(p.mod q) = 0
    · simp only [hq, hr, hp, ↓reduceIte]; omega
    · simp only [hq, hr, hp, ↓reduceIte]
      have hq' : q.toPoly ≠ 0 := (CPolynomial.toPoly_eq_zero_iff q).not.2 hq
      have hr' : (-(p.mod q)).toPoly ≠ 0 := (CPolynomial.toPoly_eq_zero_iff _).not.2 hr
      have hst : (-(p.mod q)).toPoly = -(q.leadingCoeff⁻¹ • (p.toPoly % q.toPoly)) := by
        rw [toPoly_neg', CPolynomial.mod_toPoly_eq_smul_mod]
      rw [CPolynomial.natDegree_toPoly, CPolynomial.natDegree_toPoly q]
      have hlt : (-(q.leadingCoeff⁻¹ • (p.toPoly % q.toPoly))).degree < q.toPoly.degree := by
        rw [degree_neg]
        exact (degree_smul_le _ _).trans_lt (EuclideanDomain.mod_lt _ hq')
      have := Polynomial.natDegree_lt_natDegree hr' (by rw [hst]; exact hlt)
      omega

/-- **F3-C with CompPoly's unscaled `mod` is false** (§6): on `X² + 1`, `−2X` the unscaled sequence is not
Mathlib's (its third entry is `1/2`, Mathlib's `−1`). -/
theorem ctl_unscaled_mod :
    (sturmSeqU (CPolynomial.X ^ 2 + CPolynomial.C 1) (CPolynomial.C (-2) * CPolynomial.X)).map CPolynomial.toPoly ≠
      Polynomial.sturmSeq (CPolynomial.X ^ 2 + CPolynomial.C 1 : QP).toPoly
        (CPolynomial.C (-2) * CPolynomial.X : QP).toPoly := by
  rw [← sturmSeqC_toPoly]
  intro h
  have := List.map_injective_iff.2 CPolynomial.toPoly_injective h
  revert this
  decide +kernel

#guard (sturmSeqC (CPolynomial.X ^ 2 + CPolynomial.C 1) (CPolynomial.C (-2) * CPolynomial.X)).getD 2 0 =
  CPolynomial.C (-1)
#guard (sturmSeqU (CPolynomial.X ^ 2 + CPolynomial.C 1) (CPolynomial.C (-2) * CPolynomial.X)).getD 2 0 =
  CPolynomial.C (1 / 2)

/-! ## Probes (§7), as `#guard`s against the expected cells -/

-- The lead's probe: roots at successive midpoints, recorded exactly as point cells.
#guard isolateIcc ((CPolynomial.X - CPolynomial.C 1) * (CPolynomial.X - CPolynomial.C (1 / 2))) 0 2 =
  [.pt (1 / 2), .pt 1]
-- A root at a midpoint: `X(X − 1)` on `[−2, 2]` (the root bound is 2).
#guard isolate (CPolynomial.X * (CPolynomial.X - CPolynomial.C 1)) = [.pt 0, .pt 1]
#guard isolate CPolynomial.X = [.ivl (-1) 1]
-- Irrational roots: `X² − 2`, two open cells bracketing `∓√2`.
#guard isolate (CPolynomial.X ^ 2 - CPolynomial.C 2) = [.ivl (-3) 0, .ivl 0 3]
#guard match isolate (CPolynomial.X ^ 2 - CPolynomial.C 2) with
  | [.ivl l₁ u₁, .ivl l₂ u₂] => l₁ < u₁ && u₁ ≤ l₂ && l₂ < u₂ && l₂ * l₂ < 2 && 2 < u₂ * u₂ && 0 ≤ l₂ &&
      l₁ * l₁ > 2 && u₁ * u₁ < 2 && u₁ ≤ 0
  | _ => false
-- Roots at an end; the empty and one-point intervals; constants and zero.
#guard isolateIcc (CPolynomial.X - CPolynomial.C 1) 1 2 = [.pt 1]
#guard isolateIcc (CPolynomial.X - CPolynomial.C 1) 0 1 = [.pt 1]
#guard isolateIcc (CPolynomial.X - CPolynomial.C 1) 1 0 = []
#guard isolateIcc (CPolynomial.X - CPolynomial.C 1) 1 1 = [.pt 1]
#guard isolateIcc CPolynomial.X 1 1 = []
#guard isolate (CPolynomial.C 3) = []
#guard isolate 0 = []
-- Repeated roots: `(X − 1)²(X + 1)` has two distinct roots.
#guard isolate ((CPolynomial.X - CPolynomial.C 1) ^ 2 * (CPolynomial.X + CPolynomial.C 1)) = [.ivl (-2) 0, .ivl 0 2]
-- Roots at the root bound's scale.
#guard (isolate (CPolynomial.X - CPolynomial.C 100)).length = 1
#guard (isolate (CPolynomial.X ^ 2 - CPolynomial.C 1000000)).length = 2
-- Close roots: `1` and `1 + 1/1000`.
#guard (isolate ((CPolynomial.X - CPolynomial.C 1) * (CPolynomial.X - CPolynomial.C (1 + 1 / 1000)))).length = 2
-- Degree 10: `∏_{k=1}^{10} (X − k)`.
#guard (isolate ((List.range 10).foldr (fun k q => (CPolynomial.X - CPolynomial.C ((k : ℚ) + 1)) * q) 1)).length = 10
-- The trivial-output mutation `isolate := fun _ => []` meets F3-I's clauses (i), (iii), (iv); the `X² − 2` guards
-- above, and this one, refuse it.
#guard (isolate (CPolynomial.X ^ 2 - CPolynomial.C 2)) ≠ []

/-- **Probe (F3-S′ with `b` a root):** `X` on `(−1, 0]` has one root. -/
theorem probe_Ioc_root : ((X : ℝ[X]).roots.toFinset.filter fun x => (-1 : ℝ) < x ∧ x ≤ 0).card = 1 := by
  have h := card_roots_Ioc_eq_sturmVar (p := toR pX) (by rw [toR_pX]; exact X_ne_zero) (a := ((-1 : ℚ) : ℝ))
    (b := ((0 : ℚ) : ℝ)) (by norm_num) (by rw [toR_pX]; norm_num) (Or.inr (by rw [toR_pX]; simp))
  rw [sturmVar_toR, sturmVar_toR, toR_pX] at h
  have v1 : varC (sturmSeqC pX (CPolynomial.derivative pX)) (-1) = 1 := by decide +kernel
  have v2 : varC (sturmSeqC pX (CPolynomial.derivative pX)) 0 = 0 := by decide +kernel
  rw [v1, v2] at h
  push_cast at h
  exact_mod_cast h

/-- **Non-vacuity (F3-I):** `isolate (X² − 2)` is not empty (it holds a cell around `√2`), and each of its cells
holds exactly one real root. -/
theorem probe_isolate_sqrt2 : isolate (CPolynomial.X ^ 2 - CPolynomial.C 2) ≠ [] ∧
    ∀ c ∈ isolate (CPolynomial.X ^ 2 - CPolynomial.C 2),
      ∃! x, x ∈ c.set ∧ (toR (CPolynomial.X ^ 2 - CPolynomial.C 2)).eval x = 0 := by
  have hp : (CPolynomial.X ^ 2 - CPolynomial.C 2 : QP) ≠ 0 := by decide +kernel
  obtain ⟨h1, h2, -⟩ := isolate_spec hp
  refine ⟨fun h0 => ?_, h1⟩
  have hr : (toR (CPolynomial.X ^ 2 - CPolynomial.C 2)).eval (Real.sqrt 2) = 0 := by
    rw [← toRHom_apply, map_sub, map_pow, toRHom_apply, toRHom_apply, toR_X, toR_C]
    simp
  obtain ⟨c, hc, -⟩ := h2 _ hr
  rw [h0] at hc
  simp at hc

end Risch.Sturm.Adr71Test
