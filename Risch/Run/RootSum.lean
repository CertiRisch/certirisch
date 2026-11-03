import Risch.Run.Map
import Risch.Run.PowerSums

/-!
# Root sums with D5's evidence, generic over a computable differential field (P10b, S14′)

`RootSumG K`: a root sum `Σ_{R(α)=0} α·log S(α)` (`R ∈ ℚ[z]`, `S ∈ K[z]`) with D5's evidence:
- the squarefree witness `u·R + v·R′ = 1`;
- the inverse `S·A − B = R·Q`, `B ≠ 0`;
- the reduction `e·z·(DS)·A = g + R·H`, `e ≠ 0`, `deg g < deg R`;
- `deg R ≥ 1` and `R(0) ≠ 0` (no vacuous root sums, L-3).

`rootOkG` checks these conditions (no gcd). `contribG` is the trace `(Σⱼ pⱼ·gⱼ)/(e·B)`, with the
power sums `pⱼ` by Newton's identities.

**`contribG_sound`** (the per-root-sum lemma, review M-1): for any differential ring hom
`ψ : K →+* L` and algebraically closed constants `C ⊆ L`,
`ψ (contribG rs) = Σ_{α ∈ roots of R in C, distinct} α·logDeriv (S(α))`.
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

/-- `ℚ`-coefficients into `K` (computable). -/
def toK (K : Type*) [Field K] [DecidableEq K] [CharZero K] (r : Poly ℚ) : Poly K :=
  CompPoly.CPolynomial.mapRingHom (Rat.castHom K) r

theorem toPoly_toK (K : Type*) [Field K] [DecidableEq K] [CharZero K] (r : Poly ℚ) :
    CompPoly.CPolynomial.toPoly (toK K r) =
      (CompPoly.CPolynomial.toPoly r).map (Rat.castHom K) :=
  CompPoly.CPolynomial.toPoly_mapRingHom _ _

/-- The derivation on coefficients (`z` is a constant): P4's `polyDM` with `η = 0`. -/
def dz {K : Type*} [Field K] [DecidableEq K] [Differential K] (p : Poly K) : Poly K :=
  Poly.polyDM 0 p

/-- `eᵢ`, computed. -/
def esymmC (r : Poly ℚ) (i : ℕ) : ℚ :=
  if i ≤ r.natDegree then (-1) ^ i * r.coeff (r.natDegree - i) / r.leadingCoeff else 0

theorem esymmC_eq (r : Poly ℚ) : esymmC r = esymmQ (CompPoly.CPolynomial.toPoly r) := by
  funext i
  simp only [esymmC, esymmQ, CompPoly.CPolynomial.natDegree_toPoly,
    CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.leadingCoeff_toPoly]

/-- The power sums `p₀ … p_{n−1}` of `R` (`n = deg R`), computed. -/
def powerSumsC (r : Poly ℚ) : List ℚ := psList (esymmC r) r.natDegree r.natDegree

theorem powerSumsC_eq (r : Poly ℚ) :
    powerSumsC r = powerSumsQ (CompPoly.CPolynomial.toPoly r)
      (CompPoly.CPolynomial.toPoly r).natDegree := by
  rw [powerSumsC, powerSumsQ, esymmC_eq, CompPoly.CPolynomial.natDegree_toPoly]

/-- **A root sum with D5's evidence** (`RootSumX` of Appendix H v5, over a general `K`). -/
structure RootSumG (K : Type*) [Field K] where
  R : Poly ℚ
  S : Poly K
  u : Poly ℚ
  v : Poly ℚ
  A : Poly K
  B : K
  Q : Poly K
  e : ℚ
  g : Poly K
  H : Poly K

section Generic

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **The per-root-sum check** (no gcd). -/
def rootOkG (rs : RootSumG K) : Bool :=
  decide (rs.R ≠ 0) && decide (1 ≤ rs.R.natDegree) && decide (rs.R.eval 0 ≠ 0) &&
  decide (rs.u * rs.R + rs.v * CompPoly.CPolynomial.derivative rs.R = 1) &&
  decide (rs.B ≠ 0) && decide (rs.e ≠ 0) &&
  decide (rs.g = 0 ∨ rs.g.natDegree < rs.R.natDegree) &&
  decide (rs.S * rs.A - CompPoly.CPolynomial.C rs.B = toK K rs.R * rs.Q) &&
  decide (CompPoly.CPolynomial.C ((rs.e : ℚ) : K) * CompPoly.CPolynomial.X * dz rs.S * rs.A =
    rs.g + toK K rs.R * rs.H)

/-- **Its contribution** `(Σⱼ pⱼ·gⱼ)/(e·B)`. -/
def contribG (rs : RootSumG K) : K :=
  (∑ j ∈ Finset.range rs.R.natDegree, (((powerSumsC rs.R).getD j 0 : ℚ) : K) * rs.g.coeff j) /
    (((rs.e : ℚ) : K) * rs.B)

end Generic

/-- At a constant point, the derivative of an evaluation is the evaluation of the coefficient
derivatives. -/
theorem deriv_eval_of_const {L : Type*} [Field L] [Differential L] (p : L[X]) {a : L}
    (ha : a′ = 0) : (p.eval a)′ = (Differential.mapCoeffs p).eval a := by
  have hle : (Differential.mapCoeffs p).natDegree < p.natDegree + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [Differential.coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hi, Derivation.map_zero])
  rw [eval_eq_sum_range' (Nat.lt_succ_self p.natDegree), eval_eq_sum_range' hle, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.leibniz, Derivation.leibniz_pow, ha, smul_eq_mul,
    Differential.coeff_mapCoeffs]
  ring

section Sound

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]
  {L : Type*} [Field L] [CharZero L] [Differential L]
  {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [DecidableEq C]

/-- **The per-root-sum lemma** (P10b review M-1): a root sum passing `rootOkG` contributes the sum
over the distinct roots `α ∈ C` of `R` of `α·logDeriv S(α)`, under any differential ring hom
`ψ : K →+* L` (the model `emb`, or a realization). -/
theorem contribG_sound (ψ : K →+* L) (hψ : ∀ x, ψ x′ = (ψ x)′)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (rs : RootSumG K) (h : rootOkG rs = true) :
    ψ (contribG rs) =
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv ((pm ψ rs.S).eval (algebraMap C L α)) := by
  simp only [rootOkG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR0, hdeg⟩, -⟩, hsq⟩, hB⟩, he⟩, hg⟩, hinv⟩, hred⟩ := h
  set Rq := CompPoly.CPolynomial.toPoly rs.R with hRq
  set n := rs.R.natDegree
  have hRq0 : Rq ≠ 0 := by
    rw [hRq, Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]; exact hR0
  have hnq : Rq.natDegree = n := (CompPoly.CPolynomial.natDegree_toPoly _).symm
  -- the composite `ℚ → L`
  have hQL : (algebraMap C L).comp (algebraMap ℚ C) = (ψ.comp (Rat.castHom K)) :=
    RingHom.ext_rat _ _
  -- `R` mapped to `L` vanishes at the image of a root
  have hRpm : pm ψ (toK K rs.R) = Rq.map ((algebraMap C L).comp (algebraMap ℚ C)) := by
    rw [pm, toPoly_toK, Polynomial.map_map, hQL]
  have hroot : ∀ α ∈ (Rq.map (algebraMap ℚ C)).roots,
      (pm ψ (toK K rs.R)).eval (algebraMap C L α) = 0 := by
    intro α hα
    have hP : Rq.map (algebraMap ℚ C) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr hRq0
    have h0 : (Rq.map (algebraMap ℚ C)).eval α = 0 := ((mem_roots hP).mp hα).eq_zero
    rw [hRpm, ← Polynomial.map_map, eval_map, eval₂_at_apply, h0, map_zero]
  -- squarefree, so the roots are distinct
  have hsep : Rq.Separable := by
    refine ⟨CompPoly.CPolynomial.toPoly rs.u, CompPoly.CPolynomial.toPoly rs.v, ?_⟩
    have := congrArg CompPoly.CPolynomial.toPoly hsq
    rwa [CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.derivative_toPoly,
      CompPoly.CPolynomial.toPoly_one] at this
  have hnodup := nodup_roots (hsep.map (f := algebraMap ℚ C))
  -- at each root: `α·logDeriv S(α) = g(α)/(e·B)`
  have hψB : ψ rs.B ≠ 0 := (map_ne_zero ψ).mpr hB
  have hpt : ∀ α ∈ (Rq.map (algebraMap ℚ C)).roots,
      algebraMap C L α * Differential.logDeriv ((pm ψ rs.S).eval (algebraMap C L α)) =
        (pm ψ rs.g).eval (algebraMap C L α) / ((rs.e : L) * ψ rs.B) := by
    intro α hα
    have hr := hroot α hα
    have h1 := congrArg (fun p => (pm ψ p).eval (algebraMap C L α)) hinv
    simp only [pm_sub, pm_mul, pm_C, eval_sub, eval_mul, eval_C, hr, zero_mul] at h1
    have h2 := congrArg (fun p => (pm ψ p).eval (algebraMap C L α)) hred
    simp only [pm_mul, pm_add, pm_C, pm_X, eval_mul, eval_add, eval_C, eval_X, hr,
      zero_mul, add_zero] at h2
    have hSA : (pm ψ rs.S).eval (algebraMap C L α) * (pm ψ rs.A).eval (algebraMap C L α) =
        ψ rs.B := sub_eq_zero.mp h1
    have hS : (pm ψ rs.S).eval (algebraMap C L α) ≠ 0 := fun h0 => hψB (by rw [← hSA, h0, zero_mul])
    have hdz : pm ψ (dz rs.S) = Differential.mapCoeffs (pm ψ rs.S) := by
      rw [dz, pm_polyDM ψ hψ, pm_zero]
      ext i
      simp [Differential.implicitDeriv, Differential.coeff_mapCoeffs]
    have hd : ((pm ψ rs.S).eval (algebraMap C L α))′ = (pm ψ (dz rs.S)).eval (algebraMap C L α) := by
      rw [hdz]; exact deriv_eval_of_const _ (hconst α)
    have heL : ((rs.e : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr he
    rw [map_ratCast] at h2
    rw [Differential.logDeriv, hd, mul_div_assoc', div_eq_div_iff hS (mul_ne_zero heL hψB), ← hSA,
      ← h2]
    ring
  -- sum over the distinct roots
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]
  rw [Multiset.map_congr rfl hpt]
  rw [contribG, map_div₀, map_mul, map_ratCast, map_sum]
  rw [Multiset.sum_map_div]
  congr 1
  -- `Σ_α g(α) = Σⱼ pⱼ·gⱼ`
  have hgdeg : (pm ψ rs.g).natDegree < n := by
    rw [natDegree_pm]
    rcases hg with h0 | h0
    · rw [h0]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg
    · exact h0
  have hsum : ∀ α, (pm ψ rs.g).eval (algebraMap C L α) =
      ∑ j ∈ Finset.range n, ψ (rs.g.coeff j) * algebraMap C L α ^ j := fun α => by
    rw [eval_eq_sum_range' hgdeg]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_pm]
  rw [Multiset.map_congr rfl fun α _ => hsum α, Multiset.sum_map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [map_mul, Multiset.sum_map_mul_left, map_ratCast, mul_comm]
  congr 1
  have hps := powerSumsQ_spec (C := C) Rq hRq0 j (by rw [hnq]; exact hj)
  rw [hnq] at hps
  rw [powerSumsC_eq, ← hRq, hnq, ← map_ratCast (algebraMap C L), hps, mpsum, map_multiset_sum,
    Multiset.map_map]
  simp [Function.comp_def]

end Sound

end Risch.Run
