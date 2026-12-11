import Risch.AlgC.M4.P6.RamWit
import Risch.AlgC.M4.P6.ResField

/-!
# ADR 0062 P6 (§2.27, A): a checked witness at a ramified place of P (assembly)

Milestone 3's `exists_checked_of_resMapK` (G5/K/PlaceWit, unramified, Kummer) at a ramified place of class P, from
`ram_branch` (the normalized branch), `ram_hensel` (the Hensel data, `M = N + e − 1`), `unif_order` (the
uniformizer) and `ringHom_ext_OC_P` (the residue map).

This file: the bridge from `evalSerL` of the curve over the residue field to the `coefA` sums of `Risch.GC.K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `F(x, y)` over a `K`-algebra field, as `Σ aᵢ(x)·yⁱ` with `Risch.GC.K.coefA`. -/
lemma evalSerL_toPoly_map (C : Curve K) {L : Type} [Field L] [Algebra K L] (x y : PowerSeries L) :
    evalSerL (C.toPoly.map (mapRingHom (algebraMap K L))) x y =
      ∑ i ∈ Finset.range (C.n + 1), Polynomial.aeval x (CPolynomial.toPoly (coefA C i)) * y ^ i := by
  rw [← Risch.G5.K.sum_coefA C, Polynomial.map_sum]
  simp only [evalSerL, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, coe_mapRingHom, coe_eval₂RingHom, Polynomial.eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_def]
  congr 2
  ext c : 1
  rw [RingHom.comp_apply, PowerSeries.algebraMap_apply]

section Seed

variable {W : Type} [Inhabited W]

/-- **The ramified seed**: `x = α + c₀tᵉ`, the first `N` coefficients of `Y`, Hensel index `N + e − 1`. -/
noncomputable abbrev ramSeed (cπ cμ : W) (μ α : Poly K) (e N : ℕ) (c₀ ci : Kμ μ) (Y : PowerSeries (Kμ μ))
    (z0v dinvv : Kμ μ) (u r : List (Poly K)) : PlaceWK K W :=
  { πIrr := cπ, μ := μ, μIrr := cμ, α := α, e := e, c := liftK μ c₀, cinv := liftK μ ci,
    ys := (List.range N).map fun i => liftK μ (PowerSeries.coeff i Y), M := N + e - 1, z0 := liftK μ z0v,
    dinv := liftK μ dinvv, unif := u, resgen := r }

variable {cπ cμ : W} {μ α : Poly K} {e N : ℕ} {c₀ ci : Kμ μ} {Y : PowerSeries (Kμ μ)} {z0v dinvv : Kμ μ}
  {u r : List (Poly K)}

lemma xPS_ramSeed : Risch.GC.K.xPS (ramSeed cπ cμ μ α e N c₀ ci Y z0v dinvv u r) =
    PowerSeries.C (ev μ α) + PowerSeries.C c₀ * PowerSeries.X ^ e := by
  rw [Risch.GC.K.xPS]; simp only [ev_liftK]

lemma yPS_ramSeed : Risch.GC.K.yPS (ramSeed cπ cμ μ α e N c₀ ci Y z0v dinvv u r) = (PowerSeries.trunc N Y : PowerSeries (Kμ μ)) := by
  ext k
  rw [Risch.GC.K.yPS, PowerSeries.coeff_mk, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hk
  · simp [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, ev_liftK]
  · rw [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    simp

lemma aeval_eq_eval₂_map {L : Type} [Field L] [Algebra K L] (x : PowerSeries L) (c : K[X]) :
    Polynomial.aeval x c = (c.map (algebraMap K L)).eval₂ PowerSeries.C x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext a : 1
  rw [RingHom.comp_apply, PowerSeries.algebraMap_apply]

/-- **The seed's `fPS` is the shifted curve polynomial** (`fPS_seedW`'s form). -/
lemma fPS_ramSeed (C : Curve K) :
    Risch.GC.K.fPS C (ramSeed cπ cμ μ α e N c₀ ci Y z0v dinvv u r) =
      (C.toPoly.map (Polynomial.aeval (Risch.GC.K.xPS (ramSeed cπ cμ μ α e N c₀ ci Y z0v dinvv u r))).toRingHom).comp
        (Polynomial.C (PowerSeries.trunc N Y : PowerSeries (Kμ μ)) + Polynomial.C (PowerSeries.X ^ N) * X) := by
  rw [Risch.GC.K.fPS, Risch.GC.K.yZ, yPS_ramSeed, Risch.GC.list_sum_range, ← Risch.G5.K.sum_coefA C,
    Polynomial.map_sum, Polynomial.sum_comp]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, List.length_map, List.length_range]
  rfl

/-- The two ways to plug `x` into the curve's coefficients agree. -/
lemma map_aeval_eq (C : Curve K) (x : PowerSeries (Kμ μ)) :
    C.toPoly.map (Polynomial.aeval x).toRingHom =
      (C.toPoly.map (mapRingHom (algebraMap K (Kμ μ)))).map (eval₂RingHom PowerSeries.C x) := by
  rw [Polynomial.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, RingHom.comp_apply,
      coe_mapRingHom, Polynomial.map_C, coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [PowerSeries.algebraMap_apply]
  · simp

end Seed

section SeedHensel

variable {W : Type} [Inhabited W]

/-- **The ramified seed satisfies `extW_hensel`'s hypotheses.** For the branch `(x, y)` of `ram_branch` over
`Kμ = K[z]/μ` (`x = ev α + c₀tᵉ`, `F_y(x, y) = t^{e−1}·u`) and `N ≥ e`: `fPS = t^{N+e−1}·Ft`, `Ft(tail) = 0`,
`Ft′(z0)·dinv = 1` with `z0 = tail(0)` and `dinv = u(0)⁻¹`. -/
theorem ramSeed_hensel (C : Curve K) (μ α : Poly K) [Fact (Irreducible (CPolynomial.toPoly μ))]
    (cπ cμ : W) (u r : List (Poly K)) (e N : ℕ) (he : 1 ≤ e) (hNe : e ≤ N) (c₀ ci : Kμ μ)
    (y υ : PowerSeries (Kμ μ)) (hυ : PowerSeries.constantCoeff υ ≠ 0)
    (hF : evalSerL (C.toPoly.map (mapRingHom (algebraMap K (Kμ μ))))
      (PowerSeries.C (ev μ α) + PowerSeries.C c₀ * PowerSeries.X ^ e) y = 0)
    (hFy : evalSerL (derivative (C.toPoly.map (mapRingHom (algebraMap K (Kμ μ)))))
      (PowerSeries.C (ev μ α) + PowerSeries.C c₀ * PowerSeries.X ^ e) y = PowerSeries.X ^ (e - 1) * υ) :
    let tail := PowerSeries.mk fun k => PowerSeries.coeff (k + N) y
    let w := ramSeed cπ cμ μ α e N c₀ ci y (PowerSeries.constantCoeff tail)
      (PowerSeries.constantCoeff υ)⁻¹ u r
    ∃ Ft : (PowerSeries (Kμ μ))[X], Risch.GC.K.fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft ∧
      Ft.eval tail = 0 ∧ PowerSeries.constantCoeff tail = ev w.μ w.z0 ∧
      (Ft.map PowerSeries.constantCoeff).derivative.eval (ev w.μ w.z0) * ev w.μ w.dinv = 1 := by
  intro tail w
  obtain ⟨Ft, hFt, hFt0, hFt1⟩ := ram_hensel _ _ y υ e N he hNe hF hFy hυ
  refine ⟨Ft, ?_, hFt0, by simp [w, ev_liftK], ?_⟩
  · rw [fPS_ramSeed, xPS_ramSeed, map_aeval_eq]
    exact hFt
  · show (Ft.map PowerSeries.constantCoeff).derivative.eval (ev μ (liftK μ (PowerSeries.constantCoeff tail))) *
      ev μ (liftK μ (PowerSeries.constantCoeff υ)⁻¹) = 1
    rw [ev_liftK, ev_liftK, hFt1, mul_inv_cancel₀ hυ]

end SeedHensel

section UnifPoly

open IntermediateField

/-- **A uniformizer polynomial over `K`.** For `a₀, b₀` in a finite extension `L` of `K` (characteristic `0`):
some `G ∈ K[x][y]` has `G(a₀, ·)` with `b₀` a simple root (the minimal polynomial of `b₀` over `K(a₀)`, its
coefficients written as polynomials in `a₀`). -/
theorem exists_unif_poly {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] (a₀ b₀ : L) :
    ∃ G : K[X][X], ((G.map (mapRingHom (algebraMap K L))).map (evalRingHom a₀)).eval b₀ = 0 ∧
      (derivative ((G.map (mapRingHom (algebraMap K L))).map (evalRingHom a₀))).eval b₀ ≠ 0 := by
  classical
  set A := K⟮a₀⟯
  have hint : IsIntegral A b₀ := (IsIntegral.of_finite K b₀).tower_top
  set m := minpoly A b₀
  have hsep : m.Separable := (minpoly.irreducible hint).separable
  have hcoef : ∀ i, ∃ g : K[X], aeval a₀ g = (m.coeff i : L) := by
    intro i
    have hmem : (m.coeff i : L) ∈ A.toSubalgebra := (m.coeff i).2
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite K a₀).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, hg⟩
  choose g hg using hcoef
  set G : K[X][X] := ∑ i ∈ Finset.range (m.natDegree + 1), monomial i (g i) with hGdef
  have hG : (G.map (mapRingHom (algebraMap K L))).map (evalRingHom a₀) = m.map (algebraMap A L) := by
    ext i : 1
    rw [coeff_map, coeff_map, coeff_map, hGdef, finsetSum_coeff]
    by_cases hi : i < m.natDegree + 1
    · rw [Finset.sum_eq_single i (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd (Finset.mem_range.2 hi) h), coeff_monomial, if_pos rfl, coe_evalRingHom, coe_mapRingHom,
        Polynomial.eval_map, ← aeval_def, hg]
      rfl
    · rw [Finset.sum_eq_zero fun b hb => by
        rw [coeff_monomial, if_neg]; rintro rfl; exact hi (Finset.mem_range.1 hb),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  refine ⟨G, ?_, ?_⟩
  · rw [hG, eval_map, ← aeval_def]
    exact minpoly.aeval A b₀
  · rw [hG, derivative_map, eval_map, ← aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval A b₀)

end UnifPoly

end Risch.AlgC.M4.P6
