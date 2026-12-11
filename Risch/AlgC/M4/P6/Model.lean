import Risch.AlgC.M4.P6.Inf
import Risch.AlgC.M3.RedModel3

/-!
# ADR 0062 P6 (§2.27, signed off 2026-12-10): P's reduced model on `PtK3` (P6-D4–D6)

One model (decision 2): points are milestone 3's `PtK3 K = (K × K) ⊕ K`; the orders are
- **P6-D5** `ordP n F b`: at `.inl (ξ, η)`, `ordAff` along `parP` (D-S1 on P); at `.inr u`, milestone 3's
  `ordInfDatum` of P's datum `infDatumP n F`;
- **P6-D4** `onCurveP n F`: `F(ξ, η) = 0`, resp. `F_n(1, u) = 0`;
- **P6-D6** `LKqP`: milestone 3's `LKq3` with `onCurveP`/`ordP`.

The facts the count needs: `F(ξ, ·)` has degree `n` (`natDegree_fib`); the order of `q₀(x)` at affine points
(`ordP_cst_inl`) and at infinity (`ordP_cst_inr`: `−deg q₀`); affine orders are `≥ 0`; and conjugation
invariance (`ordP_inl_conj`).
-/

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.AlgC.M3 Risch.G5

section Model

variable {K : Type} [Field K]

/-- **P6-D4.** The curve on `PtK3`. -/
def onCurveP (n : ℕ) (F : K[X][X]) : PtK3 K → Prop
  | .inl (ξ, η) => evalAt F ξ η = 0
  | .inr u => (topF n F).IsRoot u

/-- **P6-D5.** The order on `PtK3`. -/
noncomputable def ordP (n : ℕ) (F : K[X][X]) (b : Fin n → K[X]) : PtK3 K → WithTop ℤ
  | .inl (ξ, η) => ofENat (ordAff F (bivOfVec b) ξ η)
  | .inr u => ordInfDatum (infDatumP n F) b u

/-- **P6-D6** (`LKq3` on P). -/
def LKqP (k : Type) [Field k] [Algebra k K] (n : ℕ) (F : k[X][X]) (q₀ : k[X]) (D : PtK3 K →₀ ℤ) :
    Set (Fin n → k[X]) :=
  {b | ∀ P, onCurveP n (F.map (mapRingHom (algebraMap k K))) P →
    ordP n (F.map (mapRingHom (algebraMap k K))) (cstK n (q₀.map (algebraMap k K))) P + ((-D P : ℤ) : WithTop ℤ) ≤
      ordP n (F.map (mapRingHom (algebraMap k K))) (fun i => (b i).map (algebraMap k K)) P}

/-- The genus of a smooth plane curve of degree `n`. -/
def genusP (n : ℕ) : ℕ := (n - 1) * (n - 2) / 2

lemma bivOfVec_cstK (n : ℕ) (hn : 1 ≤ n) (q : K[X]) : bivOfVec (cstK n q) = Polynomial.C q := by
  rw [bivOfVec, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [cstK]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [cstK, this]
  · simp

lemma ofENat_nonneg (o : ℕ∞) : (0 : WithTop ℤ) ≤ ofENat o := by
  cases o using ENat.recTopCoe with
  | top => exact le_top
  | coe o => exact WithTop.coe_le_coe.2 (Int.natCast_nonneg o)

end Model

section Shape

variable {K : Type} [Field K] (n : ℕ) (F : K[X][X])

/-- **The fibre has degree `n`** for `F` monic in `y` of degree `n`. -/
lemma natDegree_fib (hshape : ∀ i, n < i → F.coeff i = 0) (hmon : F.coeff n = 1) (ξ : K) :
    (F.map (evalRingHom ξ)).natDegree = n ∧ F.map (evalRingHom ξ) ≠ 0 := by
  have hc : (F.map (evalRingHom ξ)).coeff n = 1 := by rw [coeff_map, hmon]; simp
  have hle : (F.map (evalRingHom ξ)).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_map, hshape i (by exact_mod_cast hi), map_zero]
  refine ⟨le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)), fun h0 => ?_⟩
  rw [h0, coeff_zero] at hc
  exact zero_ne_one hc

end Shape

section Transfer

variable {K L k : Type} [Field K] [Field L] [Field k] [Algebra k K] [Algebra k L]

lemma map_algHom_biv (φ : L →ₐ[k] K) (F : k[X][X]) :
    (F.map (mapRingHom (algebraMap k L))).map (mapRingHom (φ : L →+* K)) = F.map (mapRingHom (algebraMap k K)) := by
  rw [Polynomial.map_map, Polynomial.mapRingHom_comp, AlgHom.comp_algebraMap]

lemma map_algHom_poly (φ : L →ₐ[k] K) (q : k[X]) :
    (q.map (algebraMap k L)).map (φ : L →+* K) = q.map (algebraMap k K) := by
  rw [Polynomial.map_map, AlgHom.comp_algebraMap]

/-- **Affine orders under `k`-algebra maps** (computing over `k(P)`, conjugation). -/
theorem ordAff_algHom (φ : L →ₐ[k] K) (F b : k[X][X]) (x y : L)
    (h0 : evalAt (F.map (mapRingHom (algebraMap k L))) x y = 0)
    (hsm : evalAt (dXL (F.map (mapRingHom (algebraMap k L)))) x y ≠ 0 ∨
      evalAt (derivative (F.map (mapRingHom (algebraMap k L)))) x y ≠ 0) :
    ordAff (F.map (mapRingHom (algebraMap k K))) (b.map (mapRingHom (algebraMap k K))) (φ x) (φ y) =
      ordAff (F.map (mapRingHom (algebraMap k L))) (b.map (mapRingHom (algebraMap k L))) x y := by
  rw [← map_algHom_biv φ F, ← map_algHom_biv φ b]
  exact ordAff_mapP (φ : L →+* K) _ _ x y h0 hsm

/-- Smoothness descends along a field homomorphism. -/
lemma smooth_of_map (φ : L →+* K) (F : L[X][X]) (x y : L)
    (h : evalAt (dXL (F.map (mapRingHom φ))) (φ x) (φ y) ≠ 0 ∨
      evalAt (derivative (F.map (mapRingHom φ))) (φ x) (φ y) ≠ 0) :
    evalAt (dXL F) x y ≠ 0 ∨ evalAt (derivative F) x y ≠ 0 := by
  rw [dXL_mapP, evalAt_mapP, derivative_mapP, evalAt_mapP] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

lemma topF_mapP (φ : L →+* K) (n : ℕ) (F : L[X][X]) : topF n (F.map (mapRingHom φ)) = (topF n F).map φ := by
  rw [topF, topF, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial, coeff_map, coe_mapRingHom, coeff_map]

lemma vStar_map (φ : L →+* K) {n : ℕ} (M : ℕ) (b : Fin n → L[X]) (U : PowerSeries L) :
    vStar M (fun i => (b i).map φ) (PowerSeries.map φ U) = PowerSeries.map φ (vStar M b U) := by
  rw [vStar, vStar, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, reflect_map, Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_C_X_eq_coe,
    Polynomial.polynomial_map_coe]

/-- The branch at infinity maps to the branch at infinity. -/
theorem brInf_mapP (φ : L →+* K) (n : ℕ) (F : L[X][X]) (u : L) (hu : (topF n F).IsRoot u)
    (hs : (derivative (topF n F)).eval u ≠ 0) :
    brInf n (F.map (mapRingHom φ)) (φ u) = PowerSeries.map φ (brInf n F u) := by
  rw [brInf, brInf, ← Fst_map, ← map_zero φ]
  have h0 : evalAt (Fst n F) 0 u = 0 := by rw [evalAt, Risch.AlgC.M4.Fst_zero n F]; exact hu
  have hy : evalAt (derivative (Fst n F)) 0 u ≠ 0 := by
    rw [evalAt, ← Polynomial.derivative_map, Risch.AlgC.M4.Fst_zero n F]; exact hs
  exact brY_mapP φ _ 0 u h0 hy

/-- **Orders at infinity under field homomorphisms** (for `b` of weight `≤ M`). -/
theorem ordInf_mapP (φ : L →+* K) (N : ℕ) (F : L[X][X]) (u : L) (hu : (topF N F).IsRoot u)
    (hs : (derivative (topF N F)).eval u ≠ 0) {n : ℕ} (M : ℕ) (b : Fin n → L[X])
    (hM : ∀ k : Fin n, (b k).natDegree + k ≤ M) :
    ordInfDatum (infDatumP N (F.map (mapRingHom φ))) (fun i => (b i).map φ) (φ u) =
      ordInfDatum (infDatumP N F) b u := by
  rw [ordInf_eq N _ (φ u) M _ (fun k => by rw [natDegree_map]; exact hM k), ordInf_eq N F u M b hM,
    brInf_mapP φ N F u hu hs, vStar_map, order_map_field]

/-- `q(x)` at infinity has order `−deg q`. -/
theorem ordInf_cstK (N : ℕ) (F : K[X][X]) (u : K) {n : ℕ} (hn : 1 ≤ n) (q : K[X]) (hq : q ≠ 0) :
    ordInfDatum (infDatumP N F) (cstK n q) u = ((-(q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  set M := q.natDegree + n
  have hM : ∀ k : Fin n, (cstK n q k).natDegree + k ≤ M := by
    intro k
    by_cases hk : (k : ℕ) = 0
    · simp [cstK, hk, M]
    · simp only [cstK, hk, if_false, natDegree_zero, zero_add, M]; omega
  rw [ordInf_eq N F u M _ hM]
  have hv : vStar M (cstK n q) (brInf N F u) = ↑(reflect M q) := by
    rw [vStar, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [cstK, Polynomial.eval₂_C_X_eq_coe]
    · intro j _ hj
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [cstK, this]
    · simp
  have hord : (↑(reflect M q) : PowerSeries K).order = (n : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (by omega), show M - n = q.natDegree by omega]
      exact leadingCoeff_ne_zero.2 hq
    · rw [Polynomial.coeff_coe, coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hv, hord]
  show (((n : ℤ)) : WithTop ℤ) - ((M : ℤ) : WithTop ℤ) = _
  rw [show ((n : ℤ) : WithTop ℤ) - ((M : ℤ) : WithTop ℤ) = (((n : ℤ) - M : ℤ) : WithTop ℤ) from rfl]
  congr 1
  simp only [M]; push_cast; ring

end Transfer

end Risch.AlgC.M4.P6
