import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Risch.Lint.DroppedHyp

/-!
# ADR 0027 T5: Hermite interpolation with a degree drop (Lemma R's core; stage K1)

T5 (signed off 2026-11-14 with K0–K5; ADR 0027 Appendix A, v2, verbatim statement): over a field,
for distinct centres `c i` with multiplicities `m i`, `t` top coefficients and `Σ m i + t ≤ g`,
`g ≥ 1`, every prescription of the first `m i` Taylor coefficients at each `c i` and of the
coefficients of `x^{g−1}, …, x^{g−t}` is met by some `h` of degree `< g`.

Proof: rank–nullity for the linear map `Φ` from `k[X]_{<g}` (dimension `g`) to the prescriptions
(dimension `Σ m i + t`). Its kernel is contained in `Q · k[X]_{<g−t−Σm}`, `Q = ∏ (X − c i)^{m i}`
(vanishing Taylor coefficients give `(X − c i)^{m i} ∣ h`, the factors are pairwise coprime, and
the top coefficients give `deg h < g − t`), so `dim ker ≤ g − t − Σ m`, and `Φ` is surjective.
`g ≥ 1` is needed only for `natDegree < g` (review H-1: false at `g = 0`).
-/

open Polynomial

namespace Risch.JacK

section Hermite

variable {k : Type*} [Field k]

instance degreeLT_finite (n : ℕ) : Module.Finite k (degreeLT k n) :=
  Module.Finite.equiv (degreeLTEquiv k n).symm

/-- Taylor coefficients below `m` vanish iff `(X − c)^m ∣ h`. -/
lemma taylor_coeff_eq_zero_iff {h : k[X]} {c : k} {m : ℕ} :
    (∀ j < m, (h.comp (X + C c)).coeff j = 0) ↔ (X - C c) ^ m ∣ h := by
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.comp (X - C c), ?_⟩
    have := congrArg (fun f => f.comp (X - C c)) hq
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp,
      X_pow_comp] at this
    exact this
  · rintro ⟨q, hq⟩
    refine ⟨q.comp (X + C c), ?_⟩
    rw [hq, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]

/-- The prescription map. -/
noncomputable def hermiteMap {r : ℕ} (g t : ℕ) (c : Fin r → k) (m : Fin r → ℕ) :
    degreeLT k g →ₗ[k] ((Σ i, Fin (m i)) → k) × (Fin t → k) :=
  (LinearMap.prod (LinearMap.pi fun (ij : Σ i, Fin (m i)) => (lcoeff k ij.2) ∘ₗ taylor (c ij.1))
    (LinearMap.pi fun j : Fin t => lcoeff k (g - 1 - j))) ∘ₗ (degreeLT k g).subtype

lemma hermiteMap_apply {r : ℕ} (g t : ℕ) (c : Fin r → k) (m : Fin r → ℕ) (h : degreeLT k g) :
    hermiteMap g t c m h = (fun (ij : Σ i, Fin (m i)) => ((h : k[X]).comp (X + C (c ij.1))).coeff ij.2,
      fun (j : Fin t) => (h : k[X]).coeff (g - 1 - j)) := by
  refine Prod.ext ?_ ?_ <;> funext x <;> simp [hermiteMap, taylor_apply]

lemma hermiteMap_ker_le {r : ℕ} {g t : ℕ} {c : Fin r → k} (hc : Function.Injective c)
    {m : Fin r → ℕ} (hsum : ∑ i, m i + t ≤ g) :
    (LinearMap.ker (hermiteMap g t c m)).map (degreeLT k g).subtype ≤
      (degreeLT k (g - t - ∑ i, m i)).map
        (LinearMap.mulLeft k (∏ i, (X - C (c i)) ^ m i)) := by
  rintro f ⟨h, hh, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, hermiteMap_apply, Prod.ext_iff] at hh
  obtain ⟨h1, h2⟩ := hh
  set Q : k[X] := ∏ i, (X - C (c i)) ^ m i with hQ
  -- each factor divides
  have hdiv : ∀ i, (X - C (c i)) ^ m i ∣ (h : k[X]) := fun i =>
    taylor_coeff_eq_zero_iff.1 (fun j hj => congrFun h1 ⟨i, ⟨j, hj⟩⟩)
  have hQd : Q ∣ (h : k[X]) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) (fun i _ => hdiv i)
    exact (pairwise_coprime_X_sub_C hc hij).pow
  obtain ⟨h₁, hh₁⟩ := hQd
  have hQm : Q.Monic := monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)
  have hQdeg : Q.natDegree = ∑ i, m i := by
    rw [hQ, natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp [natDegree_pow]
  refine ⟨h₁, ?_, ?_⟩
  · -- the degree bound
    rw [SetLike.mem_coe, mem_degreeLT]
    by_cases hz : h₁ = 0
    · simp [hz]
    have hh0 : (h : k[X]) ≠ 0 := by rw [hh₁]; exact mul_ne_zero hQm.ne_zero hz
    have hdeg : (h : k[X]).natDegree < g - t := by
      have hlt : (h : k[X]).natDegree < g := by
        have := mem_degreeLT.1 h.2
        rwa [degree_eq_natDegree hh0, Nat.cast_lt] at this
      by_contra hcon
      push Not at hcon
      have hj : g - 1 - (h : k[X]).natDegree < t := by omega
      have := congrFun h2 ⟨_, hj⟩
      simp only [Pi.zero_apply] at this
      rw [show g - 1 - (g - 1 - (h : k[X]).natDegree) = (h : k[X]).natDegree by omega] at this
      exact hh0 (leadingCoeff_eq_zero.1 this)
    rw [degree_eq_natDegree hz, Nat.cast_lt]
    have : (h : k[X]).natDegree = ∑ i, m i + h₁.natDegree := by
      rw [hh₁, hQm.natDegree_mul' hz, hQdeg]
    omega
  · simp [hh₁]

/-- **T5 (Lemma R, the algebraic core: Hermite interpolation with a degree drop).** Over a field,
for distinct centres `c i` with multiplicities `m i` and `t` top coefficients,
`Σ m i + t ≤ g` and `g ≥ 1` (v2, review H-1: false at `g = 0`), every prescription of the first `m i` Taylor coefficients at each `c i` and of the
coefficients of `x^{g−1}, …, x^{g−t}` is met by some `h` of degree `< g`. -/
theorem rank_hermite {k : Type*} [Field k] {r g t : ℕ} (hg : 1 ≤ g) (c : Fin r → k)
    (hc : Function.Injective c) (m : Fin r → ℕ) (hsum : ∑ i, m i + t ≤ g) (a : (i : Fin r) → Fin (m i) → k)
    (b : Fin t → k) :
    ∃ h : Polynomial k, h.natDegree < g ∧
      (∀ i (j : Fin (m i)), (h.comp (Polynomial.X + Polynomial.C (c i))).coeff j = a i j) ∧
      (∀ j : Fin t, h.coeff (g - 1 - j) = b j) := by
  -- dimensions
  have hdimV : Module.finrank k (degreeLT k g) = g := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv k g), Module.finrank_fin_fun]
  have hdimW : Module.finrank k (((Σ i, Fin (m i)) → k) × (Fin t → k)) = ∑ i, m i + t := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_fin_fun]
    simp
  -- the kernel is small
  have hker : Module.finrank k (LinearMap.ker (hermiteMap (k := k) g t c m)) ≤ g - t - ∑ i, m i := by
    have h1 := Submodule.finrank_mono (hermiteMap_ker_le (k := k) hc hsum)
    have h2 := Submodule.finrank_map_le (LinearMap.mulLeft k (∏ i, (X - C (c i)) ^ m i))
      (degreeLT k (g - t - ∑ i, m i))
    have h3 : Module.finrank k ((LinearMap.ker (hermiteMap (k := k) g t c m)).map (degreeLT k g).subtype) =
        Module.finrank k (LinearMap.ker (hermiteMap (k := k) g t c m)) :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm
    have h4 : Module.finrank k (degreeLT k (g - t - ∑ i, m i)) = g - t - ∑ i, m i := by
      rw [LinearEquiv.finrank_eq (degreeLTEquiv k _), Module.finrank_fin_fun]
    omega
  -- so `(hermiteMap (k := k) g t c m)` is onto
  have hrn := LinearMap.finrank_range_add_finrank_ker (hermiteMap (k := k) g t c m)
  have hsurj : LinearMap.range (hermiteMap (k := k) g t c m) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range (hermiteMap (k := k) g t c m))
    omega
  obtain ⟨h, hh⟩ : (⟨fun ij => a ij.1 ij.2, b⟩ : ((Σ i, Fin (m i)) → k) × (Fin t → k)) ∈
      LinearMap.range (hermiteMap (k := k) g t c m) := by rw [hsurj]; trivial
  rw [hermiteMap_apply, Prod.ext_iff] at hh
  refine ⟨h, ?_, fun i j => congrFun hh.1 ⟨i, j⟩, fun j => congrFun hh.2 j⟩
  have := mem_degreeLT.1 h.2
  by_cases hz : (h : k[X]) = 0
  · rw [hz, natDegree_zero]; omega
  · rwa [degree_eq_natDegree hz, Nat.cast_lt] at this

end Hermite

end Risch.JacK
