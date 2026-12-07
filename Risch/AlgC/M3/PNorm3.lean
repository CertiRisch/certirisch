import Risch.G5.Base.RedNorm

/-!
# ADR 0060 stage S4: the partial norm to the auxiliary curve (D-S1 at infinity, `ds1inf_plan.md`)

For `z = Σ_{k<n} bₖ(x) yᵏ` on `yⁿ = F(x)` with `n = e·g`: the blocks `B_r = Σ_{m<g} b_{r+e·m}(x) Yᵐ`
(`Y = yᵉ`), the norm `N = det(mulMatG e Y B) ∈ A[x][Y]` of `z` down to `A(x, yᵉ)`, its remainder
`Σ_{m<g} D_m(x) Yᵐ` modulo `Yᵍ − F`, and the coefficients `c_m(T) = T^{M−βm}·D_m(1/T)` on the auxiliary
curve `wᵍ = rev F(T)` (`T = 1/x`, `w = yᵉ x^{−β}`). All polynomial, so they commute with ring maps.

`pn_eval`: `∏_{i<e} z(x₀, ζⁱy₀) = Σ_m D_m(x₀)·(y₀ᵉ)ᵐ` when `y₀ⁿ = F(x₀)`, `ζ` a primitive `e`-th root.
-/

namespace Risch.AlgC.M3

open Polynomial Risch.G5

section Defs

variable {A : Type*} [CommRing A]

/-- The block `B_r = Σ_{m<g} b_{r+e·m}(x)·Yᵐ` (in `A[x][Y]`). -/
noncomputable def pnBlk (n e g : ℕ) (b : Fin n → A[X]) : Fin e → (A[X])[X] :=
  fun r => ∑ m ∈ Finset.range g, Polynomial.C (extN b (r + e * m)) * X ^ m

/-- The norm of `z` down to `A(x, yᵉ)`: `det(mulMatG e Y B)`. -/
noncomputable def pnNorm (n e g : ℕ) (b : Fin n → A[X]) : (A[X])[X] :=
  (mulMatG e (X : (A[X])[X]) (pnBlk n e g b)).det

/-- Its remainder modulo `Yᵍ − F`. -/
noncomputable def pnRem (n e g : ℕ) (F : A[X]) (b : Fin n → A[X]) : (A[X])[X] :=
  pnNorm n e g b %ₘ (X ^ g - Polynomial.C F)

/-- The auxiliary coefficients `c_m(T) = T^{M−βm}·D_m(1/T)`. -/
noncomputable def pnC (n e g β M : ℕ) (F : A[X]) (b : Fin n → A[X]) : Fin g → A[X] :=
  fun m => Polynomial.reflect (M - β * m) ((pnRem n e g F b).coeff m)

end Defs

section Map

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

lemma extN_map {n : ℕ} (b : Fin n → A[X]) (k : ℕ) :
    extN (fun i => (b i).map φ) k = (extN b k).map φ := by
  unfold extN; split_ifs <;> simp

lemma pnBlk_map (n e g : ℕ) (b : Fin n → A[X]) (r : Fin e) :
    pnBlk n e g (fun i => (b i).map φ) r = (pnBlk n e g b r).map (Polynomial.mapRingHom φ) := by
  simp only [pnBlk, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, extN_map, Polynomial.coe_mapRingHom]

lemma pnNorm_map (n e g : ℕ) (b : Fin n → A[X]) :
    pnNorm n e g (fun i => (b i).map φ) = (pnNorm n e g b).map (Polynomial.mapRingHom φ) := by
  rw [pnNorm, pnNorm]
  show _ = Polynomial.mapRingHom (Polynomial.mapRingHom φ) _
  rw [RingHom.map_det, map_mulMatG]
  congr 1
  rw [Polynomial.coe_mapRingHom, Polynomial.map_X]
  congr 1
  funext r
  rw [pnBlk_map]

lemma pnRem_map (n e g : ℕ) (hg : 0 < g) (F : A[X]) (b : Fin n → A[X]) :
    pnRem n e g (F.map φ) (fun i => (b i).map φ) = (pnRem n e g F b).map (Polynomial.mapRingHom φ) := by
  rw [pnRem, pnRem, pnNorm_map, Polynomial.map_modByMonic _ (monic_X_pow_sub_C F hg.ne'),
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom]

lemma pnC_map (n e g β M : ℕ) (hg : 0 < g) (F : A[X]) (b : Fin n → A[X]) (m : Fin g) :
    pnC n e g β M (F.map φ) (fun i => (b i).map φ) m = (pnC n e g β M F b m).map φ := by
  rw [pnC, pnC, pnRem_map φ n e g hg, Polynomial.coeff_map, Polynomial.coe_mapRingHom, reflect_map]

end Map

section Eval

lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (e g : ℕ) :
    ∑ k ∈ Finset.range (e * g), f k = ∑ r ∈ Finset.range e, ∑ m ∈ Finset.range g, f (r + e * m) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_range_succ, add_comm r (e * g)]

variable {A R : Type*} [CommRing A] [Nontrivial A] [CommRing R] [IsDomain R]

/-- **The evaluation identity.** With `y₀ⁿ = F(x₀)`, `n = e·g`, `ζ` a primitive `e`-th root of unity:
`∏_{i<e} z(x₀, ζⁱ y₀) = Σ_{m<g} D_m(x₀)·(y₀ᵉ)ᵐ`. -/
theorem pn_eval (n e g : ℕ) (hn : n = e * g) (hg : 0 < g) (F : A[X]) (b : Fin n → A[X]) (φ : A →+* R)
    (x₀ y₀ ζ : R) (hy₀ : y₀ ≠ 0) (hζ : IsPrimitiveRoot ζ e) (hcur : y₀ ^ n = F.eval₂ φ x₀) :
    ∏ i : Fin e, ∑ k : Fin n, (b k).eval₂ φ x₀ * (ζ ^ (i : ℕ) * y₀) ^ (k : ℕ) =
      ∑ m ∈ Finset.range g, ((pnRem n e g F b).coeff m).eval₂ φ x₀ * (y₀ ^ e) ^ m := by
  set ψ : (A[X])[X] →+* R := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ x₀) (y₀ ^ e)
  -- the remainder and the norm agree at `(x₀, y₀ᵉ)`
  have hmon : (X ^ g - Polynomial.C F : (A[X])[X]).Monic := monic_X_pow_sub_C F hg.ne'
  have hψq : ψ (X ^ g - Polynomial.C F) = 0 := by
    simp only [ψ, map_sub, map_pow, Polynomial.coe_eval₂RingHom, eval₂_X, eval₂_C]
    rw [← pow_mul, ← hn, hcur, sub_self]
  have hNR : ψ (pnNorm n e g b) = ψ (pnRem n e g F b) := by
    have := Polynomial.modByMonic_add_div (pnNorm n e g b) (X ^ g - Polynomial.C F)
    rw [← this, map_add, map_mul, hψq, zero_mul, add_zero]; rfl
  have hdeg : (pnRem n e g F b).natDegree < g := by
    have h := Polynomial.natDegree_modByMonic_lt (pnNorm n e g b) hmon (by
      intro h1; have := congrArg Polynomial.natDegree h1
      rw [natDegree_X_pow_sub_C, natDegree_one] at this; omega)
    rwa [natDegree_X_pow_sub_C] at h
  have hR : ψ (pnRem n e g F b) =
      ∑ m ∈ Finset.range g, ((pnRem n e g F b).coeff m).eval₂ φ x₀ * (y₀ ^ e) ^ m := by
    simp only [ψ, Polynomial.coe_eval₂RingHom]
    rw [Polynomial.eval₂_eq_sum_range' _ hdeg]
    rfl
  -- the norm is the product over the conjugates
  have hdet : ψ (pnNorm n e g b) =
      ∏ j : Fin e, ∑ r : Fin e, ψ (pnBlk n e g b r) * (ζ ^ (j : ℕ) * y₀) ^ (r : ℕ) := by
    rw [pnNorm, RingHom.map_det, map_mulMatG]
    have hX : ψ X = y₀ ^ e := by simp [ψ]
    rw [hX]
    refine det_mulMatG_eq_prod e (y₀ ^ e) _ (fun j => ζ ^ (j : ℕ) * y₀) (fun j => ?_) (fun i j h => ?_)
    · rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) e, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    · have h' : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_right_cancel₀ hy₀ h
      exact Fin.ext (hζ.pow_inj i.2 j.2 h')
  -- regroup each factor
  have hfac : ∀ j : Fin e, ∑ r : Fin e, ψ (pnBlk n e g b r) * (ζ ^ (j : ℕ) * y₀) ^ (r : ℕ) =
      ∑ k : Fin n, (b k).eval₂ φ x₀ * (ζ ^ (j : ℕ) * y₀) ^ (k : ℕ) := by
    intro j
    set w := ζ ^ (j : ℕ) * y₀
    have hwe : w ^ e = y₀ ^ e := by rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) e, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hrhs : ∑ k : Fin n, (b k).eval₂ φ x₀ * w ^ (k : ℕ) =
        ∑ k ∈ Finset.range n, (extN b k).eval₂ φ x₀ * w ^ k := by
      rw [Finset.sum_range (fun k => (extN b k).eval₂ φ x₀ * w ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [extN_fin]
    rw [hrhs, show Finset.range n = Finset.range (e * g) by rw [hn], sum_range_mul_split,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [ψ, pnBlk, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, eval₂_C, eval₂_X]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_add, pow_mul, hwe]
    ring
  rw [← hR, ← hNR, hdet]
  exact (Finset.prod_congr rfl fun j _ => hfac j).symm

end Eval

section TForm

variable {A R : Type*} [CommRing A] [CommRing R]

/-- **The auxiliary form.** With `T₀·x₀ = 1`, `w₀ = Y₀·T₀^β` and `M ≥ deg D_m + β·m`:
`Σ_m c_m(T₀)·w₀ᵐ = T₀ᴹ·Σ_m D_m(x₀)·Y₀ᵐ`. -/
theorem pnC_eval (n e g β M : ℕ) (F : A[X]) (b : Fin n → A[X])
    (hM : ∀ m : Fin g, ((pnRem n e g F b).coeff m).natDegree + β * m ≤ M) (φ : A →+* R)
    (x₀ T₀ Y₀ : R) (hT : T₀ * x₀ = 1) :
    ∑ m : Fin g, (pnC n e g β M F b m).eval₂ φ T₀ * (Y₀ * T₀ ^ β) ^ (m : ℕ) =
      T₀ ^ M * ∑ m ∈ Finset.range g, ((pnRem n e g F b).coeff m).eval₂ φ x₀ * Y₀ ^ m := by
  letI : Invertible x₀ := ⟨T₀, hT, by rw [mul_comm]; exact hT⟩
  have hinv : ⅟x₀ = T₀ := rfl
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm := hM m
  have h1 := Polynomial.eval₂_reflect_mul_pow φ x₀ (M - β * m) ((pnRem n e g F b).coeff m) (by omega)
  rw [hinv] at h1
  have hc : (pnC n e g β M F b m).eval₂ φ T₀ =
      ((pnRem n e g F b).coeff m).eval₂ φ x₀ * T₀ ^ (M - β * m) := by
    rw [← h1, pnC, mul_assoc, ← mul_pow, mul_comm x₀ T₀, hT, one_pow, mul_one]
  rw [hc, mul_pow, ← pow_mul]
  have hMm : M = (M - β * m) + β * m := by omega
  conv_rhs => rw [hMm, pow_add]
  ring

end TForm

end Risch.AlgC.M3
