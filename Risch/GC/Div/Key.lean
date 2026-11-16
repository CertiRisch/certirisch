import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div

/-!
# Divisors: the key local lemma (ADR 0029, stage G3b; ported from the G3 prototype)

The local step of Hess's Thm 5.1 (JSC 33, 2002, p.431) as a checkable criterion. Places over a
prime `π` of a polynomial ring `K[X]` (any field `K`; ADR 0032 route (a), review M-2: ADR 0029
instantiates `K = ℚ`, ADR 0032's GI-S5 `K = Ck`) are given by expansions `ε i : F →+* LaurentSeries (R i)`; `ψ` maps
the polynomial ring into `F` (finite primes: `X ↦ x`; infinity: `X ↦ 1/x`, `π = X`).

If every `vⱼ` lies in the local ideal (`ord ≥ -aᵢ`, K2), and the band map is injective (K5/K6:
no nonzero `c` of degree `< deg π` with `ord (Σ cⱼ vⱼ) ≥ -aᵢ + eᵢ` everywhere over `π`), then any
polynomial combination `Σ pⱼ vⱼ` with `ord ≥ -aᵢ + m eᵢ` has `π ^ m ∣ pⱼ` for all `j`.
-/

open Polynomial

namespace Risch.GC.Key

section Sum

variable {R : Type*} [AddCommMonoid R] {ι : Type*}

lemma le_orderTop_sum (s : Finset ι) (f : ι → LaurentSeries R) (k : WithTop ℤ)
    (h : ∀ j ∈ s, k ≤ (f j).orderTop) : k ≤ (∑ j ∈ s, f j).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact le_trans (le_min (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_pow' {K : Type*} [Field K] (s : LaurentSeries K) (m : ℕ) :
    (s ^ m).orderTop = m • s.orderTop := by
  induction m with
  | zero => simp [HahnSeries.orderTop_one]
  | succ m ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

end Sum

variable {K : Type*} [Field K] {F : Type*} [Field F] {ι : Type*} {R : ι → Type*} [∀ i, Field (R i)]
  (ε : ∀ i, F →+* LaurentSeries (R i)) (ψ : K[X] →+* F) (π : K[X]) (e : ι → ℕ) (a : ι → ℤ)
  {n : ℕ} (v : Fin n → F)

/-- The hypotheses at the places over `π`: polynomials are integral there, `π` has order `eᵢ`,
the `vⱼ` lie in the local ideal (K2), and the band map is injective (K5). -/
structure LocalData : Prop where
  poly_int : ∀ i (q : K[X]), (0 : WithTop ℤ) ≤ (ε i (ψ q)).orderTop
  pi_ord : ∀ i, (ε i (ψ π)).orderTop = ((e i : ℤ) : WithTop ℤ)
  mem : ∀ i j, ((-a i : ℤ) : WithTop ℤ) ≤ (ε i (v j)).orderTop
  inj : ∀ c : Fin n → K[X], (∀ j, (c j).degree < π.degree) →
    (∀ i, ((-a i + e i : ℤ) : WithTop ℤ) ≤ (ε i (∑ j, ψ (c j) * v j)).orderTop) → c = 0

variable {ε ψ π e a v}

lemma LocalData.comb_mem (H : LocalData ε ψ π e a v) (q : Fin n → K[X]) (i : ι) :
    ((-a i : ℤ) : WithTop ℤ) ≤ (ε i (∑ j, ψ (q j) * v j)).orderTop := by
  rw [map_sum]
  refine le_orderTop_sum _ _ _ fun j _ => ?_
  rw [map_mul, HahnSeries.orderTop_mul]
  simpa using add_le_add (H.poly_int i (q j)) (H.mem i j)

/-- **The key lemma.** -/
theorem LocalData.dvd (hπ : π.Monic) (H : LocalData ε ψ π e a v) (m : ℕ) :
    ∀ p : Fin n → K[X],
      (∀ i, ((-a i + m * e i : ℤ) : WithTop ℤ) ≤ (ε i (∑ j, ψ (p j) * v j)).orderTop) →
      ∀ j, π ^ m ∣ p j := by
  induction m with
  | zero => intro p _ j; simp
  | succ m ih =>
    intro p hp
    set c : Fin n → K[X] := fun j => p j %ₘ π
    set q : Fin n → K[X] := fun j => p j /ₘ π
    have hsplit : (∑ j, ψ (p j) * v j) = (∑ j, ψ (c j) * v j) + ψ π * ∑ j, ψ (q j) * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← modByMonic_add_div (p j) π]
      simp only [c, q, map_add, map_mul]
      ring
    have hw := H.comb_mem q
    -- ord (ψ π * w) ≥ e - a
    have hπw : ∀ i, ((-a i + e i : ℤ) : WithTop ℤ) ≤ (ε i (ψ π * ∑ j, ψ (q j) * v j)).orderTop := by
      intro i
      rw [map_mul, HahnSeries.orderTop_mul, H.pi_ord i]
      calc ((-a i + e i : ℤ) : WithTop ℤ) = ((e i : ℤ) : WithTop ℤ) + ((-a i : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; ring_nf
        _ ≤ _ := add_le_add le_rfl (hw i)
    have hc0 : c = 0 := by
      refine H.inj c (fun j => degree_modByMonic_lt _ hπ) fun i => ?_
      have hz := hp i
      rw [hsplit] at hz
      have hz' : ((-a i + e i : ℤ) : WithTop ℤ) ≤ (ε i (∑ j, ψ (p j) * v j)).orderTop := by
        rw [hsplit]
        refine le_trans ?_ hz
        exact WithTop.coe_le_coe.2 (by push_cast; nlinarith [Nat.zero_le (e i), Nat.zero_le m])
      have : (∑ j, ψ (c j) * v j) =
          (∑ j, ψ (p j) * v j) + -(ψ π * ∑ j, ψ (q j) * v j) := by
        rw [hsplit]; ring
      rw [this, map_add, map_neg]
      exact le_trans (le_min hz' (by rw [HahnSeries.orderTop_neg]; exact hπw i))
        HahnSeries.min_orderTop_le_orderTop_add
    have hpq : ∀ j, p j = π * q j := by
      intro j
      have := modByMonic_add_div (p j) π
      have hcj : p j %ₘ π = 0 := congrFun hc0 j
      rw [hcj, zero_add] at this
      exact this.symm
    -- ord w ≥ -a + m e
    have hq : ∀ i, ((-a i + m * e i : ℤ) : WithTop ℤ) ≤ (ε i (∑ j, ψ (q j) * v j)).orderTop := by
      intro i
      have hz := hp i
      rw [show (∑ j, ψ (p j) * v j) = ψ π * ∑ j, ψ (q j) * v j by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hpq j, map_mul]; ring,
        map_mul, HahnSeries.orderTop_mul, H.pi_ord i] at hz
      cases hw' : (ε i (∑ j, ψ (q j) * v j)).orderTop with
      | top => exact le_top
      | coe k =>
        rw [hw'] at hz
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at hz
        exact WithTop.coe_le_coe.2 (by push_cast at hz ⊢; linarith)
    intro j
    obtain ⟨r, hr⟩ := ih q hq j
    exact ⟨r, by rw [hpq j, hr, pow_succ]; ring⟩


/-! ## The two uses: finite primes (`X ↦ x`) and infinity (`X ↦ 1/x`, `π = X`) -/

section Uses

variable [Algebra K F] {x : F}

/-- **Finite primes.** If `G · z = Σ rⱼ vⱼ` (polynomial `rⱼ`), `π ^ m ∣ G`, and `z` lies in the local
ideal at every place over `π`, then `π ^ m ∣ rⱼ`. (With `G = g h` and every prime power of `G`, the
`rⱼ / G` are polynomials.) -/
theorem fin_dvd (hπ : π.Monic) (H : LocalData ε (aeval x).toRingHom π e a v) (m : ℕ) (G' : K[X])
    (r : Fin n → K[X]) (z : F)
    (hz : (aeval x) (π ^ m * G') * z = ∑ j, (aeval x) (r j) * v j)
    (hzord : ∀ i, ((-a i : ℤ) : WithTop ℤ) ≤ (ε i z).orderTop) : ∀ j, π ^ m ∣ r j := by
  refine H.dvd hπ m r fun i => ?_
  change _ ≤ (ε i (∑ j, (aeval x) (r j) * v j)).orderTop
  rw [← hz]
  simp only [map_mul, map_pow]
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, orderTop_pow']
  have h1 := H.pi_ord i
  have h2 := H.poly_int i G'
  have h3 := hzord i
  change (ε i ((aeval x) π)).orderTop = _ at h1
  change _ ≤ (ε i ((aeval x) G')).orderTop at h2
  rw [h1]
  calc ((-a i + m * e i : ℤ) : WithTop ℤ) = m • ((e i : ℤ) : WithTop ℤ) + 0 + ((-a i : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul, add_zero, ← WithTop.coe_add]; congr 1; simp; ring
    _ ≤ _ := add_le_add (add_le_add le_rfl h2) h3

/-- **Infinity.** With `bⱼ = x ^ dⱼ vⱼ` in the local ideal at the places over `t = 1/x` (K2∞) and the
band map at infinity injective (K6), a polynomial combination `z = Σ λⱼ(x) vⱼ` in the local ideal has
`deg λⱼ ≤ dⱼ`. -/
theorem inf_deg (hx : x ≠ 0) (d : Fin n → ℤ)
    (H : LocalData ε (aeval (R := K) x⁻¹).toRingHom X e a (fun j => x ^ d j * v j))
    (lam : Fin n → K[X]) (z : F) (hz : z = ∑ j, (aeval x) (lam j) * v j)
    (hzord : ∀ i, ((-a i : ℤ) : WithTop ℤ) ≤ (ε i z).orderTop) :
    ∀ j (k : ℕ), d j < k → (lam j).coeff k = 0 := by
  classical
  let _ : Invertible x := invertibleOfNonzero hx
  set M : ℕ := ∑ j, ((lam j).natDegree + (d j).natAbs) with hM
  have hMj : ∀ j, (lam j).natDegree + (d j).natAbs ≤ M := fun j =>
    Finset.single_le_sum (f := fun j => (lam j).natDegree + (d j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  set N : Fin n → ℕ := fun j => (M + d j).toNat
  have hN : ∀ j, ((N j : ℕ) : ℤ) = M + d j := fun j => by
    have := hMj j; simp only [N]; rw [Int.toNat_of_nonneg (by omega)]
  have hdeg : ∀ j, (lam j).natDegree ≤ N j := fun j => by have := hMj j; have := hN j; omega
  set p : Fin n → K[X] := fun j => reflect (N j) (lam j)
  have hp : ∀ j, (aeval x⁻¹) (p j) * (x ^ d j * v j) = x ^ (-(M : ℤ)) * ((aeval x) (lam j) * v j) := by
    intro j
    have := eval₂_reflect_mul_pow (algebraMap K F) x (N j) (lam j) (hdeg j)
    rw [invOf_eq_inv] at this
    simp only [p, aeval_def]
    rw [← this, zpow_neg, zpow_natCast]
    have hxN : x ^ (N j) = x ^ (M : ℤ) * x ^ d j := by
      rw [← zpow_natCast, hN j, zpow_add₀ hx, zpow_natCast]
    rw [hxN]
    field_simp
    rw [zpow_natCast]
  have hsum : (∑ j, (aeval x⁻¹).toRingHom (p j) * (x ^ d j * v j)) = x ^ (-(M : ℤ)) * z := by
    rw [hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hp j
  have hdvd := H.dvd monic_X M p fun i => by
    rw [hsum, map_mul, HahnSeries.orderTop_mul]
    have h1 := H.pi_ord i
    change (ε i ((aeval x⁻¹) X)).orderTop = _ at h1
    rw [aeval_X] at h1
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow]
    have hne : ε i x⁻¹ ≠ 0 := fun h0 => by rw [h0, HahnSeries.orderTop_zero] at h1; simp at h1
    have hinv : (ε i x⁻¹)⁻¹ = ε i x := by rw [← map_inv₀, inv_inv]
    -- ord (ε x) = - e
    have hx1 : (ε i x).orderTop = ((-(e i : ℤ) : ℤ) : WithTop ℤ) := by
      have hmul : ε i x * ε i x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      have := congrArg HahnSeries.orderTop hmul
      rw [HahnSeries.orderTop_mul, h1, HahnSeries.orderTop_one] at this
      cases hxo : (ε i x).orderTop with
      | top => rw [hxo] at this; simp at this
      | coe k =>
        rw [hxo, ← WithTop.coe_add] at this
        have : k + e i = 0 := by exact_mod_cast this
        congr 1; omega
    rw [show (ε i x ^ M)⁻¹ = ε i x⁻¹ ^ M by rw [← inv_pow, ← map_inv₀, ← map_pow, inv_pow],
      orderTop_pow', h1]
    calc ((-a i + M * e i : ℤ) : WithTop ℤ) = M • ((e i : ℤ) : WithTop ℤ) + ((-a i : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul, ← WithTop.coe_add]; congr 1; simp; ring
      _ ≤ _ := add_le_add le_rfl (hzord i)
  intro j k hk
  have hX := (X_pow_dvd_iff.1 (hdvd j))
  by_cases hkN : k ≤ N j
  · have := hX (N j - k) (by have := hN j; omega)
    simp only [p] at this
    rwa [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hkN] at this
  · exact coeff_eq_zero_of_natDegree_lt (by have := hdeg j; omega)

end Uses

end Risch.GC.Key
