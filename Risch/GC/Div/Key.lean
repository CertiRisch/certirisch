import Risch.K0.DivToK
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div

/-!
# Divisors: the key local lemma (ADR 0029, stage G3b; ported from the G3 prototype)

The local step of Hess's Thm 5.1 (JSC 33, 2002, p.431) as a checkable criterion. Places over a
prime `π` of a polynomial ring are given by expansions `ε i : F →+* LaurentSeries (R i)`; `ψ` maps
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
  k0wrap Risch.GC.K.Key.le_orderTop_sum

end Sum

variable {F : Type*} [Field F] {ι : Type*} {R : ι → Type*} [∀ i, Field (R i)]
  (ε : ∀ i, F →+* LaurentSeries (R i)) (ψ : ℚ[X] →+* F) (π : ℚ[X]) (e : ι → ℕ) (a : ι → ℤ)
  {n : ℕ} (v : Fin n → F)

/-- The hypotheses at the places over `π`: polynomials are integral there, `π` has order `eᵢ`,
the `vⱼ` lie in the local ideal (K2), and the band map is injective (K5). -/
structure LocalData : Prop where
  poly_int : ∀ i (q : ℚ[X]), (0 : WithTop ℤ) ≤ (ε i (ψ q)).orderTop
  pi_ord : ∀ i, (ε i (ψ π)).orderTop = ((e i : ℤ) : WithTop ℤ)
  mem : ∀ i j, ((-a i : ℤ) : WithTop ℤ) ≤ (ε i (v j)).orderTop
  inj : ∀ c : Fin n → ℚ[X], (∀ j, (c j).degree < π.degree) →
    (∀ i, ((-a i + e i : ℤ) : WithTop ℤ) ≤ (ε i (∑ j, ψ (c j) * v j)).orderTop) → c = 0

variable {ε ψ π e a v}

/-- ℚ's `LocalData` is the generic one at `K = ℚ` (debt 21 S2). -/
theorem LocalData.toK (H : LocalData ε ψ π e a v) : Risch.GC.K.Key.LocalData ε ψ π e a v :=
  ⟨H.1, H.2, H.3, H.4⟩

/-! ## The two uses: finite primes (`X ↦ x`) and infinity (`X ↦ 1/x`, `π = X`) -/

section Uses

variable [Algebra ℚ F] {x : F}

/-- **Finite primes.** If `G · z = Σ rⱼ vⱼ` (polynomial `rⱼ`), `π ^ m ∣ G`, and `z` lies in the local
ideal at every place over `π`, then `π ^ m ∣ rⱼ`. (With `G = g h` and every prime power of `G`, the
`rⱼ / G` are polynomials.) -/
theorem fin_dvd (hπ : π.Monic) (H : LocalData ε (aeval x).toRingHom π e a v) (m : ℕ) (G' : ℚ[X])
    (r : Fin n → ℚ[X]) (z : F)
    (hz : (aeval x) (π ^ m * G') * z = ∑ j, (aeval x) (r j) * v j)
    (hzord : ∀ i, ((-a i : ℤ) : WithTop ℤ) ≤ (ε i z).orderTop) : ∀ j, π ^ m ∣ r j :=
  Risch.GC.K.Key.fin_dvd hπ H.toK m G' r z hz hzord

/-- **Infinity.** With `bⱼ = x ^ dⱼ vⱼ` in the local ideal at the places over `t = 1/x` (K2∞) and the
band map at infinity injective (K6), a polynomial combination `z = Σ λⱼ(x) vⱼ` in the local ideal has
`deg λⱼ ≤ dⱼ`. -/
theorem inf_deg (hx : x ≠ 0) (d : Fin n → ℤ)
    (H : LocalData ε (aeval x⁻¹).toRingHom X e a (fun j => x ^ d j * v j))
    (lam : Fin n → ℚ[X]) (z : F) (hz : z = ∑ j, (aeval x) (lam j) * v j)
    (hzord : ∀ i, ((-a i : ℤ) : WithTop ℤ) ≤ (ε i z).orderTop) :
    ∀ j (k : ℕ), d j < k → (lam j).coeff k = 0 :=
  Risch.GC.K.Key.inf_deg hx d H.toK lam z hz hzord

end Uses

end Risch.GC.Key
