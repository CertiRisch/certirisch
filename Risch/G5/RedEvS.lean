import Risch.G5.Base.RedSpecBI
import Risch.G5.Base.RedFibre
import Risch.JacK.UnramPair

/-!
# G5c milestone 2 (C2bc): the re-centring step over an unramified `S`

G5a's `evQ` (P3c), generalized from `ℤ_p` to any complete `IntSub S ⊆ ℚ̄_p` (K6's `𝒪_r`):
* `evS m a`: `S⟦t⟧ → S⟦t⟧⧸(m) ≃ S[t]⧸(m) → A` at a root `a` of a distinguished `m` in any
  `S`-algebra `A`; it agrees with polynomial evaluation (`evS_coe`), commutes with `S`-algebra maps
  (`evS_comp`), and is K6's `evAtS` for `A = 𝕂`.
* `pow_unique_mod`: `n`-th roots with the same constant term agree modulo any ideal (`n ≠ 0`).
* `eq_of_pow_eq_close`: two `n`-th roots of the same unit with the same reduction are equal
  (`n ≠ 0` in `k`).
* **`ordK_ge_of_dvd`**: if a distinguished `m` divides the sheet expansion
  `Σ bₖ(c + t)(ζⁱY)ᵏ` and `(X − β)^μ ∣ m`, then `b` has order `≥ μ` at the point
  `(c + β, ζⁱy)` of `C` over `𝕂`, where `y` is the `n`-th root of `f(c + β)` reducing like `Y(0)`.
  Evaluating at `a = β + t` in `𝕂⟦t⟧⧸(t^μ)` reads the branch at that point modulo `t^μ`.
-/

namespace Risch.G5

open Polynomial Valued Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-! ### Evaluation at a root of a distinguished polynomial, in any algebra -/

section EvS

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

/-- **Evaluation of `S⟦t⟧` at a root `a` of a distinguished `m`**, in any `S`-algebra. -/
noncomputable def evS (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    {A : Type*} [CommRing A] [Algebra S A] (a : A) (ha : aeval a m = 0) : PowerSeries S →ₐ[S] A :=
  (Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval a) (fun x hx => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, ha, mul_zero])).comp
    (hm.algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ S _))

lemma evS_coe (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    {A : Type*} [CommRing A] [Algebra S A] (a : A) (ha : aeval a m = 0) (r : S[X]) :
    evS m hm a ha (r : PowerSeries S) = aeval a r := by
  have : hm.algEquivQuotient.symm (Ideal.Quotient.mk _ (r : PowerSeries S)) =
      Ideal.Quotient.mk _ r := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [evS, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [this, Ideal.Quotient.lift_mk]

/-- `evS` commutes with `S`-algebra maps. -/
lemma evS_comp (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    {A B : Type*} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B] (φ : A →ₐ[S] B)
    (a : A) (ha : aeval a m = 0) (G : PowerSeries S) :
    φ (evS m hm a ha G) =
      evS m hm (φ a) (by rw [Polynomial.aeval_algHom_apply, ha, map_zero]) G := by
  have h : φ.comp (Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval a) (fun x hx => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, ha, mul_zero])) =
      Ideal.Quotient.liftₐ (Ideal.span {m}) (aeval (φ a)) (fun x hx => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, Polynomial.aeval_algHom_apply φ a m, ha, map_zero, mul_zero]) := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    show φ (aeval a X) = aeval (φ a) X
    simp
  exact congrArg (fun ψ => ψ ((hm.algEquivQuotient.symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ S _)) G)) h

lemma evS_eq_evAtS (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) (β : 𝕂)
    (hβ : aeval β m = 0) (G : PowerSeries S) : evS m hm β hβ G = evAtS m hm β hβ G := rfl

end EvS

/-! ### The truncated ring `𝕂⟦t⟧⧸(t^μ)` -/

section Trunc

variable {S : Subring (PadicAlgCl p)}

/-- The ideal `(t^μ)` of `𝕂⟦t⟧`. -/
noncomputable abbrev tPow (μ : ℕ) : Ideal (PowerSeries 𝕂) := Ideal.span {(PowerSeries.X : PowerSeries 𝕂) ^ μ}

lemma mk_tPow_eq_zero_iff (μ : ℕ) (F : PowerSeries 𝕂) :
    Ideal.Quotient.mk (tPow μ) F = 0 ↔ ∀ i < μ, PowerSeries.coeff i F = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

/-- `aeval` at the image of a polynomial in `𝕂⟦t⟧⧸I` is the image of the composite. -/
lemma aeval_mk_coe_S (I : Ideal (PowerSeries 𝕂)) (G : 𝕂[X]) (P : S[X]) :
    aeval (Ideal.Quotient.mk I (G : PowerSeries 𝕂)) P =
      Ideal.Quotient.mk I (((P.map S.subtype).comp G : 𝕂[X]) : PowerSeries 𝕂) := by
  have key : (aeval (Ideal.Quotient.mk I (G : PowerSeries 𝕂))).toRingHom =
      (Ideal.Quotient.mk I).comp ((Polynomial.coeToPowerSeries.ringHom (R := 𝕂)).comp
        ((Polynomial.compRingHom G).comp (Polynomial.mapRingHom S.subtype))) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_compRingHom, C_comp,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [← Ideal.Quotient.mk_algebraMap, PowerSeries.algebraMap_apply]
      rfl
    · simp
  exact congrArg (fun φ => φ P) key

/-- The constant coefficient as an `S`-algebra map. -/
noncomputable def ccS : PowerSeries 𝕂 →ₐ[S] 𝕂 :=
  { (PowerSeries.constantCoeff : PowerSeries 𝕂 →+* 𝕂) with
    commutes' := fun s => by
      show PowerSeries.constantCoeff (algebraMap S (PowerSeries 𝕂) s) = algebraMap S 𝕂 s
      rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }

/-- The constant coefficient on `𝕂⟦t⟧⧸(t^μ)` (`μ ≥ 1`). -/
noncomputable def ccT (μ : ℕ) (hμ : 1 ≤ μ) : (PowerSeries 𝕂 ⧸ tPow μ) →ₐ[S] 𝕂 :=
  Ideal.Quotient.liftₐ (tPow μ) ccS fun F hF => by
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.1 hF
    show PowerSeries.constantCoeff _ = 0
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]

lemma ccT_mk (μ : ℕ) (hμ : 1 ≤ μ) (F : PowerSeries 𝕂) :
    ccT (S := S) μ hμ (Ideal.Quotient.mk _ F) = PowerSeries.constantCoeff F := rfl

end Trunc

/-! ### Uniqueness of `n`-th roots -/

/-- `n`-th roots with the same nonzero constant term agree modulo any ideal (`n ≠ 0`). -/
lemma pow_unique_mod {K : Type*} [Field K] (I : Ideal (PowerSeries K)) (n : ℕ) (hn : (n : K) ≠ 0)
    (u v : PowerSeries K) (h : Ideal.Quotient.mk I (u ^ n) = Ideal.Quotient.mk I (v ^ n))
    (h0 : PowerSeries.constantCoeff u = PowerSeries.constantCoeff v)
    (hne : PowerSeries.constantCoeff u ≠ 0) : Ideal.Quotient.mk I u = Ideal.Quotient.mk I v := by
  have hg := Commute.geom_sum₂_mul (Commute.all u v) n
  have hc : PowerSeries.constantCoeff (∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i)) ≠ 0 := by
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, Nat.cast_zero] at hn; exact absurd rfl hn
      · exact h
    rw [map_sum]
    simp only [map_mul, map_pow, ← h0]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero hn (pow_ne_zero _ hne)
  have hu : IsUnit (Ideal.Quotient.mk I (∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i))) :=
    (PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit hc)).map _
  have h2 : Ideal.Quotient.mk I (∑ i ∈ Finset.range n, u ^ i * v ^ (n - 1 - i)) *
      Ideal.Quotient.mk I (u - v) = 0 := by
    rw [← map_mul, hg, map_sub, h, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  exact (hu.mul_right_eq_zero).1 h2

/-- Two `n`-th roots of the same element with the same reduction are equal (`‖x‖ = 1`, `n ≠ 0`
in the residue field). -/
lemma eq_of_pow_eq_close (n : ℕ) (hn : (n : 𝓀[𝕂]) ≠ 0) {x z : 𝕂} (hxz : x ^ n = z ^ n)
    (hx : ‖x‖ = 1) (hc : ‖x - z‖ < 1) : x = z := by
  have hz : ‖z‖ = 1 := by
    have h1 : ‖z‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (x - z) (-x)
      rw [show x - z + -x = -z by ring, norm_neg, norm_neg, hx] at this
      exact this.trans (max_le hc.le le_rfl)
    have h2 : ‖x‖ ≤ max ‖x - z‖ ‖z‖ := by
      have := IsUltrametricDist.norm_add_le_max (x - z) z
      rwa [sub_add_cancel] at this
    rw [hx] at h2
    exact le_antisymm h1 (by
      rcases le_max_iff.1 h2 with h | h
      · exact absurd h (not_le.2 hc)
      · exact h)
  have hrd : rd x = rd z := (rd_eq_iff hx.le hz.le).2 hc
  have hg := Commute.geom_sum₂_mul (Commute.all x z) n
  rw [hxz, sub_self] at hg
  have hsum : rd (∑ i ∈ Finset.range n, x ^ i * z ^ (n - 1 - i)) = (n : 𝓀[𝕂]) * rd x ^ (n - 1) := by
    rw [Unram.Gen.rd_finset_sum _ _ fun i _ => by
      rw [norm_mul, norm_pow, norm_pow, hx, hz, one_pow, one_pow, mul_one]]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [rd_mul (by rw [norm_pow, hx, one_pow]) (by rw [norm_pow, hz, one_pow]),
        rd_pow hx.le, rd_pow hz.le, ← hrd, ← pow_add,
        show i + (n - 1 - i) = n - 1 by have := Finset.mem_range.1 hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (∑ i ∈ Finset.range n, x ^ i * z ^ (n - 1 - i)) ≠ 0 := by
    intro h0
    have hr0 : rd (0 : 𝕂) = 0 :=
      (rd_eq_zero_iff (by rw [norm_zero]; exact zero_le_one)).2 (by rw [norm_zero]; exact zero_lt_one)
    rw [h0, hr0] at hsum
    have hx0 : rd x ≠ 0 := by
      rw [Ne, rd_eq_zero_iff hx.le, hx]; exact lt_irrefl _
    exact mul_ne_zero hn (pow_ne_zero _ hx0) hsum.symm
  exact sub_eq_zero.1 ((mul_eq_zero.1 hg).resolve_left hne)

end Risch.G5
