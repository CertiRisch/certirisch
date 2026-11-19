import Risch.G5.RedEvS

/-!
# G5c milestone 2 (C2bc): the one-sided bound at a point of a disc

**`ordK_ge_of_dvd`.** Over a complete `IntSub S` (K6's `𝒪_r`), let `Y` be a branch `Yⁿ = f(c + t)`
with unit constant term, `ζⁿ = 1`, and `m` distinguished dividing the sheet expansion
`gᵢ = Σ bₖ(c + t)(ζⁱY)ᵏ`. If `(X − β)^μ ∣ m` (`μ ≥ 1`), then at the point `(c + β, ζⁱy)` of `C` over
`𝕂` (`y` the `n`-th root of `f(c + β)` reducing like `Y(0)`) the order of `b` is at least `μ`.

Proof: evaluate at `a = β + t` in `𝕂⟦t⟧⧸(t^μ)` (`evS`). `m(a) = 0`, so `gᵢ(a) = 0`. The image of `Y`
lifts to `Yt` with constant term `y` (its constant term is K6's `evAtS Y β`, which reduces like
`Y(0)`, and `n`-th roots with the same reduction are equal); `ζⁱYt` and the branch `brK` at the point
have the same `n`-th power and constant term, so they agree modulo `t^μ` (`pow_unique_mod`); hence
the branch sum at the point vanishes modulo `t^μ`.
-/

namespace Risch.G5

open Polynomial Valued Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

variable {S : Subring (PadicAlgCl p)} [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]

lemma evS_congr (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    {A : Type*} [CommRing A] [Algebra S A] {a a' : A} (h : a = a') (ha : aeval a m = 0)
    (ha' : aeval a' m = 0) : evS m hm a ha = evS m hm a' ha' := by
  subst h; rfl

lemma comp_X_add_C_comp (Q : 𝕂[X]) (c β : 𝕂) :
    (Q.comp (X + C c)).comp (C β + X) = Q.comp (X + C (β + c)) := by
  rw [comp_assoc]; congr 1; simp only [add_comp, X_comp, C_comp, C_add]; ring

lemma constantCoeff_shiftK (Q : 𝕂[X]) (ξ : 𝕂) : PowerSeries.constantCoeff (shiftK Q ξ) = Q.eval ξ := by
  rw [shiftK, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]

lemma norm_eq_one_of_close {x u : 𝕂} (hu : ‖u‖ = 1) (h : ‖x - u‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ ≤ max ‖x - u‖ ‖u‖ := by
    have := IsUltrametricDist.norm_add_le_max (x - u) u; rwa [sub_add_cancel] at this
  have h2 : ‖u‖ ≤ max ‖x - u‖ ‖x‖ := by
    have := IsUltrametricDist.norm_add_le_max (-(x - u)) x
    rwa [norm_neg, show -(x - u) + x = u by ring] at this
  rw [hu] at h1 h2
  refine le_antisymm (h1.trans (max_le h.le le_rfl)) ?_
  rcases le_max_iff.1 h2 with h' | h'
  · exact absurd h' (not_le.2 h)
  · exact h'

/-- **The one-sided bound at a point of the disc.** -/
theorem ordK_ge_of_dvd (hS : IntSub S) (n : ℕ) (hnK : (n : 𝕂) ≠ 0) (hnk : (n : 𝓀[𝕂]) ≠ 0)
    (fS : S[X]) (B : Fin n → S[X]) (c : S) (Y : PowerSeries S)
    (hY : Y ^ n = shS c fS) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    (ζ : S) (hζ : ζ ^ n = 1) (i : ℕ)
    (m : S[X]) (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal S))
    (hdvd : (m : PowerSeries S) ∣ ∑ k : Fin n, shS c (B k) * (PowerSeries.C ζ ^ i * Y) ^ (k : ℕ))
    (β : 𝕂) (μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : (X - C β) ^ μ ∣ m.map S.subtype)
    (y : 𝕂) (hy : y ^ n = (fS.map S.subtype).eval (β + c))
    (hyY : ‖y - ((PowerSeries.constantCoeff Y : S) : 𝕂)‖ < 1) :
    ((μ : ℤ) : WithTop ℤ) ≤
      ordK n (fS.map S.subtype) (fun k => (B k).map S.subtype) (some (β + c, (ζ : 𝕂) ^ i * y)) := by
  set I := tPow (p := p) μ
  set F := fS.map S.subtype
  set G : 𝕂[X] := C β + X
  set a : PowerSeries 𝕂 ⧸ I := Ideal.Quotient.mk I (G : PowerSeries 𝕂)
  have hXG : (X - C β).comp G = X := by simp [G]
  -- `m(a) = 0`
  have ha : aeval a m = 0 := by
    rw [aeval_mk_coe_S, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨q, hq⟩ := hμ
    rw [hq, mul_comp, pow_comp, hXG, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    exact dvd_mul_right _ _
  set E := evS m hm a ha
  have hE_sh : ∀ Q : S[X], E (shS c Q) =
      Ideal.Quotient.mk I (shiftK (Q.map S.subtype) (β + c)) := fun Q => by
    rw [shS, evS_coe, aeval_mk_coe_S, map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, comp_X_add_C_comp, shiftK]
    rfl
  set yA := E Y
  have hyA : yA ^ n = Ideal.Quotient.mk I (shiftK F (β + c)) := by
    rw [← map_pow, hY, hE_sh]
  obtain ⟨Yt, hYt⟩ := Ideal.Quotient.mk_surjective yA
  -- the constant term of `Yt` is `y`
  have hβm : aeval β m = 0 := by
    obtain ⟨q, hq⟩ := hμ
    rw [aeval_def, eval₂_eq_eval_map, show algebraMap S 𝕂 = S.subtype from rfl, hq, eval_mul,
      eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega), zero_mul]
  have hβ1 : ‖β‖ < 1 := norm_lt_one_of_root_dist_gen (fun x hx => (hS.mem_max x).1 hx) hm
    (by rw [← eval₂_eq_eval_map]; exact hβm)
  have hdeg : 1 ≤ m.natDegree := by
    have hne : m.map S.subtype ≠ 0 := (hm.monic.map _).ne_zero
    have := natDegree_le_of_dvd hμ hne
    rw [natDegree_pow, natDegree_X_sub_C, mul_one, hm.monic.natDegree_map] at this
    omega
  have hcc : ccT (S := S) μ hμ1 yA = evAtS m hm β hβm Y := by
    rw [evS_comp m hm (ccT μ hμ1) a ha Y]
    exact congrFun (congrArg DFunLike.coe (evS_congr m hm (by
      show PowerSeries.constantCoeff (G : PowerSeries 𝕂) = β
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      simp [G]) _ hβm)) Y
  set y' := PowerSeries.constantCoeff Yt
  have hy'cc : y' = evAtS m hm β hβm Y := by rw [← hcc, ← hYt]; rfl
  obtain ⟨hy'1, hy'rd⟩ := evAtS_integral hm hβm hS hβ1 hdeg Y
  rw [← hy'cc] at hy'1 hy'rd
  have hY0n : ‖((PowerSeries.constantCoeff Y : S) : 𝕂)‖ = 1 := (hS.isUnit_iff _).1 hY0
  have hy1 : ‖y‖ = 1 := norm_eq_one_of_close hY0n hyY
  have hy'n : y' ^ n = F.eval (β + c) := by
    have := congrArg (ccT (S := S) μ hμ1) hyA
    rw [map_pow, ← hYt, ccT_mk, ccT_mk, constantCoeff_shiftK] at this
    exact this
  have hyy' : y = y' := by
    refine eq_of_pow_eq_close n hnk (hy.trans hy'n.symm) hy1 ?_
    rw [← rd_eq_iff hy1.le hy'1, hy'rd]
    exact (rd_eq_iff hy1.le hY0n.le).2 hyY
  -- the branch at the point
  have hζ0 : (ζ : 𝕂) ≠ 0 := by
    intro h0
    have : ((ζ ^ n : S) : 𝕂) = 1 := by rw [hζ]; rfl
    rw [SubmonoidClass.coe_pow, h0, zero_pow (by rintro rfl; exact hnK (by simp))] at this
    exact zero_ne_one this
  have hy0 : y ≠ 0 := by rintro rfl; rw [norm_zero] at hy1; exact zero_ne_one hy1
  have hζn : ((ζ : 𝕂) ^ i) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← SubmonoidClass.coe_pow, hζ]; simp
  have hpt : ((ζ : 𝕂) ^ i * y) ^ n = F.eval (β + c) := by rw [mul_pow, hζn, one_mul, hy]
  set W : PowerSeries 𝕂 := PowerSeries.C ((ζ : 𝕂) ^ i) * Yt
  have hWcc : PowerSeries.constantCoeff W = (ζ : 𝕂) ^ i * y := by
    simp only [W, map_mul, PowerSeries.constantCoeff_C, hyy']; rfl
  obtain ⟨hBr, hBr0⟩ := brK_spec' n hnK F (β + c) _ (mul_ne_zero (pow_ne_zero _ hζ0) hy0) hpt
  have hWBr : Ideal.Quotient.mk I W = Ideal.Quotient.mk I (brK n F (β + c) ((ζ : 𝕂) ^ i * y)) := by
    refine pow_unique_mod I n hnK _ _ ?_ (hWcc.trans hBr0.symm)
      (by rw [hWcc]; exact mul_ne_zero (pow_ne_zero _ hζ0) hy0)
    rw [hBr, mul_pow, ← map_pow, hζn, map_one, one_mul, map_pow, hYt, hyA]
  -- the sheet expansion maps to the branch sum, and to `0`
  have hEC : E (PowerSeries.C ζ) = Ideal.Quotient.mk I (PowerSeries.C (ζ : 𝕂)) := by
    rw [show (PowerSeries.C ζ : PowerSeries S) = algebraMap S (PowerSeries S) ζ from rfl,
      AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap, PowerSeries.algebraMap_apply]; rfl
  have hEg : E (∑ k : Fin n, shS c (B k) * (PowerSeries.C ζ ^ i * Y) ^ (k : ℕ)) =
      Ideal.Quotient.mk I (∑ k : Fin n, shiftK ((B k).map S.subtype) (β + c) *
        brK n F (β + c) ((ζ : 𝕂) ^ i * y) ^ (k : ℕ)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hW : Ideal.Quotient.mk I (PowerSeries.C (ζ : 𝕂)) ^ i * E Y = Ideal.Quotient.mk I W := by
      rw [show E Y = yA from rfl, ← hYt, ← map_pow, ← map_mul, ← map_pow]
    rw [map_mul, map_pow, map_mul, map_pow, hE_sh, hEC, hW, hWBr, ← map_pow, ← map_mul]
  have hE0 : E (∑ k : Fin n, shS c (B k) * (PowerSeries.C ζ ^ i * Y) ^ (k : ℕ)) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, evS_coe, ha, zero_mul]
  rw [hEg, mk_tPow_eq_zero_iff] at hE0
  rw [ordK, if_pos (mul_ne_zero (pow_ne_zero _ hζ0) hy0)]
  have hord := PowerSeries.nat_le_order _ μ hE0
  revert hord
  generalize (∑ k : Fin n, shiftK ((B k).map S.subtype) (β + c) *
    brK n F (β + c) ((ζ : 𝕂) ^ i * y) ^ (k : ℕ)).order = o
  intro hord
  cases o with
  | top => exact le_top
  | coe o =>
    have h' : μ ≤ o := by exact_mod_cast hord
    show ((μ : ℤ) : WithTop ℤ) ≤ ((o : ℤ) : WithTop ℤ)
    exact WithTop.coe_le_coe.2 (Int.ofNat_le.2 h')

end Risch.G5
