import Risch.G5.RedRecentre
import Risch.JacK.F8Spec

/-!
# G5c milestone 2 (C2bc): centres, branches and roots of unity over `𝒪_r`, for `yⁿ`

* `exists_centre_n`: K6's `exists_centre` for `yⁿ = f` (`n ≠ 0` in `k`): a point `(ξ̄, η̄)` of `C̄`
  with `η̄ ≠ 0` and algebraic coordinates lifts to a centre `c` and a branch `Y` (`Yⁿ = f(c + t)`,
  `Y(0)` a unit reducing to `η̄`) over some `𝒪_r` (review M-3: `exists_branch_gen`'s `yⁿ` form).
* `exists_primitiveRoot_padic'`: for `p ≡ 1 (mod n)` a primitive `n`-th root of unity in `ℤ_p`
  whose reduction is primitive in `k`.
* `integral_nthRoot`: an `n`-th root of a value of an `F_p`-polynomial at an algebraic point is
  algebraic (K6's `integral_sqrt` for `n`).
-/

namespace Risch.G5

open Polynomial Valued Risch.JacK Risch.JacK.Unram

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- **A point `(ξ̄, η̄)` of `yⁿ = f̄`, `η̄ ≠ 0`, lifts to a centre and a branch over some `𝒪_r`.** -/
theorem exists_centre_n (n : ℕ) (hn : (n : 𝓀[𝕂]) ≠ 0) (P : ℤ_[p][X]) {ξ η : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0) (hη0 : η ≠ 0)
    (hpt : η ^ n = ((P.map red).map zmodK).eval ξ) :
    ∃ (r : ℕ) (G : Gen p r) (c : G.R) (Y : PowerSeries G.R), rd (c : 𝕂) = ξ ∧
      Y ^ n = shS c (P.map G.zp) ∧ IsUnit (PowerSeries.constantCoeff Y) ∧
      rd ((PowerSeries.constantCoeff Y : G.R) : 𝕂) = η := by
  obtain ⟨r, G, a, b, ha, hb⟩ := exists_gen_point hξ hη
  have hS := G.intSub
  set c := G.at a
  set η' := G.at b
  set Pm := P.map G.zp
  set fc := Pm.eval c
  have hrdS : (rdS hS).comp G.zp = zmodK.comp red := RingHom.ext fun z => by
    simp only [RingHom.comp_apply, rdS_apply, Gen.coe_zp, rd_psi]
  have hc : rdS hS c = ξ := ha
  have hfc : rdS hS fc = ((P.map red).map zmodK).eval ξ := by
    rw [show fc = P.eval₂ G.zp c from eval_map _ _, hom_eval₂, hrdS, hc, Polynomial.map_map,
      eval_map]
  have hη' : rdS hS η' = η := hb
  have hunit : ∀ x : G.R, rdS hS x ≠ 0 → IsUnit x := fun x hx => by
    rw [hS.isUnit_iff]; exact norm_eq_one_of_rd_ne_zero (hS.norm_le x) hx
  have hnR : rdS hS (n : G.R) = (n : 𝓀[𝕂]) := map_natCast _ n
  obtain ⟨y₀, hy₀, hy₀η⟩ := Risch.GC.exists_isRoot_of_isAdicComplete
    (IsLocalRing.maximalIdeal G.R) (X ^ n - C fc) η'
    (by
      rw [← rdS_eq_zero_iff hS]
      simp only [eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hη', hfc, hpt, sub_self])
    (by
      apply IsUnit.map
      refine hunit _ ?_
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_pow, eval_X, map_mul, map_pow, hη', hnR]
      exact mul_ne_zero hn (pow_ne_zero _ hη0))
  have hy₀n : y₀ ^ n = fc := by
    have := hy₀; simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  have hy₀r : rdS hS y₀ = η := by
    rw [← hη', ← sub_eq_zero, ← map_sub, rdS_eq_zero_iff]; exact hy₀η
  obtain ⟨Y, hY, hY0⟩ := exists_branch_n n (shS c Pm) y₀ (by
      rw [shS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add, hy₀n])
    (hunit _ (by rw [map_mul, map_pow, hy₀r, hnR]; exact mul_ne_zero hn (pow_ne_zero _ hη0)))
  refine ⟨r, G, c, Y, hc, hY, ?_, ?_⟩
  · rw [hY0]; exact hunit _ (by rw [hy₀r]; exact hη0)
  · rw [hY0]; exact hy₀r

/-- **A primitive `n`-th root of unity in `ℤ_p` with primitive reduction** (`p ≡ 1 (mod n)`). -/
theorem exists_primitiveRoot_padic' (n : ℕ) (hn : 0 < n) (hnp : p % n = 1) :
    ∃ ζ : ℤ_[p], IsPrimitiveRoot ζ n ∧ IsPrimitiveRoot (zmodK (p := p) (red ζ)) n := by
  have hp2 := hp.out.two_le
  have hdvd : n ∣ p - 1 := by
    have := Nat.div_add_mod p n
    exact ⟨p / n, by omega⟩
  have hnlt : n < p := by
    have := Nat.le_of_dvd (by omega) hdvd; omega
  obtain ⟨ζ₀, hζ₀⟩ := exists_primitiveRoot_zmod n hdvd
  set a : ℤ_[p] := ((ζ₀.val : ℕ) : ℤ_[p])
  have ha : red a = ζ₀ := by simp [a]
  have hζ0 : ζ₀ ≠ 0 := hζ₀.ne_zero (by omega)
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hn h) (by omega)
  obtain ⟨z, hz, hza, -⟩ := Risch.JacK.hensel_simple (F := X ^ n - 1) (a := a)
    (by simp [ha, hζ₀.pow_eq_one]) (by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow,
        eval_X, map_mul, map_natCast, map_pow, ha]
      exact mul_ne_zero hn0 (pow_ne_zero _ hζ0))
  have hzn : z ^ n = 1 := by simpa [sub_eq_zero] using hz
  have hzr : red z = ζ₀ := by rw [hza, ha]
  refine ⟨z, ⟨hzn, fun l hl => hζ₀.dvd_of_pow_eq_one l ?_⟩, ?_⟩
  · rw [← hzr, ← map_pow, hl, map_one]
  · rw [hzr]; exact hζ₀.map_of_injective zmodK.injective

/-- An `n`-th root (`n ≥ 1`) of a value of an `F_p`-polynomial at an algebraic point is algebraic. -/
lemma integral_nthRoot (n : ℕ) (hn : 0 < n) {ξ η : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (f : (ZMod p)[X]) (hη : η ^ n = (f.map zmodK).eval ξ) :
    ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0 := by
  let _ : Algebra (ZMod p) 𝓀[𝕂] := zmodK.toAlgebra
  have hI : ∀ z : 𝓀[𝕂], IsIntegral (ZMod p) z ↔
      ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval z = 0 := fun z => by
    constructor
    · rintro ⟨g, hg, h⟩; exact ⟨g, hg, by rw [eval_map]; exact h⟩
    · rintro ⟨g, hg, h⟩; exact ⟨g, hg, by rw [← eval_map]; exact h⟩
  have hξi : IsIntegral (ZMod p) ξ := (hI ξ).2 hξ
  have hal : ∀ a : ZMod p, IsIntegral (ZMod p) (zmodK a) := fun a => isIntegral_algebraMap (x := a)
  have hfi : ∀ q : (ZMod p)[X], IsIntegral (ZMod p) ((q.map zmodK).eval ξ) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.map_C, eval_C]; exact hal a
    | add q r hq hr => rw [Polynomial.map_add, eval_add]; exact hq.add hr
    | monomial k a _ =>
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, eval_mul, eval_C,
        eval_pow, eval_X]
      exact (hal a).mul (hξi.pow (k + 1))
  have hfi := hfi f
  rw [← hη] at hfi
  exact (hI η).1 (IsIntegral.of_pow hn hfi)

end Risch.G5
