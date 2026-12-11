import Risch.AlgC.M4.P7.DescP
import Risch.AlgC.M3.BiInfMax
import Risch.AlgC.M1.DescentCoord

/-!
# ADR 0062 P7 (D, descent): polynomial coordinates on class P (`coord_poly_P`)

An element `z` of a realization with `ord φ(z) ≥ 0` wherever `ord φ(x) ≥ 0` has polynomial coordinates
`z = Σₖ bₖ(x) yᵏ`, `bₖ ∈ Ck[x]`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.Hyp

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

/-- **`φ(y)` has order `≥ 0` where `φ(x)` is a power series** (`y` is integral over `ℚ[x]`). -/
lemma phi_y_nonneg (R : AlgReal inp Ck L) (p : DPlace Ck L) (u₀ : PowerSeries Ck)
    (hx : p.φ R.x = HahnSeries.ofPowerSeries ℤ Ck u₀) : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
  set ψ : ℚ[X] →+* PowerSeries Ck := eval₂RingHom (algebraMap ℚ (PowerSeries Ck)) u₀ with hψ
  have hcomp : (HahnSeries.ofPowerSeries ℤ Ck).comp ψ = eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact congrArg (· q) (Subsingleton.elim (((HahnSeries.ofPowerSeries ℤ Ck).comp ψ).comp Polynomial.C)
        ((eval₂RingHom (algebraMap ℚ (LaurentSeries Ck)) (p.φ R.x)).comp Polynomial.C))
    · simp [ψ, hx]
  refine Risch.AlgC.M3.orderTop_nonneg_of_root (p.φ R.y) (inp.C.toPoly.map ψ)
    ((Risch.GC.K.toPoly_monic _).map _) ?_
  rw [eval₂_map, show algebraMap (PowerSeries Ck) (LaurentSeries Ck) = HahnSeries.ofPowerSeries ℤ Ck from rfl, hcomp]
  exact φ_curve R p

/-- **At a root `β` of multiplicity `e` of `F(α, ·)`, a polynomial `G` with `ord G(φ(y)) ≥ e` at `β`'s branch place
has a root of multiplicity `≥ e` at `β`.** -/
lemma mult_ge_of_branch (hC : ClassP inp.C) (R : AlgReal inp Ck L) (α β : Ck)
    (hβ : β ∈ ((FCk Ck inp.C).map (evalRingHom α)).roots) (G : Ck[X]) (hG0 : G ≠ 0)
    (hord : ∀ p : DPlace Ck L, p.φ R.x = algebraMap Ck (LaurentSeries Ck) α +
        T ^ rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) → (p.φ R.y).coeff 0 = β →
      (rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) : ℤ) ≤ (G.eval₂ HahnSeries.C (p.φ R.y)).order) :
    rootMultiplicity β ((FCk Ck inp.C).map (evalRingHom α)) ≤ rootMultiplicity β G := by
  classical
  set f := (FCk Ck inp.C).map (evalRingHom α) with hf
  have hf0 : f ≠ 0 := ((FCk_monic Ck inp.C).map _).ne_zero
  set e := rootMultiplicity β f with he
  have he0 : 0 < e := (rootMultiplicity_pos hf0).2 ((mem_roots hf0).1 hβ)
  obtain ⟨Rs, hRc, hRs⟩ := root_data (inp := gin inp) hC α β hβ
  obtain ⟨ζ, hζ⟩ : Rs.Nonempty := Finset.card_pos.1 (by rw [hRc]; exact he0)
  obtain ⟨p, hpx, hp0, hp1⟩ := exists_place_fin (toGP R hC) α β ζ hf0 e he.symm he0 (hRs ζ hζ).1 (hRs ζ hζ).2 e he0
    dvd_rfl
  have hpx' : p.φ R.x = algebraMap Ck (LaurentSeries Ck) α + T ^ e := hpx
  have hp0' : (p.φ R.y).coeff 0 = β := hp0
  have hp1' : (p.φ R.y).coeff 1 = ζ := by have := hp1; rwa [Nat.div_self he0] at this
  have hy : (0 : WithTop ℤ) ≤ (p.φ R.y).orderTop := by
    refine phi_y_nonneg R p (PowerSeries.C α + PowerSeries.X ^ e) ?_
    rw [hpx', map_add, map_pow, HahnSeries.ofPowerSeries_X, ← Risch.GCInt.C_eq_algebraMap,
      HahnSeries.ofPowerSeries_C, T]
  have h := hord p hpx' hp0'
  -- `G = (Y − β)^m · H`, `H(β) ≠ 0`
  obtain ⟨H, hGH, hHβ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG0 β
  set m := rootMultiplicity β G with hm
  have hHβ' : H.eval β ≠ 0 := fun h0 => hHβ (dvd_iff_isRoot.2 h0)
  have hH := coeff0_evalC hy H
  rw [hp0'] at hH
  have hHne : H.eval₂ HahnSeries.C (p.φ R.y) ≠ 0 := fun h0 => hHβ' (by rw [← hH.2, h0, HahnSeries.coeff_zero])
  have hHord : (H.eval₂ HahnSeries.C (p.φ R.y)).order = 0 := by
    have h1 : 0 ≤ (H.eval₂ HahnSeries.C (p.φ R.y)).order := by
      have := hH.1; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hHne] at this; exact_mod_cast this
    by_contra hne
    exact hHβ' (by rw [← hH.2]; exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_ne h1 (Ne.symm hne)))
  by_cases he1 : e = 1
  · -- `e = 1`: the constant coefficient `G(β)` vanishes
    rw [he1] at h ⊢
    have hG := coeff0_evalC hy G
    rw [hp0'] at hG
    have hGβ : G.eval β = 0 := by
      rw [← hG.2]; exact HahnSeries.coeff_eq_zero_of_lt_order (by push_cast at h; omega)
    exact Nat.one_le_iff_ne_zero.2 fun h0 => hG0 (rootMultiplicity_eq_zero_iff.1 h0 hGβ)
  · -- `e ≥ 2`: `F_y(α, β) = 0`, so `F_x(α, β) ≠ 0` (smoothness), so `ζ ≠ 0` and `ord (φ(y) − β) = 1`
    have hζ0 : ζ ≠ 0 := by
      intro hz0
      have hQ := (hRs ζ hζ).1
      rw [hz0, Q0, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C, zero_pow (show rootMultiplicity β (map (evalRingHom α) (FCk Ck (gin inp).C)) ≠ 0 from he0.ne'), mul_zero,
        add_zero, bco_one_zero] at hQ
      have hfy : (derivative f).IsRoot β :=
        (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hf0).1 (by rw [← he]; omega) 1 le_rfl
      have hsm := (Risch.AlgC.M4.P4.smoothProjP_any Ck inp.C hC).1 α β ((mem_roots hf0).1 hβ)
      rcases hsm with hx | hyy
      · exact hx hQ
      · apply hyy
        rw [hf, derivative_map] at hfy
        exact hfy
    set d := p.φ R.y - HahnSeries.C β with hd
    have hdc0 : d.coeff 0 = 0 := by rw [hd, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, hp0', sub_self]
    have hdc1 : d.coeff 1 = ζ := by
      rw [hd, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by norm_num), sub_zero, hp1']
    have hd0 : d ≠ 0 := fun h0 => hζ0 (by rw [← hdc1, h0, HahnSeries.coeff_zero])
    have hdtop : (0 : WithTop ℤ) ≤ d.orderTop :=
      le_trans (le_min hy (nn_C β).1) (HahnSeries.min_orderTop_le_orderTop_sub)
    have hd1 : d.order = 1 := by
      have h0 : 0 ≤ d.order := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hd0] at hdtop; exact_mod_cast hdtop
      have hne0 : d.order ≠ 0 := fun h0' => by
        have := (HahnSeries.coeff_order_eq_zero (x := d)).not.2 hd0; rw [h0', hdc0] at this; exact this rfl
      have hle : d.order ≤ 1 := HahnSeries.order_le_of_coeff_ne_zero (by rw [hdc1]; exact hζ0)
      omega
    have hdeval : G.eval₂ HahnSeries.C (p.φ R.y) = d ^ m * H.eval₂ HahnSeries.C (p.φ R.y) := by
      rw [hGH, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
    rw [hdeval, HahnSeries.order_mul (pow_ne_zero _ hd0) hHne, HahnSeries.order_pow, hHord, add_zero, hd1,
      nsmul_eq_mul, mul_one] at h
    exact_mod_cast h

end Risch.AlgC.M4.P7
