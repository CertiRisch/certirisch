import Risch.GC.C5b.BP2

/-!
# ADR 0065 C5b-2, amendment B, shared lemma B-Z (B3.5–B3.7): the zero count in A's tube

* `O_(p)`: the elements of `O` with `p`-integral coordinates, a subring; `ĝ` is a ring homomorphism on it.
* Every `g ∈ O` has a nonzero integer multiple in `O_(p)`; for `f ∈ v^k`, some nonzero integer multiple of `f` lies in
  `(v ∩ O_(p))^k`.
* At a point `t₀` of A's tube with `χ(g) = ι₀(ĝ)(t₀)` on `O_(p)` and `χ(v) = 0`: `ord_{t₀} ι₀(ψ̂) ≥ k` for `ψ ∈ v^k`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

section IntPoly

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p])

/-- `p`-integral polynomials over `ℚ`. -/
noncomputable def intPoly : Subring (Polynomial ℚ) where
  carrier := {c | ∀ j, ‖σ (c.coeff j)‖ ≤ 1}
  mul_mem' {c d} hc hd j := by
    rw [coeff_mul, ← mem_zpSub R σ]
    exact Subring.sum_mem _ fun x _ => (zpSub R σ).mul_mem ((mem_zpSub R σ).2 (hc _)) ((mem_zpSub R σ).2 (hd _))
  one_mem' j := by rw [coeff_one]; split_ifs <;> simp
  add_mem' {c d} hc hd j := by
    rw [coeff_add, ← mem_zpSub R σ]; exact (zpSub R σ).add_mem ((mem_zpSub R σ).2 (hc j)) ((mem_zpSub R σ).2 (hd j))
  zero_mem' j := by simp
  neg_mem' {c} hc j := by rw [coeff_neg, map_neg, norm_neg]; exact hc j

theorem mem_intPoly {c : Polynomial ℚ} : c ∈ intPoly R σ ↔ ∀ j, ‖σ (c.coeff j)‖ ≤ 1 := Iff.rfl

/-- A nonzero integer clears the denominators of a polynomial. -/
theorem exists_nat_mul_mem_intPoly (c : Polynomial ℚ) : ∃ m : ℕ, m ≠ 0 ∧ (m : Polynomial ℚ) * c ∈ intPoly R σ := by
  refine ⟨∏ j ∈ Finset.range (c.natDegree + 1), (c.coeff j).den, Finset.prod_ne_zero_iff.2 fun j _ =>
    (c.coeff j).den_nz, fun j => ?_⟩
  rw [← C_eq_natCast, coeff_C_mul]
  by_cases hj : j < c.natDegree + 1
  · have hdvd : (c.coeff j).den ∣ ∏ j ∈ Finset.range (c.natDegree + 1), (c.coeff j).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj)
    obtain ⟨k, hk⟩ := hdvd
    have hint : ((∏ j ∈ Finset.range (c.natDegree + 1), (c.coeff j).den : ℕ) : ℚ) * c.coeff j =
        ((k * (c.coeff j).num : ℤ) : ℚ) := by
      calc ((∏ j ∈ Finset.range (c.natDegree + 1), (c.coeff j).den : ℕ) : ℚ) * c.coeff j
          = (k : ℚ) * (c.coeff j * (c.coeff j).den) := by rw [hk]; push_cast; ring
        _ = _ := by rw [Rat.mul_den_eq_num]; push_cast; ring
    rw [hint, map_intCast]
    exact Padic.norm_int_le_one _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero, norm_zero]; exact zero_le_one

end IntPoly

section Zp

variable (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
  (xA : ℚ) (hxA : ‖σ xA‖ ≤ 1)

/-- Coordinatewise `p`-integral elements of `TabAlg (tab1)`. -/
noncomputable def intTab : Subring (TabAlg (tab1 hA)) where
  carrier := {u | ∀ m, TabAlg.coord u m ∈ intPoly R σ}
  mul_mem' {u v} hu hv m := by
    rw [TabAlg.coord_mul]
    exact Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => (intPoly R σ).mul_mem
      ((intPoly R σ).mul_mem (hu i) (hv j)) fun l => norm_le_of_den σ _ (table_den R.p hgood i j m l)
  one_mem' m := by rw [TabAlg.coord_one]; split_ifs; exacts [(intPoly R σ).one_mem, (intPoly R σ).zero_mem]
  add_mem' {u v} hu hv m := by rw [TabAlg.coord_add]; exact (intPoly R σ).add_mem (hu m) (hv m)
  zero_mem' m := (intPoly R σ).zero_mem
  neg_mem' {u} hu m := by rw [TabAlg.coord_neg]; exact (intPoly R σ).neg_mem (hu m)

/-- **`O_(p)`**: elements of `O` with `p`-integral coordinates. -/
noncomputable def zpO : Subring (Risch.GC.K.OC C) := (intTab R σ hA hgood).comap (coordO hA)

theorem mem_zpO {f : Risch.GC.K.OC C} :
    f ∈ zpO R σ hA hgood ↔ ∀ m, TabAlg.coord (coordO hA f) m ∈ intPoly R σ := Iff.rfl

/-- `ĝ` on `O_(p)`. -/
noncomputable def hatFun (f : zpO R σ hA hgood) : TabAlg (tabZp hA hgood σ xA hxA) :=
  TabAlg.ofCoord fun m => shiftZp σ xA (TabAlg.coord (coordO hA f) m)

theorem iotaL_hat (f : zpO R σ hA hgood) :
    iotaL R σ hA hgood xA hxA (hatFun R σ hA hgood xA hxA f) = kappaL R σ hA xA f := by
  refine TabAlg.ext fun m => ?_
  show PowerSeries.map zq (shiftZp σ xA _) = evL σ xA _
  exact shiftZp_map σ xA hxA _ (f.2 m)

theorem iotaL_injective : Function.Injective (iotaL R σ hA hgood xA hxA) := by
  intro u v h
  refine TabAlg.ext fun m => ?_
  have : PowerSeries.map zq (TabAlg.coord u m) = PowerSeries.map zq (TabAlg.coord v m) :=
    congrArg (fun w => TabAlg.coord w m) h
  exact PowerSeries.map_injective zq (fun a b h => PadicInt.ext h) this

/-- **`ĝ` is a ring homomorphism on `O_(p)`.** -/
noncomputable def hatS : zpO R σ hA hgood →+* TabAlg (tabZp hA hgood σ xA hxA) where
  toFun := hatFun R σ hA hgood xA hxA
  map_one' := iotaL_injective R σ hA hgood xA hxA (by
    rw [iotaL_hat, RingHom.map_one, Subring.coe_one, RingHom.map_one])
  map_mul' f g := iotaL_injective R σ hA hgood xA hxA (by
    rw [RingHom.map_mul, iotaL_hat, iotaL_hat, iotaL_hat, Subring.coe_mul, RingHom.map_mul])
  map_zero' := iotaL_injective R σ hA hgood xA hxA (by
    rw [iotaL_hat, RingHom.map_zero, Subring.coe_zero, RingHom.map_zero])
  map_add' f g := iotaL_injective R σ hA hgood xA hxA (by
    rw [RingHom.map_add, iotaL_hat, iotaL_hat, iotaL_hat, Subring.coe_add, RingHom.map_add])

theorem hatS_eq_psiHat (f : zpO R σ hA hgood) :
    hatS R σ hA hgood xA hxA f = psiHat hA hgood σ xA hxA fun m => TabAlg.coord (coordO hA f) m := rfl

theorem coord_natCast_mul (m : ℕ) (u : TabAlg (tab1 hA)) (i : Fin C.n) :
    TabAlg.coord ((m : TabAlg (tab1 hA)) * u) i = (m : Polynomial ℚ) * TabAlg.coord u i := by
  rw [show (m : TabAlg (tab1 hA)) = algebraMap (Polynomial ℚ) _ (m : Polynomial ℚ) from (map_natCast _ m).symm,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TabAlg.coord_smul]

theorem natCast_mem_intPoly (m : ℕ) : (m : Polynomial ℚ) ∈ intPoly R σ := by
  rw [← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ)]
  intro j; rw [coeff_C]; split_ifs
  · rw [map_natCast]; exact Padic.norm_int_le_one (p := R.p) m
  · simp

/-- **Z1**: every element of `O` has a nonzero integer multiple in `O_(p)`. -/
theorem exists_nat_mul_mem_zpO (g : Risch.GC.K.OC C) : ∃ m : ℕ, m ≠ 0 ∧ (m : Risch.GC.K.OC C) * g ∈ zpO R σ hA hgood := by
  choose ms hms hmem using fun i : Fin C.n => exists_nat_mul_mem_intPoly R σ (TabAlg.coord (coordO hA g) i)
  refine ⟨∏ i, ms i, Finset.prod_ne_zero_iff.2 fun i _ => hms i, fun i => ?_⟩
  rw [map_mul, map_natCast, coord_natCast_mul]
  have hsplit : ((∏ i, ms i : ℕ) : Polynomial ℚ) = ((∏ j ∈ Finset.univ.erase i, ms j : ℕ) : Polynomial ℚ) * (ms i : Polynomial ℚ) := by
    rw [← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [hsplit, mul_assoc]
  exact (intPoly R σ).mul_mem (natCast_mem_intPoly R σ _) (hmem i)

/-- **Z2**: for `f ∈ v^k`, a nonzero integer multiple of `f` lies in `(v ∩ O_(p))^k`. -/
theorem exists_nat_mul_mem_pow (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∀ k (f : Risch.GC.K.OC C), f ∈ v.asIdeal ^ k → ∃ m : ℕ, m ≠ 0 ∧ ∃ f' : zpO R σ hA hgood,
      f' ∈ (v.asIdeal.comap (zpO R σ hA hgood).subtype) ^ k ∧ (f' : Risch.GC.K.OC C) = m * f := by
  intro k
  induction k with
  | zero =>
    intro f _
    obtain ⟨m, hm, hmem⟩ := exists_nat_mul_mem_zpO R σ hA hgood f
    exact ⟨m, hm, ⟨_, hmem⟩, by simp, rfl⟩
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨m₁, hm₁, x', hx', hx'e⟩ := ih x hx
      obtain ⟨m₂, hm₂, hm₂mem⟩ := exists_nat_mul_mem_zpO R σ hA hgood y
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, x' * ⟨_, hm₂mem⟩, ?_, ?_⟩
      · rw [pow_succ]
        refine Ideal.mul_mem_mul hx' ?_
        rw [Ideal.mem_comap]
        exact Ideal.mul_mem_left _ _ hy
      · rw [Subring.coe_mul, hx'e]; push_cast; ring
    · obtain ⟨m₁, hm₁, x', hx', hx'e⟩ := hx
      obtain ⟨m₂, hm₂, y', hy', hy'e⟩ := hy
      have hnat : ∀ m : ℕ, ((m : Risch.GC.K.OC C) : Risch.GC.K.OC C) ∈ zpO R σ hA hgood := fun m =>
        natCast_mem (zpO R σ hA hgood) m
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ⟨_, hnat m₂⟩ * x' + ⟨_, hnat m₁⟩ * y', ?_, ?_⟩
      · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx') (Ideal.mul_mem_left _ _ hy')
      · rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, hx'e, hy'e]; push_cast; ring

end Zp

end Risch.GC.C5b
