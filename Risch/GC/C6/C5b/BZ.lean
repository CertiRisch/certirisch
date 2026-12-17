import Risch.GC.C6.C5b.BP2
import Risch.AlgC.M4.Weierstrass

/-!
# ADR 0065 C5b-2, amendment B, shared lemma B-Z (B3.5–B3.7): the zero count in A's tube

* `O_(p)`: the elements of `O` with `p`-integral coordinates, a subring; `ĝ` is a ring homomorphism on it.
* Every `g ∈ O` has a nonzero integer multiple in `O_(p)`; for `f ∈ v^k`, some nonzero integer multiple of `f` lies in
  `(v ∩ O_(p))^k`.
* At a point `t₀` of A's tube with `χ(g) = ι₀(ĝ)(t₀)` on `O_(p)` and `χ(v) = 0`: `ord_{t₀} ι₀(ψ̂) ≥ k` for `ψ ∈ v^k`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

section IntPoly

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])

/-- `p`-integral polynomials over `K`. -/
noncomputable def intPoly : Subring (Polynomial K) where
  carrier := {c | ∀ j, ‖σ (c.coeff j)‖ ≤ 1}
  mul_mem' {c d} hc hd j := by
    rw [coeff_mul, ← mem_zpSub R σ]
    exact Subring.sum_mem _ fun x _ => (zpSub R σ).mul_mem ((mem_zpSub R σ).2 (hc _)) ((mem_zpSub R σ).2 (hd _))
  one_mem' j := by rw [coeff_one]; split_ifs <;> simp
  add_mem' {c d} hc hd j := by
    rw [coeff_add, ← mem_zpSub R σ]; exact (zpSub R σ).add_mem ((mem_zpSub R σ).2 (hc j)) ((mem_zpSub R σ).2 (hd j))
  zero_mem' j := by simp
  neg_mem' {c} hc j := by rw [coeff_neg, map_neg, norm_neg]; exact hc j

theorem mem_intPoly {c : Polynomial K} : c ∈ intPoly R σ ↔ ∀ j, ‖σ (c.coeff j)‖ ≤ 1 := Iff.rfl

/-- A nonzero integer clears the `σ`-denominators of a polynomial. Over `K` the ℚ copy's product of
denominators is not available; a power of `p` works: `‖σ(p^N c_j)‖ = p^{−N}‖σ c_j‖ ≤ 1` once
`Σ_j ‖σ c_j‖ ≤ p^N`. -/
theorem exists_nat_mul_mem_intPoly (c : Polynomial K) : ∃ m : ℕ, m ≠ 0 ∧ (m : Polynomial K) * c ∈ intPoly R σ := by
  have hp : (1 : ℝ) < R.p := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ j ∈ Finset.range (c.natDegree + 1), ‖σ (c.coeff j)‖) hp
  refine ⟨R.p ^ N, pow_ne_zero _ (Fact.out : R.p.Prime).ne_zero, fun j => ?_⟩
  rw [← C_eq_natCast, coeff_C_mul, map_mul, norm_mul, map_natCast, Nat.cast_pow, Padic.norm_p_pow, zpow_neg,
    zpow_natCast]
  have hpos : (0 : ℝ) < (R.p : ℝ) ^ N := by positivity
  by_cases hj : j < c.natDegree + 1
  · have hle : ‖σ (c.coeff j)‖ ≤ ∑ j ∈ Finset.range (c.natDegree + 1), ‖σ (c.coeff j)‖ :=
      Finset.single_le_sum (f := fun j => ‖σ (c.coeff j)‖) (fun i _ => norm_nonneg _) (Finset.mem_range.2 hj)
    calc ((R.p : ℝ) ^ N)⁻¹ * ‖σ (c.coeff j)‖ ≤ ((R.p : ℝ) ^ N)⁻¹ * (R.p : ℝ) ^ N := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero, mul_zero]; exact zero_le_one

end IntPoly

section Zp

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)

/-- Coordinatewise `p`-integral elements of `TabAlg (tab1)`. -/
noncomputable def intTab : Subring (TabAlg (tab1 hA)) where
  carrier := {u | ∀ m, TabAlg.coord u m ∈ intPoly R σ}
  mul_mem' {u v} hu hv m := by
    rw [TabAlg.coord_mul]
    exact Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => (intPoly R σ).mul_mem
      ((intPoly R σ).mul_mem (hu i) (hv j)) fun l => (table_norm R hR hgood i j m l)
  one_mem' m := by rw [TabAlg.coord_one]; split_ifs; exacts [(intPoly R σ).one_mem, (intPoly R σ).zero_mem]
  add_mem' {u v} hu hv m := by rw [TabAlg.coord_add]; exact (intPoly R σ).add_mem (hu m) (hv m)
  zero_mem' m := (intPoly R σ).zero_mem
  neg_mem' {u} hu m := by rw [TabAlg.coord_neg]; exact (intPoly R σ).neg_mem (hu m)

/-- **`O_(p)`**: elements of `O` with `p`-integral coordinates. -/
noncomputable def zpO : Subring (Risch.GC.K.OC C) := (intTab R σ hR hA hgood).comap (coordO hA)

theorem mem_zpO {f : Risch.GC.K.OC C} :
    f ∈ zpO R σ hR hA hgood ↔ ∀ m, TabAlg.coord (coordO hA f) m ∈ intPoly R σ := Iff.rfl

/-- `ĝ` on `O_(p)`. -/
noncomputable def hatFun (f : zpO R σ hR hA hgood) : TabAlg (tabZp hA hgood σ hR xA hxA) :=
  TabAlg.ofCoord fun m => shiftZp σ xA (TabAlg.coord (coordO hA f) m)

theorem iotaL_hat (f : zpO R σ hR hA hgood) :
    iotaL R σ hR hA hgood xA hxA (hatFun R σ hR hA hgood xA hxA f) = kappaL R σ hA xA f := by
  refine TabAlg.ext fun m => ?_
  show PowerSeries.map zq (shiftZp σ xA _) = evL σ xA _
  exact shiftZp_map σ xA hxA _ (f.2 m)

theorem iotaL_injective : Function.Injective (iotaL R σ hR hA hgood xA hxA) := by
  intro u v h
  refine TabAlg.ext fun m => ?_
  have : PowerSeries.map zq (TabAlg.coord u m) = PowerSeries.map zq (TabAlg.coord v m) :=
    congrArg (fun w => TabAlg.coord w m) h
  exact PowerSeries.map_injective zq (fun a b h => PadicInt.ext h) this

/-- **`ĝ` is a ring homomorphism on `O_(p)`.** -/
noncomputable def hatS : zpO R σ hR hA hgood →+* TabAlg (tabZp hA hgood σ hR xA hxA) where
  toFun := hatFun R σ hR hA hgood xA hxA
  map_one' := iotaL_injective R σ hR hA hgood xA hxA (by
    rw [iotaL_hat, RingHom.map_one, Subring.coe_one, RingHom.map_one])
  map_mul' f g := iotaL_injective R σ hR hA hgood xA hxA (by
    rw [RingHom.map_mul, iotaL_hat, iotaL_hat, iotaL_hat, Subring.coe_mul, RingHom.map_mul])
  map_zero' := iotaL_injective R σ hR hA hgood xA hxA (by
    rw [iotaL_hat, RingHom.map_zero, Subring.coe_zero, RingHom.map_zero])
  map_add' f g := iotaL_injective R σ hR hA hgood xA hxA (by
    rw [RingHom.map_add, iotaL_hat, iotaL_hat, iotaL_hat, Subring.coe_add, RingHom.map_add])

theorem hatS_eq_psiHat (f : zpO R σ hR hA hgood) :
    hatS R σ hR hA hgood xA hxA f = psiHat hA hgood σ hR xA hxA fun m => TabAlg.coord (coordO hA f) m := rfl

theorem coord_natCast_mul (m : ℕ) (u : TabAlg (tab1 hA)) (i : Fin C.n) :
    TabAlg.coord ((m : TabAlg (tab1 hA)) * u) i = (m : Polynomial K) * TabAlg.coord u i := by
  rw [show (m : TabAlg (tab1 hA)) = algebraMap (Polynomial K) _ (m : Polynomial K) from (map_natCast _ m).symm,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TabAlg.coord_smul]

theorem natCast_mem_intPoly (m : ℕ) : (m : Polynomial K) ∈ intPoly R σ := by
  rw [← map_natCast (Polynomial.C : K →+* Polynomial K)]
  intro j; rw [coeff_C]; split_ifs
  · rw [map_natCast]; exact Padic.norm_int_le_one (p := R.p) m
  · simp

/-- **Z1**: every element of `O` has a nonzero integer multiple in `O_(p)`. -/
theorem exists_nat_mul_mem_zpO (g : Risch.GC.K.OC C) : ∃ m : ℕ, m ≠ 0 ∧ (m : Risch.GC.K.OC C) * g ∈ zpO R σ hR hA hgood := by
  choose ms hms hmem using fun i : Fin C.n => exists_nat_mul_mem_intPoly R σ (TabAlg.coord (coordO hA g) i)
  refine ⟨∏ i, ms i, Finset.prod_ne_zero_iff.2 fun i _ => hms i, fun i => ?_⟩
  rw [map_mul, map_natCast, coord_natCast_mul]
  have hsplit : ((∏ i, ms i : ℕ) : Polynomial K) = ((∏ j ∈ Finset.univ.erase i, ms j : ℕ) : Polynomial K) * (ms i : Polynomial K) := by
    rw [← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [hsplit, mul_assoc]
  exact (intPoly R σ).mul_mem (natCast_mem_intPoly R σ _) (hmem i)

/-- **Z2**: for `f ∈ v^k`, a nonzero integer multiple of `f` lies in `(v ∩ O_(p))^k`. -/
theorem exists_nat_mul_mem_pow (v : HeightOneSpectrum (Risch.GC.K.OC C)) :
    ∀ k (f : Risch.GC.K.OC C), f ∈ v.asIdeal ^ k → ∃ m : ℕ, m ≠ 0 ∧ ∃ f' : zpO R σ hR hA hgood,
      f' ∈ (v.asIdeal.comap (zpO R σ hR hA hgood).subtype) ^ k ∧ (f' : Risch.GC.K.OC C) = m * f := by
  intro k
  induction k with
  | zero =>
    intro f _
    obtain ⟨m, hm, hmem⟩ := exists_nat_mul_mem_zpO R σ hR hA hgood f
    exact ⟨m, hm, ⟨_, hmem⟩, by simp, rfl⟩
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨m₁, hm₁, x', hx', hx'e⟩ := ih x hx
      obtain ⟨m₂, hm₂, hm₂mem⟩ := exists_nat_mul_mem_zpO R σ hR hA hgood y
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, x' * ⟨_, hm₂mem⟩, ?_, ?_⟩
      · rw [pow_succ]
        refine Ideal.mul_mem_mul hx' ?_
        rw [Ideal.mem_comap]
        exact Ideal.mul_mem_left _ _ hy
      · rw [Subring.coe_mul, hx'e]; push_cast; ring
    · obtain ⟨m₁, hm₁, x', hx', hx'e⟩ := hx
      obtain ⟨m₂, hm₂, y', hy', hy'e⟩ := hy
      have hnat : ∀ m : ℕ, ((m : Risch.GC.K.OC C) : Risch.GC.K.OC C) ∈ zpO R σ hR hA hgood := fun m =>
        natCast_mem (zpO R σ hR hA hgood) m
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ⟨_, hnat m₂⟩ * x' + ⟨_, hnat m₁⟩ * y', ?_, ?_⟩
      · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx') (Ideal.mul_mem_left _ _ hy')
      · rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, hx'e, hy'e]; push_cast; ring

end Zp

section Order

variable {p : ℕ} [Fact p.Prime]

theorem one_le_orderAt (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f : PowerSeries ℤ_[p]) (hf : evAt t₀ ht f = 0) :
    1 ≤ Risch.AlgC.M4.orderAt t₀ f :=
  PowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hf

theorem orderAt_add_ge (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (f g : PowerSeries ℤ_[p]) :
    min (Risch.AlgC.M4.orderAt t₀ f) (Risch.AlgC.M4.orderAt t₀ g) ≤ Risch.AlgC.M4.orderAt t₀ (f + g) := by
  simp only [Risch.AlgC.M4.orderAt]
  rw [Risch.AlgC.M4.recentre_add t₀ ht]
  exact PowerSeries.min_order_le_order_add _ _

theorem orderAt_natCast (t₀ : ℂ_[p]) (m : ℕ) (hm : m ≠ 0) : Risch.AlgC.M4.orderAt t₀ (m : PowerSeries ℤ_[p]) = 0 := by
  have hm' : (Polynomial.C (m : ℤ_[p]) : ℤ_[p][X]) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]; exact_mod_cast hm
  have := Risch.AlgC.M4.orderAt_coe t₀ _ hm'
  rw [Polynomial.coe_C, map_natCast, Polynomial.map_C, Polynomial.rootMultiplicity_C] at this
  exact_mod_cast this

end Order

section Points

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (hxA : ‖σ xA‖ ≤ 1)
  (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)] (t₀ : ℂ_[R.p]) (ht : ‖t₀‖ < 1)
  (hχx : χ (algebraMap (Polynomial K) (Risch.GC.K.OC C) X) = Risch.AlgC.M4.embC σ xA + t₀)
  (ι₀ : TabAlg (tabZp hA hgood σ hR xA hxA) →+* PowerSeries ℤ_[R.p]) (ε₀ : TabAlg (tabZp hA hgood σ hR xA hxA))
  (hι : ∀ u, u * ε₀ = ι₀ u • ε₀) (hε : chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx ε₀ = 1)

include hι hε in
theorem evAt_iota (u : TabAlg (tabZp hA hgood σ hR xA hxA)) :
    evAt t₀ ht (ι₀ u) = chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx u := by
  have h := congrArg (chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx) (hι u)
  rw [map_mul, hε, mul_one, chiHat_smul, hε, mul_one] at h
  exact h.symm

theorem InB_coordO (z : Risch.GC.K.OC C) : InBK C B (z : FF C) fun i => TabAlg.coord (coordO hA z) i :=
  Classical.choose_spec (exists_InB C (checkMax_of_accept hA) z)

theorem chiHat_hatS (f : zpO R σ hR hA hgood) :
    chiHat R σ hR hA hgood xA hxA χ t₀ ht hχx (hatS R σ hR hA hgood xA hxA f) = χ f :=
  chiHat_psiHat R σ hR hA hgood xA hxA χ t₀ ht hχx f _ (InB_coordO hA f) fun i => f.2 i

include hι hε in
/-- **Z3**: on `(v ∩ O_(p))^k`, `ord_{t₀} ι₀(ĝ) ≥ k`. -/
theorem le_orderAt_pow (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hχv : ∀ g ∈ v.asIdeal, χ g = 0) :
    ∀ (k : ℕ) (f : zpO R σ hR hA hgood), f ∈ (v.asIdeal.comap (zpO R σ hR hA hgood).subtype) ^ k →
      (k : ℕ∞) ≤ Risch.AlgC.M4.orderAt t₀ (ι₀ (hatS R σ hR hA hgood xA hxA f)) := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [RingHom.map_mul, RingHom.map_mul, Risch.AlgC.M4.orderAt_mul t₀ ht]
      have h1 := ih x hx
      have h2 : 1 ≤ Risch.AlgC.M4.orderAt t₀ (ι₀ (hatS R σ hR hA hgood xA hxA y)) := by
        refine one_le_orderAt t₀ ht _ ?_
        rw [evAt_iota R σ hR hA hgood xA hxA χ t₀ ht hχx ι₀ ε₀ hι hε, chiHat_hatS]
        exact hχv _ hy
      push_cast
      exact add_le_add h1 h2
    · beta_reduce at hx hy ⊢
      rw [RingHom.map_add, RingHom.map_add]
      exact le_trans (le_min hx hy) (orderAt_add_ge t₀ ht _ _)

set_option maxHeartbeats 1000000 in
include hι hε in
/-- **B3.5**: `ψ ∈ v^k` (and `p`-integral) gives `ord_{t₀} ι₀(ψ̂) ≥ k`. -/
theorem le_orderAt_psi (v : HeightOneSpectrum (Risch.GC.K.OC C)) (hχv : ∀ g ∈ v.asIdeal, χ g = 0) (k : ℕ)
    (ψ : zpO R σ hR hA hgood) (hψ : (ψ : Risch.GC.K.OC C) ∈ v.asIdeal ^ k) :
    (k : ℕ∞) ≤ Risch.AlgC.M4.orderAt t₀ (ι₀ (hatS R σ hR hA hgood xA hxA ψ)) := by
  obtain ⟨m, hm, f', hf', hf'e⟩ := exists_nat_mul_mem_pow R σ hR hA hgood v k ψ hψ
  have h := le_orderAt_pow R σ hR hA hgood xA hxA χ t₀ ht hχx ι₀ ε₀ hι hε v hχv k f' hf'
  have hf'eq : f' = (m : zpO R σ hR hA hgood) * ψ := Subtype.ext (by rw [hf'e, Subring.coe_mul, Subring.coe_natCast])
  have hmap : ι₀ (hatS R σ hR hA hgood xA hxA ((m : zpO R σ hR hA hgood) * ψ)) =
      (m : PowerSeries ℤ_[R.p]) * ι₀ (hatS R σ hR hA hgood xA hxA ψ) := by
    rw [RingHom.map_mul, RingHom.map_mul, map_natCast (hatS R σ hR hA hgood xA hxA), map_natCast ι₀]
  rw [hf'eq, hmap, Risch.AlgC.M4.orderAt_mul t₀ ht, orderAt_natCast t₀ m hm, zero_add] at h
  exact h

end Points

end Risch.GC.C5b.OverK
