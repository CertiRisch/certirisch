import Risch.AlgC.M3.DS1Inf3

/-!
# ADR 0060 stage S4: D-S1 at infinity, identity (2) (`ds1inf_plan.md`)

At an affine point `(ξ, η)` with `ξ ≠ 0`, `η ≠ 0`: the `e` points `(ξ, ζⁱη)` over the auxiliary point
`(ξ⁻¹, ηᵉξ^{−β})` carry, in sum, the auxiliary curve's order of `c` there. The local variables are
related by the substitution `T − ξ⁻¹ = (ξ + t)⁻¹ − ξ⁻¹`, of order exactly `1` (Mathlib's
`PowerSeries.subst`, inverted by `substInvOfIsUnit`).
-/

namespace Risch.AlgC.M3

open Polynomial

section Subst

variable {L : Type} [Field L]

/-- **A substitution of order exactly `1` preserves orders.** -/
lemma order_subst_eq (φ : PowerSeries L) (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : IsUnit (PowerSeries.coeff 1 φ)) (f : PowerSeries L) :
    PowerSeries.order (PowerSeries.subst φ f : PowerSeries L) = f.order := by
  apply le_antisymm
  · set ψ := φ.substInvOfIsUnit h1
    have hψ0 : PowerSeries.constantCoeff ψ = 0 := PowerSeries.constantCoeff_substInvOfIsUnit φ h1
    have hback : PowerSeries.subst ψ (PowerSeries.subst φ f : PowerSeries L) = f := by
      rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' h0)
        (PowerSeries.HasSubst.of_constantCoeff_zero' hψ0), PowerSeries.subst_substInvOfIsUnit_right φ h0 h1,
        PowerSeries.X_subst]
    calc PowerSeries.order (PowerSeries.subst φ f : PowerSeries L)
        ≤ PowerSeries.order (PowerSeries.subst ψ (PowerSeries.subst φ f : PowerSeries L) : PowerSeries L) :=
          PowerSeries.le_order_subst_left' (f := ψ) (φ := (PowerSeries.subst φ f : PowerSeries L)) hψ0
      _ = f.order := by rw [hback]
  · exact PowerSeries.le_order_subst_left' (f := φ) (φ := f) h0

lemma shiftK_eq_eval₂ (P : L[X]) (c : L) :
    Risch.G5.shiftK P c = P.eval₂ PowerSeries.C (PowerSeries.X + PowerSeries.C c) := by
  rw [Risch.G5.shiftK, Polynomial.comp, ← Polynomial.coe_eval₂RingHom,
    show ((Polynomial.eval₂RingHom Polynomial.C (X + Polynomial.C c) P : L[X]) : PowerSeries L) =
      Polynomial.coeToPowerSeries.ringHom (Polynomial.eval₂RingHom Polynomial.C (X + Polynomial.C c) P) from rfl,
    Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  · ext a; simp
  · simp

lemma subst_shiftK (φ : PowerSeries L) (h0 : PowerSeries.constantCoeff φ = 0) (P : L[X]) (c : L) :
    (PowerSeries.subst φ (Risch.G5.shiftK P c) : PowerSeries L) = P.eval₂ PowerSeries.C (φ + PowerSeries.C c) := by
  rw [shiftK_eq_eval₂, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  show (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun a => ?_
    exact (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)).commutes a
  · rw [map_add]
    show (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) PowerSeries.X +
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) (PowerSeries.C c) = _
    have hc : (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)) (PowerSeries.C c) =
        PowerSeries.C c := (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0)).commutes c
    rw [hc, PowerSeries.coe_substAlgHom, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]

end Subst

section Identity2

variable {L : Type} [Field L]

lemma ofENat_add (a b : ℕ∞) : Risch.G5.ofENat (a + b) = Risch.G5.ofENat a + Risch.G5.ofENat b := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;> simp [Risch.G5.ofENat] <;> rfl

lemma ofENat_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    Risch.G5.ofENat (∑ i ∈ s, f i) = ∑ i ∈ s, Risch.G5.ofENat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Risch.G5.ofENat]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ofENat_add, ih]

lemma order_prod' {ι : Type*} (s : Finset ι) (f : ι → PowerSeries L) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.order_mul, ih]

/-- **Identity (2).** At `(ξ, η)` with `ξ ≠ 0`, `η ≠ 0`, the `e` points `(ξ, ζⁱη)` carry, in sum, the
auxiliary curve's order of `c` at `(ξ⁻¹, ηᵉξ^{−β})`. -/
theorem ordK_aux_affine (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0) (b : Fin n → L[X]) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M)
    (ξ η : L) (hξ : ξ ≠ 0) (hη : η ≠ 0) (hP : η ^ n = F.eval ξ)
    (ζ : L) (hζ : IsPrimitiveRoot ζ (n / Nat.gcd n F.natDegree)) :
    ∑ i : Fin (n / Nat.gcd n F.natDegree),
        Risch.G5.ordK n F b (some (ξ, ζ ^ (i : ℕ) * η)) =
      Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
        (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b)
        (some (ξ⁻¹, η ^ (n / Nat.gcd n F.natDegree) * ξ⁻¹ ^ (F.natDegree / Nat.gcd n F.natDegree))) := by
  classical
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hβg : β * g = F.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hgL : (g : L) ≠ 0 := by intro h0; apply hn; rw [← heg, Nat.cast_mul, h0, mul_zero]
  -- the local variable at `ξ` and its inverse
  set x₀ : PowerSeries L := PowerSeries.X + PowerSeries.C ξ with hx₀
  have hx₀c : PowerSeries.constantCoeff x₀ = ξ := by simp [hx₀]
  set T₀ := x₀⁻¹ with hT₀
  have hT : T₀ * x₀ = 1 := PowerSeries.inv_mul_cancel x₀ (by rw [hx₀c]; exact hξ)
  have hT₀c : PowerSeries.constantCoeff T₀ = ξ⁻¹ := by
    have := congrArg PowerSeries.constantCoeff hT
    rw [map_mul, hx₀c, map_one] at this
    exact eq_inv_of_mul_eq_one_left this
  -- the branch at `(ξ, η)` and its conjugates
  obtain ⟨hY, hY0⟩ := Risch.G5.brK_spec' n hn F ξ η hη hP
  set Y := Risch.G5.brK n F ξ η with hYdef
  rw [shiftK_eq_eval₂] at hY
  have hYne : Y ≠ 0 := by intro h; rw [h, map_zero] at hY0; exact hη hY0.symm
  have hconj : ∀ i : ℕ, Risch.G5.brK n F ξ (ζ ^ i * η) = PowerSeries.C (ζ ^ i) * Y := by
    intro i
    refine Risch.G5.brK_eq n hn F ξ _ (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero (by
      intro h; rw [h, zero_mul] at heg; exact hn0 heg.symm))) hη) _ ?_ ?_
    · rw [mul_pow, hY, shiftK_eq_eval₂, ← map_pow, ← pow_mul, ← heg,
        show i * (e * g) = e * (i * g) by ring, pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul]
    · rw [map_mul, PowerSeries.constantCoeff_C, hY0]
  have hS : ∀ i : Fin e, Risch.G5.ordK n F b (some (ξ, ζ ^ (i : ℕ) * η)) =
      Risch.G5.ofENat (∑ k : Fin n, (b k).eval₂ PowerSeries.C x₀ *
        (PowerSeries.C ζ ^ (i : ℕ) * Y) ^ (k : ℕ)).order := by
    intro i
    have hne : ζ ^ (i : ℕ) * η ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero (by
      intro h; rw [h, zero_mul] at heg; exact hn0 heg.symm))) hη
    rw [Risch.G5.ordK, if_pos hne, hconj, ← map_pow]
    simp only [shiftK_eq_eval₂]
    rfl
  -- the evaluation identity
  have hζC : IsPrimitiveRoot (PowerSeries.C ζ : PowerSeries L) e :=
    hζ.map_of_injective (fun a b h => by simpa using congrArg PowerSeries.constantCoeff h)
  have hev := pn_eval n e g heg.symm hg F b (PowerSeries.C : L →+* PowerSeries L) x₀ Y _ hYne hζC hY
  have hTf := pnC_eval n e g β M F b hM (PowerSeries.C : L →+* PowerSeries L) x₀ T₀ (Y ^ e) hT
  rw [← hev] at hTf
  -- the auxiliary branch at `(ξ⁻¹, w₀)`
  set w₀ := η ^ e * ξ⁻¹ ^ β with hw₀
  have hw₀ne : w₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hη) (pow_ne_zero _ (inv_ne_zero hξ))
  letI : Invertible ξ := invertibleOfNonzero hξ
  have hrev : F.reverse.eval ξ⁻¹ * ξ ^ F.natDegree = F.eval ξ := by
    have := Polynomial.eval₂_reverse_mul_pow (RingHom.id L) ξ F
    simpa [invOf_eq_inv] using this
  have hw₀g : w₀ ^ g = F.reverse.eval ξ⁻¹ := by
    rw [hw₀, mul_pow, ← pow_mul, heg, ← pow_mul, hβg, hP, ← hrev, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hξ), mul_one]
  obtain ⟨hW, hW0⟩ := Risch.G5.brK_spec' g hgL F.reverse ξ⁻¹ w₀ hw₀ne hw₀g
  set W := Risch.G5.brK g F.reverse ξ⁻¹ w₀ with hWdef
  -- the substitution `φ = T₀ − ξ⁻¹`
  set φ := T₀ - PowerSeries.C ξ⁻¹ with hφ
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by rw [hφ, map_sub, hT₀c, PowerSeries.constantCoeff_C, sub_self]
  have hφT : φ + PowerSeries.C ξ⁻¹ = T₀ := by rw [hφ, sub_add_cancel]
  have hφ1 : IsUnit (PowerSeries.coeff 1 φ) := by
    have h1 := congrArg (PowerSeries.coeff 1) hT
    rw [hx₀, mul_add, map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_one,
      if_neg one_ne_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hT₀c] at h1
    have hc1 : PowerSeries.coeff 1 φ = PowerSeries.coeff 1 T₀ := by
      rw [hφ, map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero]
    rw [hc1]
    refine Ne.isUnit fun h0 => ?_
    rw [h0, zero_mul, add_zero] at h1
    exact inv_ne_zero hξ h1
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hφ0
  have hrevT : F.reverse.eval₂ PowerSeries.C T₀ = F.eval₂ PowerSeries.C x₀ * T₀ ^ F.natDegree := by
    letI : Invertible x₀ := ⟨T₀, hT, by rw [mul_comm]; exact hT⟩
    have := Polynomial.eval₂_reverse_mul_pow (PowerSeries.C : L →+* PowerSeries L) x₀ F
    rw [show ⅟x₀ = T₀ from rfl] at this
    rw [← this, mul_assoc, ← mul_pow, mul_comm x₀ T₀, hT, one_pow, mul_one]
  have hWφ : (PowerSeries.subst φ W : PowerSeries L) = Y ^ e * T₀ ^ β := by
    refine Risch.G5.pow_eq_pow_unique' g hgL _ _ ?_ ?_ ?_
    · rw [← PowerSeries.subst_pow hsub, hW, subst_shiftK φ hφ0, hφT, hrevT, mul_pow, ← pow_mul, heg,
        ← pow_mul, hβg, hY]
    · erw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hφ0]
      rw [hW0]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, hY0, hT₀c, hw₀]
    · erw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hφ0]
      rw [hW0]
      exact hw₀ne
  -- the auxiliary series, substituted
  set G : PowerSeries L := ∑ m : Fin g, Risch.G5.shiftK (pnC n e g β M F b m) ξ⁻¹ * W ^ (m : ℕ) with hG
  have hGφ : (PowerSeries.subst φ G : PowerSeries L) =
      T₀ ^ M * ∏ i : Fin e, ∑ k : Fin n, (b k).eval₂ PowerSeries.C x₀ *
        (PowerSeries.C ζ ^ (i : ℕ) * Y) ^ (k : ℕ) := by
    rw [← hTf, hG, ← PowerSeries.coe_substAlgHom hsub, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, PowerSeries.coe_substAlgHom, subst_shiftK φ hφ0, hφT, hWφ]
  have hord := congrArg PowerSeries.order hGφ
  rw [order_subst_eq φ hφ0 hφ1, PowerSeries.order_mul, order_prod'] at hord
  have hT₀o : (T₀ ^ M).order = 0 := by
    by_contra h0
    have := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h0
    rw [map_pow, hT₀c] at this
    exact pow_ne_zero _ (inv_ne_zero hξ) this
  rw [hT₀o, zero_add] at hord
  rw [Risch.G5.ordK, if_pos hw₀ne, Finset.sum_congr rfl fun i _ => hS i, ← ofENat_sum]
  congr 1
  rw [← hord]

end Identity2

section K1Form

variable {L : Type} [Field L]

/-- **Identity (1) for K1's producer** (any algebraically closed `L` with `n ≠ 0`). -/
theorem ordK3_inr_add_M [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0)
    (b : Fin n → L[X]) (M : ℕ)
    (hM : ∀ m : Fin (Nat.gcd n F.natDegree),
      ((pnRem n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) F b).coeff m).natDegree +
        F.natDegree / Nat.gcd n F.natDegree * m ≤ M)
    (u : L) (hu : onCurveK3 n F (.inr u)) :
    ordK3 n F b (.inr u) + ((M : ℤ) : WithTop ℤ) =
      Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
        (pnC n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M F b)
        (some (0, u)) :=
  ordInfDatum_add_M n hn F hF0 (infDatumK1 n F) (infDatumK1_spec n F hn hF0) (infDatumK1_normal n F) rfl rfl rfl
    u hu b M hM

end K1Form

end Risch.AlgC.M3
