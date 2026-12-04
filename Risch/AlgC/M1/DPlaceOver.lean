import Risch.AlgC.M1.EmbR

/-!
# ADR 0054 stage M1e: **M1-S18** `dplace_over` (amendment C's statement)

A `DPlace` `p` of a realization that sees `FF C` (some `a ≠ 0` has nonzero order) lies over a
place of `FF C`: the order `a ↦ ord(p.φ (embR R a))` is a valuation of `FF C` (`ordVal`),
trivial on `ℚ`. If `ord x ≥ 0` it is at most `1` on `ℚ[x]`, so `exists_place_of_val` gives a finite
place; otherwise its transport through `phiInf` is at most `1` on `ℚ[1/x]` and gives an infinite
place (`1/x` lies in its prime).
-/


namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain
open scoped Differential

open Classical in
/-- The order valuation of a ring hom into `Ck⸨t⸩`: `a ↦ exp (−ord ψ(a))`. -/
noncomputable def ordVal {K Ck : Type*} [Field K] [Field Ck] (ψ : K →+* LaurentSeries Ck) :
    Valuation K (WithZero (Multiplicative ℤ)) where
  toFun a := if ψ a = 0 then 0 else WithZero.exp (-(ψ a).order)
  map_zero' := by simp
  map_one' := by simp [HahnSeries.order_one]
  map_mul' a b := by
    by_cases ha : ψ a = 0
    · simp [ha]
    by_cases hb : ψ b = 0
    · simp [hb]
    have hab : ψ (a * b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
    simp only [map_mul, mul_eq_zero, ha, hb, or_self, ite_false, HahnSeries.order_mul ha hb, neg_add,
      WithZero.exp_add]
  map_add_le_max' a b := by
    by_cases hab : ψ (a + b) = 0
    · simp [hab]
    by_cases ha : ψ a = 0
    · have : ψ (a + b) = ψ b := by rw [map_add, ha, zero_add]
      simp [this, ha]
    by_cases hb : ψ b = 0
    · have : ψ (a + b) = ψ a := by rw [map_add, hb, add_zero]
      simp [this, hb]
    simp only [hab, ha, hb, ite_false]
    have hmin := HahnSeries.min_order_le_order_add (x := ψ a) (y := ψ b) (by rw [← map_add ψ]; exact hab)
    rw [← map_add ψ] at hmin
    rcases le_total (ψ a).order (ψ b).order with h | h
    · rw [min_eq_left h] at hmin
      exact le_max_of_le_left (WithZero.exp_le_exp.2 (by omega))
    · rw [min_eq_right h] at hmin
      exact le_max_of_le_right (WithZero.exp_le_exp.2 (by omega))

lemma ordVal_apply {K Ck : Type*} [Field K] [Field Ck] (ψ : K →+* LaurentSeries Ck) {a : K} (ha : a ≠ 0) :
    ordVal ψ a = WithZero.exp (-(ψ a).order) := by
  have : ψ a ≠ 0 := (map_ne_zero ψ).2 ha
  simp [ordVal, this]

section
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L] [Fact (Irreducible inp.C.toPolyK)]

/-- Rationals have order `0`. -/
lemma ordVal_ratCast (R : AlgReal inp Ck L) (p : DPlace Ck L) (c : ℚ) (hc : c ≠ 0) :
    ordVal (p.φ.comp (embR R)) (c : FF inp.C) = 1 := by
  have hc' : (c : FF inp.C) ≠ 0 := fun h => hc (by
    have := congrArg (embR R) h; rw [map_ratCast, map_zero] at this; exact_mod_cast this)
  rw [ordVal_apply _ hc', RingHom.comp_apply, map_ratCast,
    show ((c : L)) = algebraMap Ck L (c : Ck) by rw [map_ratCast], p.φ_C, HahnSeries.order_C, neg_zero,
    WithZero.exp_zero]

/-- `V ≤ 1` on `ℚ[X]` when `V(X) ≤ 1` and `V = 1` on nonzero rationals. -/
lemma val_poly_le_one' {D : Curve} [Fact (Irreducible D.toPolyK)] (V : Valuation (FF D) (WithZero (Multiplicative ℤ)))
    (hc : ∀ c : ℚ, V (algebraMap ℚ[X] (FF D) (Polynomial.C c)) ≤ 1)
    (hX : V (algebraMap ℚ[X] (FF D) X) ≤ 1) (q : ℚ[X]) : V (algebraMap ℚ[X] (FF D) q) ≤ 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (V.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
    calc V (algebraMap ℚ[X] (FF D) (Polynomial.C c)) * V (algebraMap ℚ[X] (FF D) X) ^ n ≤ 1 * 1 :=
          mul_le_mul' (hc c) (pow_le_one₀ zero_le hX)
      _ = 1 := one_mul 1

lemma algebraMap_C_eq_ratCast {D : Curve} [Fact (Irreducible D.toPolyK)] (c : ℚ) : algebraMap ℚ[X] (FF D) (Polynomial.C c) = (c : FF D) := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, eq_ratCast]

end

/-- `p` lies over `P` with index `k`: orders scale by `k` (Place.val is `exp(−ord)`). -/
def DOver {inp : AlgInput} {Ck L : Type} [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (P : Place inp.C) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (embR R a)).order = (k : ℤ) * j

/-- `dplace_over` from its inputs (generalized in place, ADR 0060 S3). -/
theorem dplace_over_of {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0) :
    ∃ (P : Place inp.C) (k : ℕ), DOver R p P k := by
  classical
  set V := ordVal (p.φ.comp (embR R)) with hV
  have hnt : ∃ a : FF inp.C, a ≠ 0 ∧ V a ≠ 1 := by
    obtain ⟨a, ha0, ha⟩ := hp
    refine ⟨a, ha0, ?_⟩
    rw [hV, ordVal_apply _ ha0, RingHom.comp_apply, ne_eq, ← WithZero.exp_zero, WithZero.exp_inj]
    omega
  have hc : ∀ c : ℚ, V (algebraMap ℚ[X] (FF inp.C) (Polynomial.C c)) ≤ 1 := fun c => by
    by_cases hc0 : c = 0
    · rw [hc0, Polynomial.C_0, map_zero, map_zero]; exact zero_le
    · rw [algebraMap_C_eq_ratCast, hV, ordVal_ratCast R p c hc0]
  -- the conclusion from `V = v^k`
  have hfin : ∀ (P : Place inp.C) (k : ℕ), 1 ≤ k → (∀ a, V a = (Place.val inp.C P a) ^ k) → DOver R p P k := by
    intro P k hk hVP
    refine ⟨hk, fun a j ha hval => ?_⟩
    have h1 := hVP a
    rw [hval, hV, ordVal_apply _ ha, RingHom.comp_apply, ← WithZero.exp_nsmul, WithZero.exp_inj] at h1
    simp only [nsmul_eq_mul] at h1
    linarith
  by_cases hX : V (xF inp.C) ≤ 1
  · -- a finite place
    obtain ⟨P, k, hk, hVP, -⟩ := exists_place_of_val V
      (val_poly_le_one' V hc (by rwa [← xF_eq_algebraMap])) hnt
    exact ⟨.inl P, k, hfin _ k hk hVP⟩
  · -- the place at infinity
    push Not at hX
    have hx0 : xF inp.C ≠ 0 := by
      intro h0; rw [h0, map_zero] at hX; exact absurd hX (not_lt.2 zero_le)
    set V' := V.comap (phiInf inp.C).symm.toRingHom with hV'
    have hV'a : ∀ a, V' (phiInf inp.C a) = V a := fun a => by
      simp [hV', Valuation.comap_apply]
    have hXinf : (phiInf inp.C).symm (algebraMap ℚ[X] (FF inp.C.atInf) X) = (xF inp.C)⁻¹ := by
      rw [← xF_eq_algebraMap (C := inp.C.atInf), RingEquiv.symm_apply_eq, map_inv₀, phiInf_xF, inv_inv]
    have hV'X : V' (algebraMap ℚ[X] (FF inp.C.atInf) X) < 1 := by
      simp only [hV', Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hXinf, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hX
    have hc' : ∀ c : ℚ, V' (algebraMap ℚ[X] (FF inp.C.atInf) (Polynomial.C c)) ≤ 1 := fun c => by
      simp only [hV', Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, algebraMap_C_eq_ratCast,
        map_ratCast]
      rw [← algebraMap_C_eq_ratCast]; exact hc c
    have hnt' : ∃ a : FF inp.C.atInf, a ≠ 0 ∧ V' a ≠ 1 := by
      obtain ⟨a, ha0, ha⟩ := hnt
      exact ⟨phiInf inp.C a, by simpa using ha0, by rwa [hV'a]⟩
    obtain ⟨P', k, hk, hVP, hmem⟩ := exists_place_of_val V' (val_poly_le_one' V' hc' hV'X.le) hnt'
    have hX' : algebraMap ℚ[X] (OC inp.C.atInf) X ∈ P'.asIdeal := hmem _ hV'X
    refine ⟨.inr ⟨P', hX'⟩, k, hfin _ k hk fun a => ?_⟩
    rw [← hV'a, hVP]
    rfl

/-- **M1-S18 (bridge 2, amendment C).** A `DPlace` that sees `FF C` lies over a place of `FF C`. -/
theorem dplace_over {inp : AlgInput} (hS : superM1 inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hp : ∃ a : FF inp.C, a ≠ 0 ∧ (p.φ (embR R a)).order ≠ 0) :
    ∃ (P : Place inp.C) (k : ℕ), DOver R p P k := by
  exact dplace_over_of Ck L R p hp

end Risch.AlgC.M1
