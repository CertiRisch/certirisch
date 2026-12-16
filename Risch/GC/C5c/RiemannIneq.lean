import Risch.GC.C5c.RiemannDivOf

/-!
# ADR 0065 C5c-2, L1e: Riemann's inequality on GC/K places (§19.7 L1, `riemannC`)

On a curve accepted by C1's certificate, `ℓ(D) ≥ deg D + 1 − g` for every divisor `D`, `g = genusC δ`.

Choose `q ∈ F[x]` vanishing to order `≥ D(P)` at every finite place (a product of generators of the `P ∩ F[x]`).
Then `D₁ = D − div q` has no positive part in the affine chart, so `D₁ ≤ m·(x)_∞` for `m` large; `z ↦ z/q` embeds
`L(D₁)` in `L(D)`; `deg D₁ = deg D` (`deg div q = 0`); and L1c with L1d give
`ℓ(D₁) ≥ ℓ(m·(x)_∞) − deg(m·(x)_∞ − D₁) ≥ n·m + 1 − g − (n·m − deg D)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial UniqueFactorizationMonoid

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] {C : Curve F} [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

local notation "A" => Polynomial F

section Accept

variable {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- On an accepted curve `[FF : F(x)] = n`. -/
lemma accept_finrank (hA : AC.checkAccept C B mc Bi mci δ = true) : Module.finrank (RatFunc F) (FF C) = C.n := by
  have h := accept_checkMax hA
  simp only [checkMax, checkMaxAt, Bool.and_eq_true] at h
  have hv : C.Valid = true := h.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact K.finrank_FF C hv.2

end Accept

/-- `e_w ≥ 1`. -/
lemma eInf_pos (w : K.InfPlace C) : 0 < eInf C w := by
  have h := intValuation_t C w
  have hlt : w.1.intValuation (algebraMap A (K.OC C.atInf) X) < 1 := (w.1.intValuation_lt_one_iff_mem _).2 w.2
  rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  omega

lemma val_inv (P : K.Place C) (a : FF C) : K.Place.val C P a⁻¹ = (K.Place.val C P a)⁻¹ := by
  rcases P with v | w
  · exact map_inv₀ _ _
  · change w.1.valuation (FF C.atInf) (K.phiInf C a⁻¹) = (w.1.valuation (FF C.atInf) (K.phiInf C a))⁻¹
    rw [map_inv₀, map_inv₀]

/-! ## A polynomial vanishing along the affine part of `D` -/

/-- A generator of `v ∩ F[x]` lies in `v`. -/
lemma genUnder_mem (v : HeightOneSpectrum (K.OC C)) : algebraMap A (K.OC C) (genUnder v.asIdeal) ∈ v.asIdeal := by
  have : genUnder v.asIdeal ∈ v.asIdeal.under A := by
    rw [← span_genUnder]; exact Ideal.mem_span_singleton_self _
  exact this

lemma val_genUnder_le (v : HeightOneSpectrum (K.OC C)) :
    v.valuation (FF C) (algebraMap A (FF C) (genUnder v.asIdeal)) ≤ WithZero.exp (-1) := by
  apply le_exp_of_lt_exp_add_one
  rw [IsScalarTower.algebraMap_apply A (K.OC C) (FF C), neg_add_cancel, WithZero.exp_zero]
  exact (v.valuation_lt_one_iff_mem _).2 (genUnder_mem v)

lemma val_poly_le_one (v : HeightOneSpectrum (K.OC C)) (r : A) : v.valuation (FF C) (algebraMap A (FF C) r) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply A (K.OC C) (FF C)]
  exact v.valuation_le_one _

/-- For every `D` there is `q ≠ 0` in `F[x]` with `v(q) ≤ exp(−D(v))` at every finite place. -/
lemma exists_poly_le (D : K.Divisor C) :
    ∃ q : A, q ≠ 0 ∧ ∀ v : HeightOneSpectrum (K.OC C),
      v.valuation (FF C) (algebraMap A (FF C) q) ≤ WithZero.exp (-(D (.inl v))) := by
  classical
  let T : Finset (HeightOneSpectrum (K.OC C)) := D.support.preimage Sum.inl Sum.inl_injective.injOn
  refine ⟨∏ u ∈ T, genUnder u.asIdeal ^ (D (.inl u)).toNat, ?_, fun v => ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun u _ => pow_ne_zero _ ?_
    exact genUnder_ne_zero u.asIdeal u.ne_bot
  · rw [map_prod, map_prod]
    by_cases hv : v ∈ T
    · rw [← Finset.mul_prod_erase T _ hv]
      calc _ ≤ WithZero.exp (-(D (.inl v))) * 1 := by
            gcongr
            · rw [map_pow, map_pow]
              calc _ ≤ WithZero.exp (-1) ^ (D (.inl v)).toNat := by gcongr; exact val_genUnder_le v
                _ ≤ WithZero.exp (-(D (.inl v))) := by
                  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp]; simp only [nsmul_eq_mul]; omega
            · exact Finset.prod_le_one' fun u _ => by rw [map_pow, map_pow]; exact pow_le_one' (val_poly_le_one v _) _
        _ = _ := mul_one _
    · have hD : D (.inl v) = 0 := by
        by_contra h
        exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
      rw [hD, neg_zero, WithZero.exp_zero]
      exact Finset.prod_le_one' fun u _ => by rw [map_pow, map_pow]; exact pow_le_one' (val_poly_le_one v _) _

/-! ## The assembly -/

section Riemann

variable {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- `z ↦ z/a` embeds `L(D − div a)` in `L(D)`, so `ℓ(D − div a) ≤ ℓ(D)`. -/
lemma ell_sub_div_le (hA : AC.checkAccept C B mc Bi mci δ = true) (D : K.Divisor C) {a : FF C} (ha : a ≠ 0) :
    Module.finrank F (K.LSub C (D - divOf C a ha)) ≤ Module.finrank F (K.LSub C D) := by
  have := finiteDimensional_LSub hA D
  let f : FF C →ₗ[F] FF C := LinearMap.mulRight F a⁻¹
  have hf : Function.Injective f := fun x y h => mul_right_cancel₀ (inv_ne_zero ha) h
  have hmap : (K.LSub C (D - divOf C a ha)).map f ≤ K.LSub C D := by
    rintro _ ⟨z, hz, rfl⟩ P
    have h := hz P
    simp only [Finsupp.sub_apply] at h
    change K.Place.val C P (z * a⁻¹) ≤ _
    rw [Place.val_mul, val_inv, val_divOf ha P, ← WithZero.exp_neg, neg_neg]
    calc K.Place.val C P z * WithZero.exp (divOf C a ha P)
        ≤ WithZero.exp (D P - divOf C a ha P) * WithZero.exp (divOf C a ha P) := by gcongr
      _ = WithZero.exp (D P) := by rw [← WithZero.exp_add, sub_add_cancel]
  calc Module.finrank F (K.LSub C (D - divOf C a ha))
      = Module.finrank F ((K.LSub C (D - divOf C a ha)).map f) :=
        (Submodule.equivMapOfInjective f hf _).finrank_eq
    _ ≤ Module.finrank F (K.LSub C D) := Submodule.finrank_mono hmap

/-- **L1 (`riemannC`), Riemann's inequality.** On a curve accepted by C1's certificate,
`ℓ(D) ≥ deg D + 1 − g` for every divisor `D`. -/
theorem riemannC (hA : AC.checkAccept C B mc Bi mci δ = true) (D : K.Divisor C) :
    Divisor.deg C D + 1 - genusC δ ≤ Module.finrank F (K.LSub C D) := by
  classical
  obtain ⟨q, hq, hqv⟩ := exists_poly_le D
  have ha : algebraMap A (FF C) q ≠ 0 := algebraMap_poly_ne_zero hq
  set D₁ := D - divOf C (algebraMap A (FF C) q) ha with hD₁
  -- `D₁ ≤ m·(x)_∞`
  set M : ℕ := ∑ P ∈ D.support, (D P).toNat
  set m : ℕ := q.natDegree + M
  have hDle : ∀ P, D P ≤ M := fun P => by
    by_cases hP : P ∈ D.support
    · calc D P ≤ ((D P).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ (M : ℤ) := by
          exact_mod_cast Finset.single_le_sum (f := fun P => (D P).toNat) (fun _ _ => Nat.zero_le _) hP
    · rw [Finsupp.notMem_support_iff.1 hP]; positivity
  have hle : D₁ ≤ m • xInf C := by
    intro P
    rw [hD₁, divOf_poly hq]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply]
    rcases P with v | w
    · rw [xInf_inl, smul_zero, smul_zero, sub_zero, ofFin_inl, count_zerosq]
      have h := hqv v
      rw [IsScalarTower.algebraMap_apply A (K.OC C) (FF C), HeightOneSpectrum.valuation_of_algebraMap,
        Risch.G5.intValuation_eq_count v (algebraMap_OC_poly_ne_zero hq), WithZero.exp_le_exp] at h
      dsimp only [NFq] at *
      omega
    · rw [xInf_inr, ofFin_inr, smul_eq_mul, nsmul_eq_mul, zero_sub, sub_neg_eq_add]
      have he := eInf_pos w
      have h := hDle (.inr w)
      push_cast [m]
      nlinarith
  -- the chain
  have hfin := finiteDimensional_LSub hA D₁
  have hchain := (ell_le_of_le hle hfin).2
  have hx := ell_xInf hA m
  have hdeg : Divisor.deg C (m • xInf C - D₁) = m * C.n - Divisor.deg C D := by
    rw [deg_sub, deg_nsmul, deg_xInf, deg_sub, deg_divOf_poly hq, accept_finrank hA]
    ring
  have hsub := ell_sub_div_le hA D ha
  rw [hdeg] at hchain
  have : (Module.finrank F (K.LSub C D₁) : ℤ) ≤ Module.finrank F (K.LSub C D) := by exact_mod_cast hsub
  push_cast at hx
  linarith

end Riemann

end Risch.GC.C5c
