import Risch.AlgC.M1.ResDivAll

/-!
# ADR 0054 stage M1e: a witness's points (for M1-S19's `degW = 0`)

At a witness `w` of a checked fibre over `π` and a root `θ` of `μ_w`: `π(α_w(θ)) = 0` and
`β_w(θ)ⁿ = T(α_w(θ))` (`witness_point`), read off the expansion's constant coefficients.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Polynomial IsDedekindDomain HahnSeries

local notation "tp" => CPolynomial.toPoly

lemma ιA_eq_eval₂ {C : Curve} [Fact (Irreducible C.toPolyK)] (q : ℚ[X]) :
    algebraMap ℚ[X] (FF C) q = q.eval₂ (algebraMap ℚ (FF C)) (xF C) := by
  conv_lhs => rw [← q.eval₂_C_X]
  rw [hom_eval₂, ← xF_eq_algebraMap]
  congr 1
  exact ratHom_eq _ _

variable {Ck : Type} [Field Ck] [CharZero Ck]

/-- `witness_point` from its inputs (generalized in place, ADR 0060 S3). -/
theorem witness_point_of {C : Curve} [Fact (Irreducible C.toPolyK)] {T : PQ}
    (hT : superF C = some T) (fw : FibreW) (hfw : checkFibre C (powB C.n) fw = true)
    (i : Fin fw.places.length) (hys : 0 < (fw.places.get i).ys.length) (θ : Ck)
    (hθ : (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    (tp fw.π).eval₂ (algebraMap ℚ Ck) (evθ θ (fw.places.get i).α) = 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) ^ C.n = (tp T).eval₂ (algebraMap ℚ Ck) (evθ θ (fw.places.get i).α) := by
  classical
  set w := fw.places.get i with hwdef
  have hmax := checkC01_basis (checkC01_mcPow_of hT)
  have pc : PlaceCheck C (powB C.n) fw.π w := placeCheck_of ((checkFibre_spec hfw).1 _ (List.get_mem _ _))
  have : Fact (Irreducible (tp w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  obtain ⟨v, ε, hε, -, huniq, hbr⟩ := val_bridge_of C (powB C.n) (mcPow C) hmax fw hfw i
  have hεw : IsExpansion C w (RingEquiv.refl _) ε := hε
  set ρ : Kμ w.μ →+* Ck := AdjoinRoot.lift (algebraMap ℚ Ck) θ hθ with hρ
  have hρmk : ∀ q : PQ, ρ (AdjoinRoot.mk (tp w.μ) (tp q)) = evθ θ q := fun q => by
    rw [hρ, AdjoinRoot.lift_mk]; rfl
  have hεq : ε.comp (algebraMap ℚ (FF C)) = (HahnSeries.C (Γ := ℤ) (R := Kμ w.μ)).comp (algebraMap ℚ (Kμ w.μ)) :=
    ratHom_eq _ _
  -- `x`'s constant coefficient and order
  have hx0 : (0 : WithTop ℤ) ≤ (ε (xF C)).orderTop := by
    rw [xF_eq_algebraMap]; exact orderTop_nonneg hεw (algebraMap ℚ[X] (OC C) X)
  have he : w.e ≠ 0 := by have := pc.e_pos; omega
  have hxc : (ε (xF C)).coeff 0 = AdjoinRoot.mk (tp w.μ) (tp w.α) := by
    rw [hεw.1]
    simp [PlaceW.xSeries]
    rw [HahnSeries.coeff_single_of_ne (by exact_mod_cast he.symm)]
  -- `q(x)`'s constant coefficient
  have hq : ∀ q : ℚ[X], (0 : WithTop ℤ) ≤ (ε (algebraMap ℚ[X] (FF C) q)).orderTop ∧
      ρ ((ε (algebraMap ℚ[X] (FF C) q)).coeff 0) = q.eval₂ (algebraMap ℚ Ck) (evθ θ w.α) := by
    intro q
    have h := coeff_zero_eval₂ (algebraMap ℚ (Kμ w.μ)) (ε (xF C)) hx0 q
    rw [← hεq, ← hom_eval₂, ← ιA_eq_eval₂] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, hxc, hom_eval₂, hρmk]
    congr 1
    exact ratHom_eq _ _
  constructor
  · -- `π ∈ v`, so `ε(π)` has positive order
    have hmem := pi_mem_of_placeIs ((checkFibre_spec hfw).1 _ (List.get_mem _ _)) ((huniq v).2 rfl)
    have hlt := (v.valuation_lt_one_iff_mem (K := FF C) _).2 hmem
    have hle : Place.val C (.inl v) (algebraMap ℚ[X] (FF C) (tp fw.π)) ≤ WithZero.exp (-1) :=
      le_exp_neg_one_of_lt_one hlt
    have h1 := (hbr _ (-1)).1 hle
    rw [neg_neg] at h1
    rw [← (hq (tp fw.π)).2, HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by norm_num) h1), map_zero]
  · -- `yⁿ = T(x)`
    have hyc : (ε (yF C) ^ C.n).coeff 0 = (ε (yF C)).coeff 0 ^ C.n := by
      have h := (coeff_zero_eval₂ (RingHom.id (Kμ w.μ)) (ε (yF C)) (orderTop_nonneg hεw (yOC C))
        ((X : (Kμ w.μ)[X]) ^ C.n)).2
      rwa [eval₂_X_pow, eval₂_X_pow] at h
    have hyc0 : (ε (yF C)).coeff 0 = AdjoinRoot.mk (tp w.μ) (tp (lget w.ys 0)) := by
      have := hεw.2.1 0 hys; simpa using this
    have hpow : ε (yF C) ^ C.n = ε (algebraMap ℚ[X] (FF C) (tp T)) := by
      rw [← map_pow, show yF C = (yOC C).1 from rfl, ← yF_pow_n hT]
      rfl
    rw [← hρmk, ← hyc0, ← map_pow, ← hyc, hpow, (hq (tp T)).2]

theorem witness_point {C : Curve} [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) {T : PQ}
    (hT : superF C = some T) (fw : FibreW) (hfw : checkFibre C (powB C.n) fw = true)
    (i : Fin fw.places.length) (hys : 0 < (fw.places.get i).ys.length) (θ : Ck)
    (hθ : (tp (fw.places.get i).μ).eval₂ (algebraMap ℚ Ck) θ = 0) :
    (tp fw.π).eval₂ (algebraMap ℚ Ck) (evθ θ (fw.places.get i).α) = 0 ∧
      evθ θ (lget (fw.places.get i).ys 0) ^ C.n = (tp T).eval₂ (algebraMap ℚ Ck) (evθ θ (fw.places.get i).α) := by
  exact witness_point_of hT fw hfw i hys θ hθ

end Risch.AlgC.M1
