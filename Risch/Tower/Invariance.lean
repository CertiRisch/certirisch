import Risch.Monomial.AnyConstants
import Risch.Tower.Uniqueness

/-!
# Invariance of elementary integrability under differential isomorphisms (ADR 0005, I-4)

The lemma that carries negative claims from the model `MO C n` to every realization
(`Realization.equivModel`): `HasElementaryIntegralAnyConstants` is invariant under a differential
ring isomorphism when the constants are algebraically closed (`hasElementaryIntegralAnyConstants_congr`,
through H7/H8); `transfer_negative` applies it to a regular tower. Designed and reviewed in
P7.5 (`notes/reviews/2026-11-01-p75.md`, L-2).
-/

namespace Risch

open scoped Differential

universe u

/-- A ring isomorphism compatible with the derivations carries constants to constants. -/
theorem constantsAlgClosed_of_equiv {F F' : Type u} [Field F] [Differential F] [Field F']
    [Differential F'] (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′) (hC : ConstantsAlgClosed F) :
    ConstantsAlgClosed F' := by
  have : IsAlgClosed (Constants F) := hC
  have hmem : ∀ c : Constants F, e c ∈ Constants F' := fun c => by
    rw [mem_constants_iff, ← he, show (c : F)′ = 0 from c.2, map_zero]
  let φ : Constants F ≃+* Constants F' :=
    { toFun := fun c => ⟨e c, hmem c⟩
      invFun := fun c => ⟨e.symm c, by
        rw [mem_constants_iff]
        apply e.injective
        rw [he, RingEquiv.apply_symm_apply, map_zero]; exact c.2⟩
      left_inv := fun c => Subtype.ext (e.symm_apply_apply c)
      right_inv := fun c => Subtype.ext (e.apply_symm_apply c)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  exact IsAlgClosed.of_ringEquiv _ _ φ

/-- A Liouville form is carried along a ring isomorphism compatible with the derivations. -/
theorem liouvilleForm_map {F F' : Type*} [Field F] [Differential F] [Field F'] [Differential F']
    (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′) {f : F}
    (h : ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F') (_ : ∀ i, (c i)′ = 0) (u : ι → F') (v : F'),
      e f = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := h
  refine ⟨ι, inferInstance, fun i => e (c i), fun i => by rw [← he, hc i, map_zero],
    fun i => e (u i), e v, ?_⟩
  simp only [map_add, map_sum, map_mul, Differential.logDeriv, map_div₀, he]

/-- **I-4** (review P2–P3; ADR 0005 P7.5/P8): `HasElementaryIntegralAnyConstants` is invariant
under a ring isomorphism compatible with the derivations, when the constants are algebraically
closed (the case of the model `MO C n` and of every realization over an algebraically closed
`C`). Through Phase 2's H7/H8: both sides are equivalent to a Liouville form. -/
theorem hasElementaryIntegralAnyConstants_congr {F F' : Type u} [Field F] [CharZero F]
    [Differential F] [Field F'] [Differential F'] (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′)
    (hC : ConstantsAlgClosed F) (f : F) :
    HasElementaryIntegralAnyConstants F f ↔ HasElementaryIntegralAnyConstants F' (e f) := by
  have : CharZero F' := ⟨fun a b h => Nat.cast_injective (R := F) (by
    simpa only [map_natCast] using congrArg e.symm h)⟩
  have hC' := constantsAlgClosed_of_equiv e he hC
  have he' : ∀ x, e.symm (x′) = (e.symm x)′ := fun x => by
    apply e.injective; rw [he, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  constructor
  · intro h
    exact (hasElementaryIntegral_of_liouville
      (liouvilleForm_map e he (liouville_anyConstants hC h))).anyConstants
  · intro h
    have := (hasElementaryIntegral_of_liouville
      (liouvilleForm_map e.symm he' (liouville_anyConstants hC' h))).anyConstants
    rwa [RingEquiv.symm_apply_apply] at this

/-- **L-2 (glue).** On a regular tower over an algebraically closed `C`, the model's constants
(`MD C T`) are algebraically closed: they are `algC C n (C)` (`MO_constants`, `MD_algC`). -/
theorem constantsAlgClosed_MO {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ConstantsAlgClosed (MO C n) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have hmem : ∀ c : C, algebraMap C (MO C n) c ∈ Constants (MO C n) := fun c => by
    rw [mem_constants_iff]; exact MD_algC C T c
  let φ : C →+* Constants (MO C n) :=
    (algebraMap C (MO C n)).codRestrict (Constants (MO C n)) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C (MO C n)).injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨c, hc⟩ := MO_constants C T hreg y.1 y.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Constants (MO C n)) (RingEquiv.ofBijective φ hbij)

/-- **Negative transfer** (the reviewer's `transfer_negative`, now with the glue lemma and no
extra hypothesis): a model-form non-elementarity holds in every realization. -/
theorem transfer_negative {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {C L : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) (f : Lvl n)
    (hmodel : letI : Differential (MO C n) := ⟨MD C T⟩;
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  intro hL
  apply hmodel
  have key := hasElementaryIntegralAnyConstants_congr (ρ.equivModel hreg).toRingEquiv
    (fun y => ρ.equivModel_MD hreg y) (constantsAlgClosed_MO hreg C) (emb C n f)
  rw [key]
  change HasElementaryIntegralAnyConstants L (ρ.equivModel hreg (emb C n f))
  rwa [ρ.equivModel_emb hreg]

end Risch
