import Risch.AlgC.M2.RB.Answer
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Risch.NumField.Embed

/-!
# ADR 0058 part B, stage B2: the averaging maps `π_ρ`

Signed off with part B v3 (2026-11-30): Appendix A, B.4's `avgOver` (M2-D8, verbatim) and its texts,
here with their proofs:
* `avg_eq_trace`: the average of `v`'s conjugates over a field `F` is `Tr_{M/F}(v)/[M : F]` for any
  finite `M ∋ v` (Mathlib's `trace_eq_finrank_mul_minpoly_nextCoeff` and the tower law);
* M2-S8a `avgOver_add`, `avgOver_smul` (ℚ-linearity on algebraic elements, through a common `M`);
* L-5's `avgOver_rat`, `avgOver_self`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open Polynomial Module IntermediateField

/-- The average of `v`'s conjugates over `F` is the trace from any finite `M ∋ v`, divided by
`[M : F]`. -/
theorem avg_eq_trace {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero F]
    (M : IntermediateField F E) [FiniteDimensional F M] (v : E) (hv : v ∈ M) :
    algebraMap F E (-(minpoly F v).nextCoeff) / ((minpoly F v).natDegree : E) =
      algebraMap F E (Algebra.trace F M ⟨v, hv⟩) / (finrank F M : E) := by
  set x : M := ⟨v, hv⟩
  have hmin : minpoly F x = minpoly F v :=
    (minpoly.algebraMap_eq (algebraMap M E).injective x).symm
  have hint : IsIntegral F x := .of_finite F x
  have htr := trace_eq_finrank_mul_minpoly_nextCoeff (K := F) (L := M) x
  have hfr : finrank F M = finrank F F⟮x⟯ * finrank F⟮x⟯ M := (finrank_mul_finrank F F⟮x⟯ M).symm
  rw [adjoin.finrank hint, hmin] at hfr
  rw [hmin] at htr
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h1 : (finrank F⟮x⟯ M : E) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h2 : ((minpoly F v).natDegree : E) ≠ 0 := by
    rw [← hmin]; exact Nat.cast_ne_zero.2 (minpoly.natDegree_pos hint).ne'
  rw [htr, hfr, map_mul, map_natCast, Nat.cast_mul]
  field_simp

section Span

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- **M2-D8 (v1 text). The averaging map `π_ρ`** (semantic). -/
noncomputable def avgOver (ρ v : Ck) : Ck :=
  (-((minpoly (IntermediateField.adjoin ℚ {ρ}) v).nextCoeff : Ck)) /
    ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree : Ck)

/-- `π_ρ` through a finite `M ∋ v` over `ℚ(ρ)`. -/
lemma avgOver_eq_trace (ρ v : Ck) (M : IntermediateField (IntermediateField.adjoin ℚ {ρ}) Ck)
    [FiniteDimensional (IntermediateField.adjoin ℚ {ρ}) M] (hv : v ∈ M) :
    avgOver ρ v = algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck
      (Algebra.trace (IntermediateField.adjoin ℚ {ρ}) M ⟨v, hv⟩) / (finrank (IntermediateField.adjoin ℚ {ρ}) M : Ck) := by
  rw [← avg_eq_trace M v hv, avgOver, map_neg]
  rfl

/-- `v` algebraic over ℚ is integral over `ℚ(ρ)`. -/
lemma isIntegral_over_adjoin (ρ v : Ck) (hv : IsAlgebraic ℚ v) :
    IsIntegral (IntermediateField.adjoin ℚ {ρ}) v :=
  (hv.isIntegral).tower_top

/-- **M2-S8a (new; H-2 item 6: `π_ρ` is ℚ-linear on algebraic elements).** For `ρ` algebraic,
`π_ρ(v) = Tr_{M/ℚ(ρ)}(v)/[M : ℚ(ρ)]` for any finite `M ⊇ ℚ(ρ, v)`, so additive and ℚ-homogeneous. -/
theorem avgOver_add (ρ v w : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v)
    (hw : IsAlgebraic ℚ w) : avgOver ρ (v + w) = avgOver ρ v + avgOver ρ w := by
  set K := IntermediateField.adjoin ℚ {ρ}
  set M : IntermediateField K Ck := IntermediateField.adjoin K {v, w}
  have : FiniteDimensional K M := finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    · exact isIntegral_over_adjoin ρ x hv
    · exact isIntegral_over_adjoin ρ x hw)
  have hvM : v ∈ M := subset_adjoin K _ (by simp)
  have hwM : w ∈ M := subset_adjoin K _ (by simp)
  rw [avgOver_eq_trace ρ v M hvM, avgOver_eq_trace ρ w M hwM,
    avgOver_eq_trace ρ (v + w) M (M.add_mem hvM hwM), ← add_div, ← map_add, ← map_add]
  rfl

theorem avgOver_smul (ρ v : Ck) (q : ℚ) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) :
    avgOver ρ ((q : Ck) * v) = (q : Ck) * avgOver ρ v := by
  set K := IntermediateField.adjoin ℚ {ρ}
  set M : IntermediateField K Ck := IntermediateField.adjoin K {v}
  have : FiniteDimensional K M := finiteDimensional_adjoin (by
    rintro x rfl; exact isIntegral_over_adjoin ρ x hv)
  have hvM : v ∈ M := subset_adjoin K _ (by simp)
  have hqv : (q : Ck) * v ∈ M := M.mul_mem (M.algebraMap_mem (q : K)) hvM
  rw [avgOver_eq_trace ρ v M hvM, avgOver_eq_trace ρ _ M hqv, mul_div_assoc']
  congr 1
  have : (⟨(q : Ck) * v, hqv⟩ : M) = (q : K) • (⟨v, hvM⟩ : M) := by
    ext; simp [Algebra.smul_def]
  rw [this, LinearMap.map_smul, smul_eq_mul, map_mul, map_ratCast]

/-- **L-5 (new; sanity): `π_ρ` fixes `ℚ(ρ)`** (in particular `π_{√2}(−√2) = −√2`). -/
theorem avgOver_self (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : v ∈ IntermediateField.adjoin ℚ {ρ}) :
    avgOver ρ v = v := by
  have h : v = algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck ⟨v, hv⟩ := rfl
  rw [avgOver, h, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck).injective,
    nextCoeff_X_sub_C, natDegree_X_sub_C]
  simp

/-- **L-5 (new; sanity): `π_ρ` fixes rationals.** -/
theorem avgOver_rat (ρ : Ck) (r : ℚ) : avgOver ρ (r : Ck) = r := by
  have h : (r : Ck) = algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck (r : IntermediateField.adjoin ℚ {ρ}) := by
    simp
  rw [avgOver, h, minpoly.eq_X_sub_C_of_algebraMap_inj _ (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck).injective,
    nextCoeff_X_sub_C, natDegree_X_sub_C]
  simp

/-- No rational squares to `2`. -/
lemma rat_sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := fun hb => irrational_sqrt_two ⟨|b|, by
  have h : ((b : ℝ)) ^ 2 = 2 := by exact_mod_cast hb
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h]⟩

/-- **L-5 (new; sanity, not the identity): `π_0(√2) = 0`** (the average of `±√2` over ℚ). -/
theorem avgOver_zero_sqrt2 (s : Ck) (hs : s ^ 2 = 2) : avgOver 0 s = 0 := by
  set K := IntermediateField.adjoin ℚ {(0 : Ck)}
  have hmem : ∀ a : K, ∃ q : ℚ, (a : Ck) = q := fun a => by
    have h : (a : Ck) ∈ (⊥ : IntermediateField ℚ Ck) := adjoin_zero (F := ℚ) (E := Ck) ▸ a.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 h
    exact ⟨q, by rw [← hq]; simp⟩
  have h2K : ((2 : K) : Ck) = 2 := map_ofNat (algebraMap K Ck) 2
  have hdeg : (X ^ 2 - C (2 : K)).natDegree = 2 := natDegree_X_pow_sub_C
  have hirr : Irreducible (X ^ 2 - C (2 : K)) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun a ha => ?_
    obtain ⟨q, hq⟩ := hmem a
    have h2 : (a : Ck) ^ 2 = 2 := by
      have := congrArg (fun z : K => (z : Ck)) (sub_eq_zero.1 (by simpa using ha))
      simpa [h2K] using this
    rw [hq] at h2
    exact rat_sq_ne_two q (by exact_mod_cast h2)
  have hm : minpoly K s = X ^ 2 - C 2 := (minpoly.eq_of_irreducible_of_monic hirr
    (by simp [hs, h2K]) (monic_X_pow_sub_C _ two_ne_zero)).symm
  rw [avgOver, hm, nextCoeff, hdeg]
  simp [coeff_X_pow]

/-- A field automorphism carries `ℚ(ρ)` into `ℚ(σρ)`. -/
lemma map_mem_adjoin (σ : Ck ≃+* Ck) (ρ a : Ck) (ha : a ∈ IntermediateField.adjoin ℚ {ρ}) :
    σ a ∈ IntermediateField.adjoin ℚ {σ ρ} := by
  have h := IntermediateField.adjoin_map (F := ℚ) {ρ} (RingEquiv.toRatAlgEquiv σ).toAlgHom
  rw [Set.image_singleton] at h
  rw [← show (RingEquiv.toRatAlgEquiv σ).toAlgHom ρ = σ ρ from rfl, ← h]
  exact (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩

/-- `σ` restricted: `ℚ(ρ) → ℚ(σρ)`. -/
noncomputable def adjMap (σ : Ck ≃+* Ck) (ρ : Ck) :
    IntermediateField.adjoin ℚ {ρ} →+* IntermediateField.adjoin ℚ {σ ρ} :=
  (σ.toRingHom.comp (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck)).codRestrict
    (IntermediateField.adjoin ℚ {σ ρ}) fun a => map_mem_adjoin σ ρ a a.2

lemma adjMap_coe (σ : Ck ≃+* Ck) (ρ : Ck) (a : IntermediateField.adjoin ℚ {ρ}) :
    ((adjMap σ ρ a : IntermediateField.adjoin ℚ {σ ρ}) : Ck) = σ a := rfl

/-- `σ v` is a root of `σ` of `v`'s minimal polynomial over `ℚ(ρ)`. -/
lemma aeval_map_adjMap (σ : Ck ≃+* Ck) (ρ v : Ck) :
    aeval (σ v) ((minpoly (IntermediateField.adjoin ℚ {ρ}) v).map (adjMap σ ρ)) = 0 := by
  rw [aeval_def, eval₂_map]
  have hc : (algebraMap (IntermediateField.adjoin ℚ {σ ρ}) Ck).comp (adjMap σ ρ) =
      σ.toRingHom.comp (algebraMap (IntermediateField.adjoin ℚ {ρ}) Ck) := RingHom.ext fun a => rfl
  rw [hc, ← show σ.toRingHom (σ.symm (σ v)) = σ v by simp]
  rw [σ.symm_apply_apply, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- The degree bound: `σ v`'s minimal polynomial over `ℚ(σρ)` is no longer than `v`'s over `ℚ(ρ)`. -/
lemma natDegree_minpoly_map_le (σ : Ck ≃+* Ck) (ρ v : Ck) (hv : IsAlgebraic ℚ v) :
    (minpoly (IntermediateField.adjoin ℚ {σ ρ}) (σ v)).natDegree ≤
      (minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree := by
  have hm := minpoly.monic (isIntegral_over_adjoin ρ v hv)
  have hne : (minpoly (IntermediateField.adjoin ℚ {ρ}) v).map (adjMap σ ρ) ≠ 0 :=
    (hm.map _).ne_zero
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (IntermediateField.adjoin ℚ {σ ρ}) (σ v) hne (aeval_map_adjMap σ ρ v))
  rwa [natDegree_map_eq_of_injective (adjMap σ ρ).injective] at this

lemma natDegree_minpoly_map_le' (σ : Ck ≃+* Ck) (ρ ρ' v v' : Ck) (hv : IsAlgebraic ℚ v)
    (hρ : σ ρ = ρ') (hv' : σ v = v') :
    (minpoly (IntermediateField.adjoin ℚ {ρ'}) v').natDegree ≤
      (minpoly (IntermediateField.adjoin ℚ {ρ}) v).natDegree := by
  subst hρ hv'; exact natDegree_minpoly_map_le σ ρ v hv

/-- **M2-S8b (new; H-2 item 6: equivariance `π_{σρ} ∘ σ = σ ∘ π_ρ`).** For a field automorphism
`σ` of `Ck` (it fixes ℚ), the minimal polynomial of `σ v` over `ℚ(σ ρ)` is `σ` of `v`'s over
`ℚ(ρ)`. -/
theorem avgOver_map (σ : Ck ≃+* Ck) (ρ v : Ck) (hρ : IsAlgebraic ℚ ρ) (hv : IsAlgebraic ℚ v) :
    avgOver (σ ρ) (σ v) = σ (avgOver ρ v) := by
  set p := minpoly (IntermediateField.adjoin ℚ {ρ}) v
  set q := p.map (adjMap σ ρ)
  have hpm : p.Monic := minpoly.monic (isIntegral_over_adjoin ρ v hv)
  have hσv : IsAlgebraic ℚ (σ v) :=
    (hv.isIntegral.map (RingEquiv.toRatAlgEquiv σ).toAlgHom).isAlgebraic
  have hle₁ := natDegree_minpoly_map_le σ ρ v hv
  have hle₂ := natDegree_minpoly_map_le' σ.symm (σ ρ) ρ (σ v) v hσv (by simp) (by simp)
  have hq : minpoly (IntermediateField.adjoin ℚ {σ ρ}) (σ v) = q := by
    refine (eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (isIntegral_over_adjoin (σ ρ) (σ v) hσv)) (hpm.map _)
      (minpoly.dvd _ _ (aeval_map_adjMap σ ρ v)) ?_).symm
    rw [natDegree_map_eq_of_injective (adjMap σ ρ).injective]; exact hle₂
  rw [avgOver, avgOver, hq, nextCoeff_map (adjMap σ ρ).injective,
    natDegree_map_eq_of_injective (adjMap σ ρ).injective, adjMap_coe, map_div₀, map_neg, map_natCast]

/-- `π_ρ(v) ∈ ℚ(ρ)`. -/
lemma avgOver_mem_adjoin (ρ v : Ck) : avgOver ρ v ∈ IntermediateField.adjoin ℚ {ρ} :=
  (IntermediateField.adjoin ℚ {ρ}).div_mem (neg_mem (Subtype.mem _))
    (IntermediateField.natCast_mem _ _)

/-- **M2-S10a (v1 text).** `π_ρ` lands in `ℚ(ρ)`. -/
theorem avgOver_mem (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    (τ : Risch.NumField.NF P →+* Ck) (v : Ck) (hv : IsAlgebraic ℚ v) :
    ∃ a : Risch.NumField.NF P, τ a = avgOver (τ Risch.NumField.NF.gen) v := by
  set ρ := τ Risch.NumField.NF.gen
  have hgen : IsIntegral ℚ (Risch.NumField.NF.gen : Risch.NumField.NF P) := .of_finite ℚ _
  have hρ : IsAlgebraic ℚ ρ := (hgen.map (RingHom.toRatAlgHom τ)).isAlgebraic
  have hmem := avgOver_mem_adjoin ρ v
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hρ,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  refine ⟨Risch.NumField.NF.algEquivAdjoinRoot (AdjoinRoot.mk P.poly p), ?_⟩
  rw [← hp]
  set f : AdjoinRoot P.poly →+* Ck := τ.comp (Risch.NumField.NF.algEquivAdjoinRoot (P := P)).toRingHom
  have hroot : f (AdjoinRoot.root P.poly) = ρ := by
    show τ ((Risch.NumField.NF.equivAdjoinRoot P).symm (AdjoinRoot.root P.poly)) = ρ
    rw [← Risch.NumField.equivAdjoinRoot_gen, RingEquiv.symm_apply_apply]
  have hmk : f.comp (AdjoinRoot.mk P.poly) = (aeval ρ).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · rw [RingHom.comp_apply, AdjoinRoot.mk_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        eq_ratCast (algebraMap ℚ Ck)]
      exact (congrArg f (eq_ratCast (AdjoinRoot.of P.poly) q)).trans (map_ratCast f q)
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, hroot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X]
  exact congrArg (· p) hmk

end Span

end Risch.AlgC.M2
