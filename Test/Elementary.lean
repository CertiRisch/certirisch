import Risch.DifferentialAlgebra.Elementary
import Risch.Rational.Hermite

/-!
# T10 exit controls (ADR 0004): towers and H4

* (i) positive: `HasElementaryIntegral ℚ(x) (1/x)` through a genuine log step,
  `L₁ = ℚ(x)(t₁)`, with `ContainConstants ℚ(x) L₁` **proved** (H2a);
* (ii) the two-step tower `log x`, `log log x` in `L₂`, with `t₂`'s step over
  `ℚ(x)⟮t₁⟯` (this pins the `Set.Iio` indexing);
* (iii) negative: no elementary tower of `ℚ(t)`, `t′ = 1`, over `ℚ`
  (proved from the definitions), and `¬ HasElementaryIntegral ℚ 1` (via H4).
-/

namespace Risch.Elementary.Test

open Polynomial
open scoped Differential Risch

local notation "F" => RatFunc ℚ

lemma logDeriv_X : Differential.logDeriv (RatFunc.X : F) = RatFunc.X⁻¹ := by
  rw [Differential.logDeriv, deriv_X, one_div]

noncomputable def η₁ : F[X] := Polynomial.C (RatFunc.X⁻¹)
abbrev L₁ := MonomialExt F η₁
noncomputable def t₁ : L₁ := MonomialExt.t

lemma t₁_deriv : t₁′ = algebraMap F L₁ RatFunc.X⁻¹ :=
  MonomialExt.deriv_t_of_eq_C (η := η₁) rfl

/-- `ℚ(x)(log x)` has no new constants (H2a). -/
instance containConstants_L₁ : Differential.ContainConstants F L₁ where
  mem_range_of_deriv_eq_zero {y} hy := by
    have hnc : NoNewConstants F t₁ :=
      noNewConstants_of_primitive t₁ _ t₁_deriv (MonomialExt.transcendental_t _)
        (fun v hv => not_exists_deriv_eq_inv_X ⟨v, hv⟩)
    exact hnc y (by rw [t₁, MonomialExt.adjoin_t]; trivial) hy

/-- The one-step tower `ℚ(x) ⊆ ℚ(x)(log x)`. -/
noncomputable def tower₁ : ElementaryTower F L₁ where
  n := 1
  gen := ![t₁]
  elementary i := by
    fin_cases i
    refine Or.inr (Or.inl ⟨⟨algebraMap F L₁ RatFunc.X, IntermediateField.algebraMap_mem _ _⟩,
      fun h => RatFunc.X_ne_zero ((_root_.map_eq_zero_iff _
        (FaithfulSMul.algebraMap_injective F L₁)).mp (congrArg Subtype.val h)), ?_⟩)
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    rw [t₁_deriv, Differential.logDeriv_algebraMap, logDeriv_X]
  top := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, t₁, MonomialExt.adjoin_t]

/-- **(i)** `∫ 1/x` is elementary, through `log x`. -/
example : HasElementaryIntegral F RatFunc.X⁻¹ :=
  ⟨L₁, inferInstance, inferInstance, inferInstance, inferInstance, containConstants_L₁,
    ⟨tower₁⟩, t₁, t₁_deriv⟩

/-! ### (ii) the two-step tower -/

noncomputable def η₂ : L₁[X] := Polynomial.C (algebraMap F L₁ RatFunc.X⁻¹ * t₁⁻¹)
abbrev L₂ := MonomialExt L₁ η₂
noncomputable def s₁ : L₂ := algebraMap L₁ L₂ t₁
noncomputable def s₂ : L₂ := MonomialExt.t

lemma s₁_deriv : s₁′ = algebraMap F L₂ RatFunc.X⁻¹ := by
  rw [s₁, deriv_algebraMap, t₁_deriv, ← IsScalarTower.algebraMap_apply]

lemma s₁_ne_zero : s₁ ≠ 0 :=
  (_root_.map_ne_zero _).mpr (MonomialExt.transcendental_t (K := F) η₁).ne_zero

lemma s₂_deriv : s₂′ = Differential.logDeriv s₁ := by
  rw [s₂, MonomialExt.deriv_t_of_eq_C (η := η₂) rfl, Differential.logDeriv, s₁_deriv, s₁,
    div_eq_mul_inv]
  simp only [map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply]

/-- `L₂ = ℚ(x)⟮t₁, t₂⟯`. -/
lemma adjoin_s₁_s₂ : IntermediateField.adjoin F {s₁, s₂} = ⊤ := by
  set S := IntermediateField.adjoin F {s₁, s₂}
  have hL₁ : ∀ y : L₁, algebraMap L₁ L₂ y ∈ S := by
    intro y
    have hy : y ∈ IntermediateField.adjoin F {t₁} := by rw [t₁, MonomialExt.adjoin_t]; trivial
    have hmap : algebraMap L₁ L₂ y ∈ (IntermediateField.adjoin F {t₁}).map
        (IsScalarTower.toAlgHom F L₁ L₂) := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at hmap
    exact IntermediateField.adjoin.mono F _ _ (by simp [s₁]) hmap
  let C : IntermediateField L₁ L₂ := S.toSubfield.toIntermediateField hL₁
  have hle : IntermediateField.adjoin L₁ {s₂} ≤ C :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin F _ (by simp))
  rw [s₂, MonomialExt.adjoin_t] at hle
  exact eq_top_iff.mpr fun z _ => hle IntermediateField.mem_top

/-- **(ii)** the tower `log x`, `log log x`: `t₂` is a logarithm over
`ℚ(x)⟮t₁⟯` (indices `Set.Iio 1 = {0}`), not over `ℚ(x)`. -/
noncomputable def tower₂ : ElementaryTower F L₂ where
  n := 2
  gen := ![s₁, s₂]
  elementary i := by
    fin_cases i
    · refine Or.inr (Or.inl ⟨⟨algebraMap F L₂ RatFunc.X, IntermediateField.algebraMap_mem _ _⟩,
        fun h => RatFunc.X_ne_zero ((_root_.map_eq_zero_iff _
          (FaithfulSMul.algebraMap_injective F L₂)).mp (congrArg Subtype.val h)), ?_⟩)
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [s₁_deriv, Differential.logDeriv_algebraMap, logDeriv_X]
    · have hmem : s₁ ∈ IntermediateField.adjoin F (![s₁, s₂] '' Set.Iio 1) :=
        IntermediateField.subset_adjoin F _ ⟨0, by simp, rfl⟩
      refine Or.inr (Or.inl ⟨⟨s₁, hmem⟩, fun h => s₁_ne_zero (congrArg Subtype.val h), ?_⟩)
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact s₂_deriv
  top := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
    exact adjoin_s₁_s₂

example : ∃ T : ElementaryTower F L₂, ∃ h : T.n = 2, T.gen = ![s₁, s₂] ∘ Fin.cast h :=
  ⟨tower₂, rfl, rfl⟩

/-! ### (iii) negative controls -/

noncomputable def ηQ : ℚ[X] := Polynomial.C 1
abbrev Q1 := MonomialExt ℚ ηQ

lemma Q1_const {y : Q1} (hy : y′ = 0) : y ∈ (⊥ : IntermediateField ℚ Q1) :=
  IntermediateField.mem_bot.mpr (modelNoNewConstants_of_primitive (1 : ℚ)
    (fun v hv => one_ne_zero (hv.symm.trans (rat_deriv_eq_zero v))) y hy)

/-- **(iii)** `ℚ(t)` with `t′ = 1` is not an elementary extension of `ℚ`:
every generator would be a constant, hence in `ℚ`. -/
theorem isEmpty_tower_Q1 : IsEmpty (ElementaryTower ℚ Q1) := by
  refine ⟨fun T => ?_⟩
  have hall : ∀ k (i : Fin T.n), i.val = k → T.gen i ∈ (⊥ : IntermediateField ℚ Q1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hbot : IntermediateField.adjoin ℚ (T.gen '' Set.Iio i) = ⊥ :=
        IntermediateField.adjoin_eq_bot_iff.mpr (by
          rintro _ ⟨j, hj, rfl⟩
          exact ih j.val (by rw [← hik]; exact hj) j rfl)
      have he := T.elementary i
      rw [hbot] at he
      rcases he with hal | ⟨u, -, hu⟩ | ⟨h0, u, hu⟩
      · have hal' : IsAlgebraic ℚ (T.gen i) := isAlgebraic_of_isAlgebraic_bot hal
        by_contra hnot
        apply RatFunc.transcendental_of_ne_C (K := ℚ) (T.gen i) _ hal'
        rintro ⟨c, hc⟩
        exact hnot (IntermediateField.mem_bot.mpr ⟨c, by rw [hc]; rfl⟩)
      · apply Q1_const
        obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp u.2
        rw [hu, ← hq, Differential.logDeriv_algebraMap, Differential.logDeriv, rat_deriv_eq_zero,
          zero_div, map_zero]
      · apply Q1_const
        obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp u.2
        rw [← hq, deriv_algebraMap, rat_deriv_eq_zero, map_zero, Differential.logDeriv,
          div_eq_zero_iff] at hu
        exact hu.resolve_right h0
  have htop := T.top
  rw [(IntermediateField.adjoin_eq_bot_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hall i.val i rfl))] at htop
  have ht : (MonomialExt.t : Q1) ∈ (⊥ : IntermediateField ℚ Q1) := htop ▸ IntermediateField.mem_top
  exact not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := ℚ) ηQ)
    (IntermediateField.mem_bot.mp ht)

/-- **(iii)** `1` has no elementary integral over `ℚ` (via H4). -/
example : ¬ HasElementaryIntegral ℚ 1 := by
  intro h
  obtain ⟨ι, _, c, -, u, v, h⟩ := liouville h
  simp [Differential.logDeriv, rat_deriv_eq_zero] at h

/-- S7: a derivative has an elementary integral (the empty tower). -/
example : HasElementaryIntegral F 1 := hasElementaryIntegral_of_eq_deriv deriv_X

end Risch.Elementary.Test
