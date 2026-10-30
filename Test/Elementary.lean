import Risch.DifferentialAlgebra.Elementary
import Risch.Rational.Hermite
import Risch.Rational.LogDeriv

/-!
# T10 exit controls (ADR 0004): towers and H4

* (i) positive: `HasElementaryIntegral ℚ(x) (1/x)` through a genuine log step,
  `L₁ = ℚ(x)(t₁)`, with `ContainConstants ℚ(x) L₁` **proved** (H2a);
* (ii) the two-step tower `log x`, `log log x` in `L₂`, with `t₂`'s step over
  `ℚ(x)⟮t₁⟯` (this pins the `Set.Iio` indexing);
* (iii) negative: no elementary tower of `ℚ(t)`, `t′ = 1`, over `ℚ`
  (proved from the definitions), `¬ HasElementaryIntegral ℚ 1` (via H4), and
  `¬ HasElementaryIntegralAnyConstants ℚ 1` (S8, from the definitions; Phase 2
  review L3);
* (iv) positive, through log steps over a monomial extension, with
  `ContainConstants` proved (v0.2 review L1, L2): `∫ 1/(x·log x) = log(log x)`
  over `ℚ(x)(log x)`, and `∫ −2x·t/(t+1) = log(t+1)` over the Gaussian field
  `ℚ(x)(t)`, `t′ = −2x·t`.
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

/-- An element algebraic over a field of constants is a constant (char 0). -/
lemma deriv_eq_zero_of_isAlgebraic {B L : Type*} [Field B] [Field L] [Algebra B L]
    [Differential L] [CharZero L] (K : IntermediateField B L) (hK : ∀ y ∈ K, y′ = 0) {x : L} (hx : IsAlgebraic K x) :
    x′ = 0 := by
  let _ : Differential K := ⟨0⟩
  have _ : DifferentialAlgebra K L := ⟨fun a => by
    change (a : L)′ = algebraMap K L (0 : K)
    rw [hK _ a.2, map_zero]⟩
  have hint := hx.isIntegral
  have h := Differential.deriv_aeval_eq x (minpoly K x)
  have hmc : Differential.mapCoeffs (minpoly K x) = 0 := by
    ext n
    rw [Differential.coeff_mapCoeffs]
    rfl
  rw [minpoly.aeval, Derivation.map_zero, hmc, map_zero, zero_add] at h
  refine (mul_eq_zero.mp h.symm).resolve_left ?_
  rw [← minpoly.dvd_iff]
  have hpos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hint
  refine not_dvd_of_natDegree_lt ?_ (natDegree_derivative_lt (Nat.ne_zero_of_lt hpos))
  intro h0
  have := derivative_eq_zero.mp h0
  omega

/-- **S8 negative control** (Phase 2 review L3): `1` has no elementary
integral over `ℚ`, even with new constants. Every step of a tower over `ℚ`
is a constant (by induction along the `Set.Iio` indexing), so every element
of `L` is, and `g′ = 1` is impossible. Proved from the definitions. -/
theorem not_hasElementaryIntegralAnyConstants_one : ¬ HasElementaryIntegralAnyConstants ℚ 1 := by
  rintro ⟨L, _, _, _, _, ⟨T⟩, g, hg⟩
  have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℚ L)
  -- the constants of `L`, as an intermediate field over `ℚ`
  let C : IntermediateField ℚ L := (Constants L).toIntermediateField fun q => by
    rw [mem_constants_iff, deriv_algebraMap, rat_deriv_eq_zero, map_zero]
  have hall : ∀ k (i : Fin T.n), i.val = k → (T.gen i)′ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hK : ∀ y ∈ IntermediateField.adjoin ℚ (T.gen '' Set.Iio i), y′ = 0 := by
        have hle : IntermediateField.adjoin ℚ (T.gen '' Set.Iio i) ≤ C :=
          IntermediateField.adjoin_le_iff.mpr (by
            rintro _ ⟨j, hj, rfl⟩
            exact ih j.val (by rw [← hik]; exact hj) j rfl)
        exact fun y hy => hle hy
      rcases T.elementary i with hal | ⟨u, -, hu⟩ | ⟨h0, u, hu⟩
      · exact deriv_eq_zero_of_isAlgebraic _ hK hal
      · rw [hu, Differential.logDeriv, hK _ u.2, zero_div]
      · rw [hK _ u.2] at hu
        exact (Differential.logDeriv_eq_zero _).mp hu
  have htop : IntermediateField.adjoin ℚ (Set.range T.gen) ≤ C :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hall i.val i rfl)
  rw [T.top] at htop
  have h0 : g′ = 0 := htop IntermediateField.mem_top
  rw [hg, map_one] at h0
  exact one_ne_zero h0

/-- S7: a derivative has an elementary integral (the empty tower). -/
example : HasElementaryIntegral F 1 := hasElementaryIntegral_of_eq_deriv deriv_X

/-! ### (iv) integrals through tower steps over a non-rational base (v0.2 review L1, L2)

Each integrand lives in a monomial extension `K(t)` and needs a genuine log
step over it. `ContainConstants` is proved by H2a, which needs the integrand
not to be a derivative in `K(t)`. -/

section Steps

variable {K : Type} [Field K] [CharZero K] [Differential K]

/-- On the model `K(t)`, `Δp/p` for a normal irreducible `p` is not a
derivative: it has a simple pole at `p`, while `Δv` has either no pole at `p`
or one of order at least 2. -/
lemma not_deriv_eq_logDeriv {η p : K[X]} (hp : Irreducible p)
    (hn : ¬ p ∣ Differential.implicitDeriv η p) {u : MonomialExt K η}
    (hu : u = (algebraMap K[X] (RatFunc K) p : MonomialExt K η)) (v : MonomialExt K η) :
    v′ ≠ Differential.logDeriv u := by
  intro h
  subst hu
  have hlog : valuationAt hp (monomialDerivation (algebraMap K[X] (RatFunc K) η) v) =
      WithZero.exp (1 : ℤ) :=
    (congrArg (valuationAt hp) h).trans (valuation_logDeriv_self hp η hn)
  have h1 := valuation_deriv_le_one hp η (valuation_le_one_of_deriv_le η hp hn hlog.le)
  rw [hlog, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega

end Steps

/-! L1: `∫ 1/(x·log x) = log(log x)` over `L₁ = ℚ(x)(log x)`, through `L₂`. -/

lemma logDeriv_t₁ : Differential.logDeriv t₁ = algebraMap F L₁ RatFunc.X⁻¹ * t₁⁻¹ := by
  rw [Differential.logDeriv, t₁_deriv, div_eq_mul_inv]

lemma s₂_deriv' : s₂′ = algebraMap L₁ L₂ (Differential.logDeriv t₁) :=
  MonomialExt.deriv_t_of_eq_C (η := η₂) (by rw [logDeriv_t₁]; rfl)

/-- `X` is normal for `t₁′ = 1/x` (no new constants in `ℚ(x)(t₁)`). -/
lemma normal_X_η₁ : ¬ (X : F[X]) ∣ Differential.implicitDeriv η₁ X :=
  not_dvd_implicitDeriv_of_primitive _ (modelNoNewConstants_of_primitive _
    fun v hv => not_exists_deriv_eq_inv_X ⟨v, hv⟩) irreducible_X

/-- `ℚ(x)(log x)(log log x)` has no constants beyond `ℚ(x)(log x)` (H2a):
`1/(x log x)` has no antiderivative in `ℚ(x)(log x)`. -/
instance containConstants_L₂ : Differential.ContainConstants L₁ L₂ where
  mem_range_of_deriv_eq_zero {y} hy := by
    have hnc : NoNewConstants L₁ s₂ :=
      noNewConstants_of_primitive s₂ _ s₂_deriv' (MonomialExt.transcendental_t _)
        (not_deriv_eq_logDeriv irreducible_X normal_X_η₁ RatFunc.algebraMap_X.symm)
    exact hnc y (by rw [s₂, MonomialExt.adjoin_t]; trivial) hy

/-- The step `log log x` over `ℚ(x)(log x)`. -/
noncomputable def tower₃ : ElementaryTower L₁ L₂ where
  n := 1
  gen := ![s₂]
  elementary i := by
    fin_cases i
    refine Or.inr (Or.inl ⟨⟨algebraMap L₁ L₂ t₁, IntermediateField.algebraMap_mem _ _⟩,
      fun h => s₁_ne_zero (congrArg Subtype.val h), ?_⟩)
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    rw [s₂_deriv', Differential.logDeriv_algebraMap]
  top := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, s₂, MonomialExt.adjoin_t]

/-- **(iv) L1** `∫ 1/(x·log x) = log(log x)`. -/
example : HasElementaryIntegral L₁ (algebraMap F L₁ RatFunc.X⁻¹ * t₁⁻¹) :=
  ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, containConstants_L₂,
    ⟨tower₃⟩, s₂, by rw [s₂_deriv', logDeriv_t₁]⟩

/-- Negative control for L1: H2a's hypothesis matters. Over `L₁`, a second
`log x` (`s′ = 1/x`, already `t₁′`) adds the new constant `s − t₁`. -/
noncomputable def ηD : L₁[X] := Polynomial.C (algebraMap F L₁ RatFunc.X⁻¹)
abbrev D := MonomialExt L₁ ηD

example : ¬ Differential.ContainConstants L₁ D := by
  intro h
  have hc : (MonomialExt.t - algebraMap L₁ D t₁ : D)′ = 0 := by
    rw [Derivation.map_sub, MonomialExt.deriv_t_of_eq_C (η := ηD) rfl, deriv_algebraMap,
      t₁_deriv, sub_self]
  obtain ⟨y, hy⟩ := h.mem_range_of_deriv_eq_zero hc
  exact not_mem_range_of_transcendental (MonomialExt.transcendental_t (K := L₁) ηD)
    ⟨y + t₁, by rw [map_add, hy, sub_add_cancel]⟩

/-! L2: in the Gaussian field `G = ℚ(x)(t)`, `t′ = −2x·t`,
`∫ −2x·t/(t+1) = log(t+1)` through a log step over `G`. -/

noncomputable def ηG : F[X] := Polynomial.C (-2 * RatFunc.X) * X
abbrev G := MonomialExt F ηG
noncomputable def tG : G := MonomialExt.t

lemma tG_deriv : tG′ = algebraMap F G (-2 * RatFunc.X) * tG :=
  MonomialExt.deriv_t_of_eq_C_mul_X (η := ηG) rfl

/-- `(t+1)′/(t+1) = −2x·t/(t+1)`. -/
lemma logDeriv_tG_add_one :
    Differential.logDeriv (tG + 1) = algebraMap F G (-2 * RatFunc.X) * tG / (tG + 1) := by
  rw [Differential.logDeriv, Derivation.map_add, Derivation.map_one_eq_zero, add_zero, tG_deriv]

lemma tG_add_one_eq : tG + 1 = (algebraMap F[X] (RatFunc F) (X + Polynomial.C 1) : G) := by
  rw [map_add, RatFunc.algebraMap_X, map_one, map_one]
  rfl

lemma tG_add_one_ne_zero : tG + 1 ≠ 0 := by
  rw [tG_add_one_eq]
  exact RatFunc.algebraMap_ne_zero (X_add_C_ne_zero 1)

/-- `t + 1` is normal for `t′ = −2x·t`. -/
lemma normal_X_add_one : ¬ (X + Polynomial.C 1 : F[X]) ∣ Differential.implicitDeriv ηG
    (X + Polynomial.C 1) := by
  refine not_dvd_implicitDeriv_of_hyperexp _ (modelNoNewConstants_of_hyperexp _ ?_)
    (irreducible_of_degree_eq_one (degree_X_add_C 1)) ?_
  · rw [show (-2 * RatFunc.X : F) = algebraMap ℚ[X] F (Polynomial.C (-2) * X) by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_neg, map_ofNat]]
    exact not_isLogDerivRadical_algebraMap_polynomial (mul_ne_zero (by simp) X_ne_zero)
  · rw [show (X + Polynomial.C 1 : F[X]) = X - Polynomial.C (-1) by rw [map_neg, sub_neg_eq_add],
      dvd_iff_isRoot]
    simp

noncomputable def ηH : G[X] := Polynomial.C (Differential.logDeriv (tG + 1))
abbrev H := MonomialExt G ηH
noncomputable def T : H := MonomialExt.t

lemma T_deriv : T′ = algebraMap G H (Differential.logDeriv (tG + 1)) :=
  MonomialExt.deriv_t_of_eq_C (η := ηH) rfl

/-- `G(log(t+1))` has no constants beyond `G` (H2a). -/
instance containConstants_H : Differential.ContainConstants G H where
  mem_range_of_deriv_eq_zero {y} hy := by
    have hnc : NoNewConstants G T :=
      noNewConstants_of_primitive T _ T_deriv (MonomialExt.transcendental_t _)
        (not_deriv_eq_logDeriv (irreducible_of_degree_eq_one (degree_X_add_C 1))
          normal_X_add_one tG_add_one_eq)
    exact hnc y (by rw [T, MonomialExt.adjoin_t]; trivial) hy

/-- The step `log(t+1)` over `G`. -/
noncomputable def towerG : ElementaryTower G H where
  n := 1
  gen := ![T]
  elementary i := by
    fin_cases i
    refine Or.inr (Or.inl ⟨⟨algebraMap G H (tG + 1), IntermediateField.algebraMap_mem _ _⟩,
      fun h => tG_add_one_ne_zero ((_root_.map_eq_zero_iff _
        (FaithfulSMul.algebraMap_injective G H)).mp (congrArg Subtype.val h)), ?_⟩)
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    rw [T_deriv, Differential.logDeriv_algebraMap]
  top := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, T, MonomialExt.adjoin_t]

/-- **(iv) L2** `∫ −2x·t/(t+1) = log(t+1)` in the Gaussian field. -/
example : HasElementaryIntegral G (algebraMap F G (-2 * RatFunc.X) * tG / (tG + 1)) :=
  ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, containConstants_H,
    ⟨towerG⟩, T, by rw [T_deriv, logDeriv_tG_add_one]⟩

end Risch.Elementary.Test
