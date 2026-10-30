import Risch
import Mathlib.NumberTheory.Real.Irrational

/-!
# S8 is strictly weaker than S7: `∫ 1/(x² − 2)` over `ℚ(x)` (Phase 2 review L2)

`f = 1/(x² − 2) ∈ ℚ(x)`:

* **S8** (`hasElementaryIntegralAnyConstants`): through the tower
  `ℚ(x) ⊆ ℚ(x)(√2) ⊆ ⋯(log(x − √2)) ⊆ ⋯(log(x + √2))`, with
  `g = (log(x − √2) − log(x + √2))/(2√2)`. The algebraic step is
  `AdjoinRoot (X² − 2)` over `ℚ(x)` with Mathlib's derivation; the log steps
  are `MonomialExt`s over it.
* **not S7** (`not_hasElementaryIntegral`): by H4, `f = Σ cᵢ·uᵢ′/uᵢ + v′`
  with `cᵢ ∈ ℚ`, `uᵢ, v ∈ ℚ(x)`. At the normal prime `p₀ = x² − 2`, `v` has
  no pole, and the logarithmic part contributes `d₀·p₀′/p₀` with `d₀ ∈ ℚ`.
  So `(1 − 2d₀·x)/(x² − 2)` would have no pole at `p₀`, which fails because
  `p₀ ∤ 1 − 2d₀·x`.

So H7 (S8 ⇒ Liouville form) needs S9: `ℚ(x)` has constants `ℚ`, which are
not algebraically closed (`Test/AnyConstants.lean`).

Controls:
* negative: the S8 extension is not an S7 witness, since `√2` is a new
  constant (`not_containConstants`);
* negative: `2` is not a square in `ℚ(x)` (`sq_ne_two`), so `X² − 2` is
  irreducible there;
* positive, same denominator with a rational residue:
  `(x² − 2)′/(x² − 2) = 2x/(x² − 2)` **is** S7-integrable (`log(x² − 2)`,
  `ContainConstants` proved), so `not_hasElementaryIntegral` depends on the
  residue `1/(2√2) ∉ ℚ`, not only on the pole at `x² − 2`.
-/

namespace Risch.SqrtTwo.Test

open Polynomial IsDedekindDomain WithZero
open scoped Differential Risch

local notation "F" => RatFunc ℚ
local notation "φ" => algebraMap ℚ[X] (RatFunc ℚ)
local notation "Δ" => monomialDerivation (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (1 : ℚ)))

/-! ### S8: the tower `√2`, `log(x − √2)`, `log(x + √2)` -/

/-- The constants of `ℚ(x)` are `ℚ`. -/
lemma exists_eq_C_of_deriv_eq_zero {y : F} (hy : y′ = 0) : ∃ q : ℚ, y = RatFunc.C q := by
  obtain ⟨q, hq⟩ := modelNoNewConstants_of_primitive (1 : ℚ)
    (fun v hv => one_ne_zero (hv.symm.trans (rat_deriv_eq_zero v))) y
    (by rw [← ratFunc_deriv_eq_monomialDerivation]; exact hy)
  exact ⟨q, by rw [← hq, RatFunc.algebraMap_eq_C]⟩

/-- `2` is not a square in `ℚ(x)`: a square root would be a constant. -/
lemma sq_ne_two (b : F) : b ^ 2 ≠ 2 := by
  intro hb
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have hd : (b ^ 2)′ = 0 := by
    rw [hb, show (2 : F) = ((2 : ℕ) : F) by norm_num]; exact Derivation.map_natCast _ _
  rw [Derivation.leibniz_pow, smul_eq_mul] at hd
  have hb' : b′ = 0 := by simpa [hb0] using hd
  obtain ⟨q, rfl⟩ := exists_eq_C_of_deriv_eq_zero hb'
  have hq2 : q ^ 2 = 2 := by
    apply RatFunc.C_injective (K := ℚ)
    rw [map_pow, hb, map_ofNat]
  have hs : Real.sqrt 2 = |(q : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; exact_mod_cast hq2.symm
  exact irrational_sqrt_two ⟨|q|, by push_cast; rw [hs]⟩

noncomputable def p : F[X] := X ^ 2 - C 2

instance : Fact (Irreducible p) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two sq_ne_two⟩
instance : Fact p.Monic := ⟨monic_X_pow_sub_C _ two_ne_zero⟩

abbrev A := AdjoinRoot p
noncomputable def r : A := AdjoinRoot.root p
noncomputable def x : A := algebraMap F A RatFunc.X

lemma r_sq : r ^ 2 = 2 := by
  have h : aeval r p = 0 := by rw [r, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h' : aeval r (X ^ 2 - C 2 : F[X]) = 0 := h
  rwa [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] at h'

instance : CharZero A := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F A)

lemma r_ne_zero : r ≠ 0 := by rintro h0; have := r_sq; rw [h0] at this; norm_num at this

/-- `√2` is a constant (Mathlib's derivation on `AdjoinRoot`): `2·r·r′ = 2′ = 0`. -/
lemma r_deriv : r′ = 0 := by
  have h : (r ^ 2)′ = 0 := by
    rw [r_sq, show (2 : A) = ((2 : ℕ) : A) by norm_num]; exact Derivation.map_natCast _ _
  rw [Derivation.leibniz_pow, smul_eq_mul] at h
  simpa [r_ne_zero] using h

lemma x_deriv : x′ = 1 := by rw [x, DifferentialAlgebra.deriv_algebraMap, deriv_X, map_one]

/-- `x ≠ ±√2`, since `x² ≠ 2` in `ℚ(x)`. -/
lemma x_sub_r_ne_zero : x - r ≠ 0 := by
  intro h
  apply sq_ne_two (RatFunc.X : F)
  apply FaithfulSMul.algebraMap_injective F A
  rw [map_pow, map_ofNat, ← x, sub_eq_zero.mp h, r_sq]

lemma x_add_r_ne_zero : x + r ≠ 0 := by
  intro h
  apply sq_ne_two (RatFunc.X : F)
  apply FaithfulSMul.algebraMap_injective F A
  rw [map_pow, map_ofNat, ← x, eq_neg_of_add_eq_zero_left h, neg_sq, r_sq]

lemma logDeriv_x_sub_r : Differential.logDeriv (x - r) = (x - r)⁻¹ := by
  rw [Differential.logDeriv, Derivation.map_sub, x_deriv, r_deriv, sub_zero, one_div]

lemma logDeriv_x_add_r : Differential.logDeriv (x + r) = (x + r)⁻¹ := by
  rw [Differential.logDeriv, Derivation.map_add, x_deriv, r_deriv, add_zero, one_div]

/-- In `ℚ(x)(√2)`: `(1/(x − √2) − 1/(x + √2))/(2√2) = 1/(x² − 2)`. -/
lemma key : ((x - r)⁻¹ - (x + r)⁻¹) / (2 * r) = algebraMap F A (RatFunc.X ^ 2 - 2)⁻¹ := by
  have hx : (x - r) * (x + r) = algebraMap F A (RatFunc.X ^ 2 - 2) := by
    rw [map_sub, map_pow, map_ofNat, ← x, ← r_sq]; ring
  rw [map_inv₀, ← hx]
  have := x_sub_r_ne_zero
  have := x_add_r_ne_zero
  have := r_ne_zero
  field_simp
  ring

/-! The two logarithms. -/

noncomputable def η₁ : A[X] := C (Differential.logDeriv (x - r))
abbrev L₁ := MonomialExt A η₁
noncomputable def η₂ : L₁[X] := C (algebraMap A L₁ (Differential.logDeriv (x + r)))
abbrev L₂ := MonomialExt L₁ η₂

instance : IsScalarTower F A L₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable def R : L₂ := algebraMap A L₂ r
noncomputable def X₂ : L₂ := algebraMap F L₂ RatFunc.X
noncomputable def s₁ : L₂ := algebraMap L₁ L₂ MonomialExt.t
noncomputable def s₂ : L₂ := MonomialExt.t

lemma X₂_eq : X₂ = algebraMap A L₂ x := by rw [X₂, x, ← IsScalarTower.algebraMap_apply]

lemma s₁_deriv : s₁′ = Differential.logDeriv (X₂ - R) := by
  rw [s₁, DifferentialAlgebra.deriv_algebraMap, MonomialExt.deriv_t_of_eq_C (η := η₁) rfl,
    ← IsScalarTower.algebraMap_apply, X₂_eq, R, ← map_sub, Differential.logDeriv_algebraMap]

lemma s₂_deriv : s₂′ = Differential.logDeriv (X₂ + R) := by
  rw [s₂, MonomialExt.deriv_t_of_eq_C (η := η₂) rfl,
    ← IsScalarTower.algebraMap_apply, X₂_eq, R, ← map_add, Differential.logDeriv_algebraMap]

/-- `g = (log(x − √2) − log(x + √2))/(2√2)` has `g′ = 1/(x² − 2)`. -/
lemma g_deriv : ((s₁ - s₂) / (2 * R))′ = algebraMap F L₂ (RatFunc.X ^ 2 - 2)⁻¹ := by
  have hR : R′ = 0 := by rw [R, DifferentialAlgebra.deriv_algebraMap, r_deriv, map_zero]
  have hR0 : (2 * R : L₂) ≠ 0 := mul_ne_zero two_ne_zero
    ((_root_.map_ne_zero _).mpr r_ne_zero)
  have h2R : (2 * R)′ = 0 := by
    rw [Derivation.leibniz, hR, smul_zero, zero_add, show (2 : L₂) = ((2 : ℕ) : L₂) by norm_num,
      Derivation.map_natCast, smul_zero]
  have hmul : (s₁ - s₂) / (2 * R) * (2 * R) = s₁ - s₂ := div_mul_cancel₀ _ hR0
  have hd := congrArg (fun y : L₂ => y′) hmul
  simp only [Derivation.leibniz, h2R, smul_eq_mul, mul_zero, zero_add] at hd
  rw [mul_comm, ← eq_div_iff hR0] at hd
  rw [hd, Derivation.map_sub, s₁_deriv, s₂_deriv, X₂_eq, R,
    ← map_sub, ← map_add, Differential.logDeriv_algebraMap, Differential.logDeriv_algebraMap,
    logDeriv_x_sub_r, logDeriv_x_add_r, IsScalarTower.algebraMap_apply F A L₂, ← key]
  simp [map_div₀, map_sub, map_mul, map_inv₀, map_ofNat]

lemma R_isAlgebraic : IsAlgebraic F R := by
  refine ⟨p, (Fact.out : p.Monic).ne_zero, ?_⟩
  rw [R, aeval_algebraMap_apply, r, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

lemma aeval_mem (S : IntermediateField F L₂) {y : L₂} (hy : y ∈ S) (q : F[X]) :
    aeval y q ∈ S := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact S.algebraMap_mem a
  | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (S.algebraMap_mem a) (pow_mem hy _)

lemma X₂_sub_R_ne_zero : X₂ - R ≠ 0 := by
  rw [X₂_eq, R, ← map_sub]; exact (_root_.map_ne_zero _).mpr x_sub_r_ne_zero

lemma X₂_add_R_ne_zero : X₂ + R ≠ 0 := by
  rw [X₂_eq, R, ← map_add]; exact (_root_.map_ne_zero _).mpr x_add_r_ne_zero

/-- `L₂ = ℚ(x)⟮√2, log(x − √2), log(x + √2)⟯`. -/
lemma adjoin_eq_top : IntermediateField.adjoin F {R, s₁, s₂} = ⊤ := by
  set S := IntermediateField.adjoin F {R, s₁, s₂}
  have hA : ∀ a : A, algebraMap A L₂ a ∈ S := by
    intro a
    induction a using AdjoinRoot.induction_on with
    | ih q =>
      rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply]
      exact aeval_mem S (IntermediateField.subset_adjoin F _ (by simp [R, r])) q
  let SA : IntermediateField A L₂ := S.toSubfield.toIntermediateField hA
  have hL₁ : ∀ y : L₁, algebraMap L₁ L₂ y ∈ S := by
    intro y
    have hy : y ∈ IntermediateField.adjoin A {(MonomialExt.t : L₁)} := by
      rw [MonomialExt.adjoin_t]; trivial
    have hmap : algebraMap L₁ L₂ y ∈ (IntermediateField.adjoin A {(MonomialExt.t : L₁)}).map
        (IsScalarTower.toAlgHom A L₁ L₂) := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at hmap
    have hle : IntermediateField.adjoin A {algebraMap L₁ L₂ MonomialExt.t} ≤ SA :=
      IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin F _ (by simp [s₁]))
    exact hle hmap
  let SL : IntermediateField L₁ L₂ := S.toSubfield.toIntermediateField hL₁
  have hle : IntermediateField.adjoin L₁ {s₂} ≤ SL :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin F _ (by simp))
  rw [s₂, MonomialExt.adjoin_t] at hle
  exact eq_top_iff.mpr fun z _ => hle IntermediateField.mem_top

/-- The tower `√2`, `log(x − √2)`, `log(x + √2)` over `ℚ(x)`. -/
noncomputable def tower : ElementaryTower F L₂ where
  n := 3
  gen := ![R, s₁, s₂]
  elementary i := by
    fin_cases i
    · exact Or.inl (R_isAlgebraic.tower_top _)
    · have hmem : X₂ - R ∈ IntermediateField.adjoin F (![R, s₁, s₂] '' Set.Iio 1) :=
        sub_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin F _ ⟨0, by simp, rfl⟩)
      refine Or.inr (Or.inl ⟨⟨X₂ - R, hmem⟩,
        fun h => X₂_sub_R_ne_zero (congrArg Subtype.val h), ?_⟩)
      exact s₁_deriv
    · have hmem : X₂ + R ∈ IntermediateField.adjoin F (![R, s₁, s₂] '' Set.Iio 2) :=
        add_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin F _ ⟨0, by simp, rfl⟩)
      refine Or.inr (Or.inl ⟨⟨X₂ + R, hmem⟩,
        fun h => X₂_add_R_ne_zero (congrArg Subtype.val h), ?_⟩)
      exact s₂_deriv
  top := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union, Set.singleton_union]
    exact adjoin_eq_top

/-- **S8**: `∫ 1/(x² − 2)` is elementary over `ℚ(x)` if new constants (`√2`)
are allowed. -/
theorem hasElementaryIntegralAnyConstants :
    HasElementaryIntegralAnyConstants F (RatFunc.X ^ 2 - 2)⁻¹ :=
  ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, ⟨tower⟩,
    (s₁ - s₂) / (2 * R), g_deriv⟩


/-! ### Not S7: H4 and the pole at `x² − 2` -/

/-- `x² − 2` over `ℚ`. -/
noncomputable def p₀ : ℚ[X] := X ^ 2 - C 2

lemma p₀_irreducible : Irreducible p₀ := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun q hq => ?_
  have hs : Real.sqrt 2 = |(q : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; exact_mod_cast hq.symm
  exact irrational_sqrt_two ⟨|q|, by push_cast; rw [hs]⟩

lemma φ_p₀ : φ p₀ = RatFunc.X ^ 2 - 2 := by
  rw [p₀, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_ofNat]

lemma Δ_eq (y : F) : Δ y = y′ := (ratFunc_deriv_eq_monomialDerivation y).symm

/-- A term `d·Δq/q` with `q` monic irreducible, `q ≠ p₀`, has no pole at `p₀`. -/
lemma valuation_term_le_one {q : ℚ[X]} (hq : Irreducible q ∧ q.Monic) (hqp : q ≠ p₀) (d : ℚ) :
    valuationAt p₀_irreducible (RatFunc.C d * (Δ (φ q) / φ q)) ≤ 1 := by
  have hpq : ¬ p₀ ∣ q := fun hdvd =>
    hqp (eq_of_monic_of_associated hq.2 (monic_X_pow_sub_C _ two_ne_zero)
      ((p₀_irreducible.associated_of_dvd hq.1 hdvd).symm))
  rw [map_mul, map_div₀, (valuation_algebraMap_eq_one_iff p₀_irreducible q).mpr hpq, div_one,
    monomialDerivation_algebraMap_eq_implicitDeriv]
  calc _ ≤ (1 : ℤᵐ⁰) * 1 := by
        gcongr
        · rw [← RatFunc.algebraMap_C]; exact valuation_algebraMap_le_one p₀_irreducible _
        · exact valuation_algebraMap_le_one p₀_irreducible _
    _ = 1 := one_mul _

/-- **Not S7** (H4 and pole orders at `x² − 2`): `∫ 1/(x² − 2)` is not
elementary over `ℚ(x)` with the same constants `ℚ`. -/
theorem not_hasElementaryIntegral : ¬ HasElementaryIntegral F (RatFunc.X ^ 2 - 2)⁻¹ := by
  classical
  intro h
  obtain ⟨ι, _, c, hc, u, v, h⟩ := liouville h
  choose c₀ hc₀ using fun i => exists_eq_C_of_deriv_eq_zero (hc i)
  have hp := p₀_irreducible
  have hnc : ModelNoNewConstants (C (1 : ℚ)) :=
    modelNoNewConstants_of_primitive 1 fun v hv => one_ne_zero (hv.symm.trans (rat_deriv_eq_zero v))
  have hn := not_dvd_implicitDeriv_of_primitive 1 hnc hp
  set ν := valuationAt hp
  -- `h` in the model's notation
  have h' : (φ p₀)⁻¹ = ∑ i, RatFunc.C (c₀ i) * (Δ (u i) / u i) + Δ v := by
    rw [φ_p₀, h, Δ_eq]
    simp only [Δ_eq, hc₀, Differential.logDeriv]
  have hp0 : φ p₀ ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hinv : ν (φ p₀)⁻¹ = exp (1 : ℤ) := by
    rw [map_inv₀, valuation_algebraMap_self, ← exp_neg, neg_neg]
  -- 1. `v` has no pole at `p₀`
  have hsumle := valuation_sum_logDeriv_le hp hn c₀ u
  simp only [RatFunc.algebraMap_eq_C] at hsumle
  have hv : ν v ≤ 1 := by
    refine valuation_le_one_of_deriv_le (C 1) hp hn ?_
    rw [show Δ v = (φ p₀)⁻¹ - ∑ i, RatFunc.C (c₀ i) * (Δ (u i) / u i) by rw [h']; ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hinv.le hsumle)
  have hΔv : ν (Δ v) ≤ 1 := valuation_deriv_le_one hp (C 1) hv
  -- 2. the logarithmic part
  obtain ⟨P, d, hP, -, hsum⟩ := exists_sum_logDeriv_eq (C 1) c₀ u
  simp only [RatFunc.algebraMap_eq_C] at hsum
  set d₀ : ℚ := if p₀ ∈ P then d p₀ else 0 with hd₀
  have hsplit : ∑ q ∈ P, RatFunc.C (d q) * (Δ (φ q) / φ q) =
      RatFunc.C d₀ * (Δ (φ p₀) / φ p₀) + ∑ q ∈ P.erase p₀, RatFunc.C (d q) * (Δ (φ q) / φ q) := by
    by_cases hmem : p₀ ∈ P
    · rw [← Finset.add_sum_erase _ _ hmem, hd₀, ite_eq_left hmem]
    · rw [Finset.erase_eq_of_notMem hmem, hd₀, ite_eq_right hmem, map_zero,
        zero_mul, zero_add]
  have hrest : ν (∑ q ∈ P.erase p₀, RatFunc.C (d q) * (Δ (φ q) / φ q)) ≤ 1 :=
    Valuation.map_sum_le _ fun q hq =>
      valuation_term_le_one (hP q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq) _
  set Lc := ∑ x, c₀ x * Differential.logDeriv (u x).num.leadingCoeff
  have hLc : ν (RatFunc.C Lc) ≤ 1 := by
    rw [← RatFunc.algebraMap_C]; exact valuation_algebraMap_le_one hp _
  -- 3. `1/(x² − 2) − d₀·(x² − 2)′/(x² − 2)` would have no pole at `p₀`
  have heq : (φ p₀)⁻¹ - RatFunc.C d₀ * (Δ (φ p₀) / φ p₀) =
      RatFunc.C Lc + ∑ q ∈ P.erase p₀, RatFunc.C (d q) * (Δ (φ q) / φ q) + Δ v := by
    rw [h', hsum, hsplit]; ring
  have hle : ν ((φ p₀)⁻¹ - RatFunc.C d₀ * (Δ (φ p₀) / φ p₀)) ≤ 1 := by
    rw [heq]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ hLc hrest) hΔv
  -- 4. but it is `(1 − 2d₀·x)/(x² − 2)`, with a simple pole
  set n : ℚ[X] := C 1 - C (2 * d₀) * X with hn_def
  have hφn : (φ p₀)⁻¹ - RatFunc.C d₀ * (Δ (φ p₀) / φ p₀) = φ n / φ p₀ := by
    have hd : Δ (φ p₀) = 2 * RatFunc.X := by
      rw [Δ_eq, φ_p₀, Derivation.map_sub, Derivation.leibniz_pow, deriv_X,
        show (2 : F) = ((2 : ℕ) : F) by norm_num, Derivation.map_natCast]
      simp
    rw [hd, hn_def, map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_mul, map_one, map_ofNat]
    field_simp
  have hndvd : ¬ p₀ ∣ n := by
    refine not_dvd_of_natDegree_lt ?_ ?_
    · intro h0
      have := congrArg (coeff · 0) h0
      simp [n] at this
    · rw [p₀, natDegree_X_pow_sub_C]
      calc n.natDegree ≤ 1 := by simp only [n]; compute_degree
        _ < 2 := by norm_num
  rw [hφn, map_div₀, (valuation_algebraMap_eq_one_iff hp n).mpr hndvd,
    valuation_algebraMap_self, one_div, ← exp_neg, neg_neg, ← exp_zero, exp_le_exp] at hle
  omega


/-- **L2**: `1/(x² − 2)` has an elementary integral over `ℚ(x)` with new
constants allowed (S8), but none with the same constants (S7). -/
theorem anyConstants_and_not_hasElementaryIntegral :
    HasElementaryIntegralAnyConstants F (RatFunc.X ^ 2 - 2)⁻¹ ∧
      ¬ HasElementaryIntegral F (RatFunc.X ^ 2 - 2)⁻¹ :=
  ⟨hasElementaryIntegralAnyConstants, not_hasElementaryIntegral⟩

/-! ### Controls -/

/-- Negative: the S8 extension `L₂` adds the constant `√2`, so it is not an
S7 witness. -/
theorem not_containConstants : ¬ Differential.ContainConstants F L₂ := by
  intro h
  have hR : R′ = 0 := by rw [R, DifferentialAlgebra.deriv_algebraMap, r_deriv, map_zero]
  obtain ⟨b, hb⟩ := h.mem_range_of_deriv_eq_zero hR
  apply sq_ne_two b
  apply FaithfulSMul.algebraMap_injective F L₂
  rw [map_pow, hb, R, ← map_pow, r_sq, map_ofNat, map_ofNat]

/-- `(x² − 2)′/(x² − 2)` is not a derivative in `ℚ(x)`: it has a simple pole. -/
lemma not_deriv_eq_logDeriv (v : F) : v′ ≠ Differential.logDeriv (RatFunc.X ^ 2 - 2 : F) := by
  intro hv
  have hp := p₀_irreducible
  have hnc : ModelNoNewConstants (C (1 : ℚ)) :=
    modelNoNewConstants_of_primitive 1 fun v hv => one_ne_zero (hv.symm.trans (rat_deriv_eq_zero v))
  have hn := not_dvd_implicitDeriv_of_primitive 1 hnc hp
  have hlog := valuation_logDeriv_self hp (C 1) hn
  have hv' : Δ v = Δ (φ p₀) / φ p₀ := by
    rw [Δ_eq, Δ_eq, hv, φ_p₀, Differential.logDeriv]
  have hle : valuationAt hp v ≤ 1 :=
    valuation_le_one_of_deriv_le (C 1) hp hn (by rw [hv', hlog])
  have := valuation_deriv_le_one hp (C 1) hle
  rw [hv', hlog, ← exp_zero, exp_le_exp] at this
  omega


noncomputable def η₃ : F[X] := C (Differential.logDeriv (RatFunc.X ^ 2 - 2 : F))
abbrev L₃ := MonomialExt F η₃
noncomputable def t₃ : L₃ := MonomialExt.t

lemma t₃_deriv : t₃′ = algebraMap F L₃ (Differential.logDeriv (RatFunc.X ^ 2 - 2 : F)) :=
  MonomialExt.deriv_t_of_eq_C (η := η₃) rfl

/-- `ℚ(x)(log(x² − 2))` has no new constants (H2a). -/
instance containConstants_L₃ : Differential.ContainConstants F L₃ where
  mem_range_of_deriv_eq_zero {y} hy := by
    have hnc : NoNewConstants F t₃ :=
      noNewConstants_of_primitive t₃ _ t₃_deriv (MonomialExt.transcendental_t _)
        not_deriv_eq_logDeriv
    exact hnc y (by rw [t₃, MonomialExt.adjoin_t]; trivial) hy

lemma X_sq_sub_two_ne_zero : (RatFunc.X ^ 2 - 2 : F) ≠ 0 := by
  rw [← φ_p₀]; exact RatFunc.algebraMap_ne_zero p₀_irreducible.ne_zero

/-- The one-step tower `ℚ(x) ⊆ ℚ(x)(log(x² − 2))`. -/
noncomputable def tower₃ : ElementaryTower F L₃ where
  n := 1
  gen := ![t₃]
  elementary i := by
    fin_cases i
    refine Or.inr (Or.inl ⟨⟨algebraMap F L₃ (RatFunc.X ^ 2 - 2),
      IntermediateField.algebraMap_mem _ _⟩,
      fun h => X_sq_sub_two_ne_zero ((_root_.map_eq_zero_iff _
        (FaithfulSMul.algebraMap_injective F L₃)).mp (congrArg Subtype.val h)), ?_⟩)
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    rw [t₃_deriv, Differential.logDeriv_algebraMap]
  top := by
    rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, t₃, MonomialExt.adjoin_t]

/-- Positive: `2x/(x² − 2)`, with the same denominator and the rational
residue `1`, has an elementary integral with the same constants. -/
theorem hasElementaryIntegral_two_X_div :
    HasElementaryIntegral F (2 * RatFunc.X / (RatFunc.X ^ 2 - 2)) := by
  have h : Differential.logDeriv (RatFunc.X ^ 2 - 2 : F) = 2 * RatFunc.X / (RatFunc.X ^ 2 - 2) := by
    rw [Differential.logDeriv, Derivation.map_sub, Derivation.leibniz_pow, deriv_X,
      show (2 : F) = ((2 : ℕ) : F) by norm_num, Derivation.map_natCast]
    simp
  rw [← h]
  exact ⟨L₃, inferInstance, inferInstance, inferInstance, inferInstance, containConstants_L₃,
    ⟨tower₃⟩, t₃, t₃_deriv⟩

end Risch.SqrtTwo.Test
