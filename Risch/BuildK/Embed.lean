import Risch.BuildK.Check
import Risch.Build.Embed

/-!
# ADR 0018, S2: the embedding lemma over `K` (K9, K10)

ADR 0008's `Risch/Build/Embed.lean` over `K`:

* **K9 `exists_baseK`**: `X′ = 1` and any ring hom `σ : K →+* L` give a differential embedding of
  `K(x)` with `x ↦ X` and `c ↦ σ c`. `σ(K)` is constant (K0, `deriv_eq_zero_of_isAlgebraic`,
  `K` algebraic over `ℚ`), so `L` is a differential `K`-algebra for the zero derivation on `K`, and
  `X` is transcendental over `K` (an algebraic `X` would give `v ∈ K` with `v′ = 1`).
* **K10 `extend_stepK`**: ADR 0008's `extend_step`, whose proof uses regularity only: the new
  constants `t − v` (log) and `tᵈ/a` (exp) of an algebraic value are not in `K`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b
open Risch.Build (ExpLog)
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]
variable {L : Type u} [Field L] [Differential L]

/-- **K9 (ADR 0018, signed off 2026-11-11).** The base, with `σ`: `X′ = 1` and any `σ` give a
differential embedding of `K(x)` with `x ↦ X` and `φ ∘ cst = σ` (`X` transcendental over `σ(K)`,
which is constant by K0). -/
theorem exists_baseK [CharZero L] [Algebra.IsAlgebraic ℚ K] (σ : K →+* L) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = σ c := by
  let _ : Differential K := ⟨0⟩
  let _ : Algebra K L := σ.toAlgebra
  have hσ : ∀ c, (σ c)′ = 0 := fun c =>
    deriv_eq_zero_of_isAlgebraic ((Algebra.IsAlgebraic.isAlgebraic c).algHom σ.toRatAlgHom)
  have _ : DifferentialAlgebra K L := ⟨fun c => by
    change (σ c)′ = σ ((0 : Derivation ℤ K K) c)
    rw [hσ, Derivation.zero_apply, map_zero]⟩
  have htr : Transcendental K X := by
    intro halg
    obtain ⟨v, hv⟩ := Risch.Build.s3_log_core X halg.isIntegral (1 : K) (by rw [hX, map_one])
    exact one_ne_zero (hv.symm.trans rfl)
  obtain ⟨ψ, hD, hC, hXψ⟩ := Risch.Build.exists_fracLift X htr (CompPoly.CPolynomial.C 1) (by
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, hX, map_one])
  exact ⟨ψ, hD, hXψ, fun c => hC c⟩

/-- The law a generator's value satisfies over `φ` (ADR 0008's `StepLaw` over `K`). -/
def StepLawK {k : ℕ} (T : TowerK K k) (φ : LvlK K k →+* L) : StepK K k → L → Prop
  | .log u _, y => y′ = φ (T.D u) / φ u
  | .exp b, y => y ≠ 0 ∧ y′ = φ (T.D b) * y

section Transcendence

variable {k : ℕ} (T : TowerK K k) (φ : LvlK K k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′)

/-- `t − v` constant on a regular `log` step is impossible (the constant is not in `K`). -/
theorem not_log_antiderivativeK {u : LvlK K k} (hu : u ≠ 0)
    (hT : IsRegularTowerK (T.snoc (.log u hu))) (v : LvlK K k) (hv : T.D v = T.D u / u) :
    False := by
  have hc : (T.snoc (.log u hu)).D (LvlK.t k - LvlK.up v) = 0 := by
    rw [map_sub, TowerK.D_log_t, TowerK.D_up, hv, sub_self]
  obtain ⟨c, hc'⟩ := hT _ hc
  apply LvlK.t_ne_up (v + LvlK.cst k c)
  rw [map_add, LvlK.up_cst, ← hc']
  ring

/-- `tᵈ / a` constant on a regular `exp` step (`d ≥ 1`, `a ≠ 0`) is impossible. -/
theorem not_exp_powerK {b : LvlK K k} (hT : IsRegularTowerK (T.snoc (.exp b))) (d : ℕ)
    (hd : 0 < d) (a : LvlK K k) (ha : a ≠ 0) (haD : T.D a = (d : LvlK K k) * T.D b * a) :
    False := by
  set t := LvlK.t (K := K) k
  have hua : LvlK.up a ≠ 0 := by
    rw [← map_zero (LvlK.up (K := K) (n := k))]; exact LvlK.up_injective.ne ha
  have hc : (T.snoc (.exp b)).D (t ^ d / LvlK.up a) = 0 := by
    rw [Derivation.leibniz_div, Derivation.leibniz_pow, TowerK.D_exp_t, TowerK.D_up, haD]
    simp only [map_mul, map_natCast, smul_eq_mul]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  obtain ⟨c, hc'⟩ := hT _ hc
  have htd : t ^ d = LvlK.up (LvlK.cst k c * a) := by
    rw [map_mul, LvlK.up_cst, ← hc', div_mul_cancel₀ _ hua]
  exact t_zpow_ne_upK (m := (d : ℤ)) (by exact_mod_cast hd.ne') _ (by rw [zpow_natCast]; exact htd)

include hφ in
/-- **The new value is transcendental over the level below** (no hypothesis on `L`'s
constants). -/
theorem stepLawK_transcendental (s : StepK K k) (hT : IsRegularTowerK (T.snoc s)) (y : L)
    (hy : StepLawK T φ s y) :
    letI : Algebra (LvlK K k) L := φ.toAlgebra
    Transcendental (LvlK K k) y := by
  let _ : Algebra (LvlK K k) L := φ.toAlgebra
  let _ : Differential (LvlK K k) := ⟨T.D⟩
  have _ : DifferentialAlgebra (LvlK K k) L := ⟨fun a => (hφ a).symm⟩
  intro halg
  have hint : IsIntegral (LvlK K k) y := halg.isIntegral
  cases s with
  | log u hu =>
    have h : y′ = algebraMap (LvlK K k) L (T.D u / u) := by
      rw [hy, map_div₀]; rfl
    obtain ⟨v, hv⟩ := Risch.Build.s3_log_core y hint _ h
    exact not_log_antiderivativeK T hu hT v hv
  | exp b =>
    obtain ⟨hy0, hy'⟩ := hy
    obtain ⟨d, a, hd, ha, haD⟩ := Risch.Build.s3_exp_core y hint hy0 (T.D b) hy'
    exact not_exp_powerK T hT d hd a ha haD

end Transcendence

/-- **K10 (ADR 0018, signed off 2026-11-11).** The embedding lemma over `K`: over a tower that
stays regular (over `K`), a lawful value of the new generator extends a differential embedding by
one level. Nothing is assumed about `L`'s constants. -/
theorem extend_stepK {k : ℕ} (T : TowerK K k) (s : StepK K k) (hT : IsRegularTowerK (T.snoc s))
    (φ : LvlK K k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′) (y : L) (hy : StepLawK T φ s y) :
    ∃ ψ : LvlK K (k + 1) →+* L, (∀ a, ψ ((T.snoc s).D a) = (ψ a)′) ∧
      (∀ a, ψ (LvlK.up a) = φ a) ∧ ψ (LvlK.t k) = y := by
  let _ : Algebra (LvlK K k) L := φ.toAlgebra
  let _ : Differential (LvlK K k) := ⟨T.D⟩
  have _ : DifferentialAlgebra (LvlK K k) L := ⟨fun a => (hφ a).symm⟩
  have htr : Transcendental (LvlK K k) y := stepLawK_transcendental T φ hφ s hT y hy
  cases s with
  | log u hu =>
    obtain ⟨ψ, hD, hC, hX⟩ := Risch.Build.exists_fracLift y htr
      (CompPoly.CPolynomial.C (T.D u / u)) (by
        rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, hy, map_div₀]; rfl)
    exact ⟨ψ, hD, hC, hX⟩
  | exp b =>
    obtain ⟨ψ, hD, hC, hX⟩ := Risch.Build.exists_fracLift y htr
      (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X) (by
        rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
          CompPoly.CPolynomial.X_toPoly, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hy.2]
        rfl)
    exact ⟨ψ, hD, hC, hX⟩

end Risch.M2I
