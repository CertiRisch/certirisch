import Risch.Build.EmbedCore
import Risch.Tower.Realization
import Risch.Tower.Uniqueness
import Risch.Monomial.Lift

/-!
# ADR 0008, S3: the embedding lemma

A differential embedding `φ : Lvl k →+* L` of a tower's level extends by one regular step to
any value `y ∈ L` with the step's law (`StepLaw`): `extend_step`. **Nothing is assumed about
`L`'s constants**: `y` is transcendental over `φ(Lvl k)` because an algebraic `y` would give, by
the minimal-polynomial argument (`s3_log_core`, `s3_exp_core`), a new constant of the regular
level `Lvl (k + 1)` (`t − v` for a log step, `tᵈ / a` for an exp step). The extension is the
lift `RatFunc (Lvl k) → L`, `X ↦ y` (`ratFuncLift`), composed with `Frac.toRFHom`. The base case
is `exists_base`: `X′ = 1` in characteristic 0 makes `x ↦ X` an embedding of `ℚ(x)`.

`StepLaw`, `exists_base` and `extend_step` are ADR 0008's signed-off text (2026-11-09).
-/

universe u

namespace Risch.Build

open Risch Polynomial
open scoped Differential

variable {L : Type u} [Field L] [Differential L]

/-- **ADR 0008 (signed off).** The law a generator's value must satisfy over `φ`. -/
def StepLaw {k : ℕ} (T : Tower k) (φ : Lvl k →+* L) : Step k → L → Prop
  | .log u _, y => y′ = φ (T.D u) / φ u
  | .exp b, y => y ≠ 0 ∧ y′ = φ (T.D b) * y

section Transcendence

variable {k : ℕ} (T : Tower k) (φ : Lvl k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′)

/-- `t − v` constant on a regular `log` step is impossible. -/
theorem not_log_antiderivative {u : Lvl k} (hu : u ≠ 0)
    (hT : IsRegularTower (T.snoc (.log u hu))) (v : Lvl k) (hv : T.D v = T.D u / u) : False := by
  have hc : (T.snoc (.log u hu)).D (Lvl.t k - Lvl.up v) = 0 := by
    rw [map_sub, Tower.D_log_t, Tower.D_up, hv, sub_self]
  obtain ⟨q, hq⟩ := hT _ hc
  apply Lvl.t_ne_up (v + (q : Lvl k))
  rw [map_add, map_ratCast, ← hq]
  ring

/-- `tᵈ / a` constant on a regular `exp` step (`d ≥ 1`, `a ≠ 0`) is impossible. -/
theorem not_exp_power {b : Lvl k} (hT : IsRegularTower (T.snoc (.exp b))) (d : ℕ) (hd : 0 < d)
    (a : Lvl k) (ha : a ≠ 0) (haD : T.D a = (d : Lvl k) * T.D b * a) : False := by
  set t := Lvl.t k
  have hua : Lvl.up a ≠ 0 := by
    rw [← map_zero (Lvl.up (n := k))]; exact Lvl.up_injective.ne ha
  have hc : (T.snoc (.exp b)).D (t ^ d / Lvl.up a) = 0 := by
    rw [Derivation.leibniz_div, Derivation.leibniz_pow, Tower.D_exp_t, Tower.D_up, haD]
    simp only [map_mul, map_natCast, smul_eq_mul]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  obtain ⟨q, hq⟩ := hT _ hc
  have htd : t ^ d = Lvl.up ((q : Lvl k) * a) := by
    rw [map_mul, map_ratCast, ← hq, div_mul_cancel₀ _ hua]
  let _ : Algebra (Lvl k) (Lvl (k + 1)) := (Lvl.up (n := k)).toAlgebra
  apply Lvl.transcendental_t k
  refine ⟨X ^ d - Polynomial.C ((q : Lvl k) * a), X_pow_sub_C_ne_zero hd _, ?_⟩
  rw [map_sub, map_pow, aeval_X, aeval_C, htd]
  exact sub_self _

include hφ in
/-- **The new value is transcendental over the level below** (no hypothesis on `L`'s
constants). -/
theorem stepLaw_transcendental (s : Step k) (hT : IsRegularTower (T.snoc s)) (y : L)
    (hy : StepLaw T φ s y) :
    letI : Algebra (Lvl k) L := φ.toAlgebra
    Transcendental (Lvl k) y := by
  let _ : Algebra (Lvl k) L := φ.toAlgebra
  let _ : Differential (Lvl k) := ⟨T.D⟩
  have _ : DifferentialAlgebra (Lvl k) L := ⟨fun a => (hφ a).symm⟩
  intro halg
  have hint : IsIntegral (Lvl k) y := halg.isIntegral
  cases s with
  | log u hu =>
    have h : y′ = algebraMap (Lvl k) L (T.D u / u) := by
      rw [hy, map_div₀]; rfl
    obtain ⟨v, hv⟩ := s3_log_core y hint _ h
    exact not_log_antiderivative T hu hT v hv
  | exp b =>
    obtain ⟨hy0, hy'⟩ := hy
    obtain ⟨d, a, hd, ha, haD⟩ := s3_exp_core y hint hy0 (T.D b) hy'
    exact not_exp_power T hT d hd a ha haD

end Transcendence

section Lift

variable {K : Type} [Field K] [DecidableEq K] [Differential K] [Algebra K L]
  [DifferentialAlgebra K L]

/-- **The extension.** A value `y` transcendental over `K` with `y′ = tp(y)` gives a differential
ring hom `Frac K → L` (for `Frac.derivation tp`), `X ↦ y`, extending `algebraMap K L`: the lift
`RatFunc K → L` (`ratFuncLift`, ADR 0004 T5) after `Frac.toRFHom`. Stated over any `K`, so the
base case at `K = ℚ` needs no instance search on `RatFunc ℚ` (whose two `ℚ`-algebra structures
are not definitionally equal). -/
theorem exists_fracLift (y : L) (htr : Transcendental K y) (tp : CompPoly.CPolynomial K)
    (hy : y′ = aeval y tp.toPoly) :
    ∃ ψ : Frac K →+* L, (∀ a, ψ (Frac.derivation tp a) = (ψ a)′) ∧
      (∀ c, ψ (Frac.C c) = algebraMap K L c) ∧ ψ Frac.X = y := by
  refine ⟨(ratFuncLift y htr).toRingHom.comp Frac.toRFHom, fun a => ?_, fun c => ?_, ?_⟩
  · change ratFuncLift y htr (Frac.toRF (Frac.derivation tp a)) =
      (ratFuncLift y htr (Frac.toRF a))′
    rw [Frac.toRF_derivation]
    have e : monomialDeriv (Frac.tpRF tp) (Frac.toRF a) =
        monomialDerivation (algebraMap (Polynomial K) (RatFunc K) tp.toPoly) (Frac.toRF a) := by
      rw [monomialDerivation_apply]; rfl
    rw [e]
    exact ratFuncLift_deriv y htr hy _
  · change ratFuncLift y htr (Frac.toRF (Frac.C c)) = _
    rw [Frac.toRF_C, ← RatFunc.algebraMap_C, ratFuncLift_algebraMap, aeval_C]
  · change ratFuncLift y htr (Frac.toRF Frac.X) = y
    rw [Frac.toRF_X, ratFuncLift_X]

end Lift

/-- **S3 (the embedding lemma; ADR 0008, signed off).** Over a tower that stays regular, a
lawful value of the new generator extends a differential embedding by one level. Nothing is
assumed about `L`'s constants. -/
theorem extend_step {k : ℕ} (T : Tower k) (s : Step k) (hT : IsRegularTower (T.snoc s))
    (φ : Lvl k →+* L) (hφ : ∀ a, φ (T.D a) = (φ a)′) (y : L) (hy : StepLaw T φ s y) :
    ∃ ψ : Lvl (k + 1) →+* L, (∀ a, ψ ((T.snoc s).D a) = (ψ a)′) ∧
      (∀ a, ψ (Lvl.up a) = φ a) ∧ ψ (Lvl.t k) = y := by
  let _ : Algebra (Lvl k) L := φ.toAlgebra
  let _ : Differential (Lvl k) := ⟨T.D⟩
  have _ : DifferentialAlgebra (Lvl k) L := ⟨fun a => (hφ a).symm⟩
  have htr : Transcendental (Lvl k) y := stepLaw_transcendental T φ hφ s hT y hy
  cases s with
  | log u hu =>
    obtain ⟨ψ, hD, hC, hX⟩ := exists_fracLift y htr (CompPoly.CPolynomial.C (T.D u / u)) (by
      rw [CompPoly.CPolynomial.C_toPoly, aeval_C, hy, map_div₀]; rfl)
    exact ⟨ψ, hD, hC, hX⟩
  | exp b =>
    obtain ⟨ψ, hD, hC, hX⟩ := exists_fracLift y htr
      (CompPoly.CPolynomial.C (T.D b) * CompPoly.CPolynomial.X) (by
        rw [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
          CompPoly.CPolynomial.X_toPoly, map_mul, aeval_C, aeval_X, hy.2]; rfl)
    exact ⟨ψ, hD, hC, hX⟩

/-- **S3a (the base; ADR 0008, signed off).** `X′ = 1` in characteristic 0 makes `x ↦ X` a
differential embedding of `ℚ(x)`. (`X` is transcendental over `ℚ`: an algebraic `X` would have
`1 = v′` for some `v ∈ ℚ`, `s3_log_core` with the zero derivation on `ℚ`.) -/
theorem exists_base [CharZero L] (X : L) (hX : X′ = 1) :
    ∃ φ : Lvl 0 →+* L, (∀ a, φ ((Tower.base : Tower 0).D a) = (φ a)′) ∧ φ (Lvl.x 0) = X := by
  let _ : Differential ℚ := ⟨0⟩
  have _ : DifferentialAlgebra ℚ L := ⟨fun q => by
    change (algebraMap ℚ L q)′ = algebraMap ℚ L 0
    rw [map_zero, eq_ratCast]; exact derivation_ratCast _ q⟩
  have htr : Transcendental ℚ X := by
    intro halg
    obtain ⟨v, hv⟩ := s3_log_core X halg.isIntegral (1 : ℚ) (by rw [hX, map_one])
    exact one_ne_zero (hv.symm.trans rfl)
  obtain ⟨ψ, hD, -, hXψ⟩ := exists_fracLift X htr (CompPoly.CPolynomial.C 1) (by
    rw [CompPoly.CPolynomial.C_toPoly, aeval_C, hX, map_one])
  exact ⟨ψ, hD, hXψ⟩

end Risch.Build
