import Risch.G0K.Param
import Risch.Monomial.Converse

/-!
# ADR 0012, stage S3: K1, K1′, K3 (signed off as at `5a759ea`)

* `toTK_hasGen`, `toTK_eval`: a source expression written in `t` names no generator, and is the
  source expression evaluated at `ρ(X)`, `ρ(Y)`.
* `identityK`: a passing certificate is the identity `g = v′ + Σ cᵢ·Gᵢ′/Gᵢ` in `K(t)`
  (`checkIntegral_sound`, through `toRK`).
* **K1** `rischG0K_sound`: for every producer and every realization, the answer holds (an
  `integral` answer: no steps, no generator, and the certificate's identity read through `ρ`).
* **K1′** `rischG0K_hasElementaryIntegral`: an `integral` answer gives an elementary integral.
* **K3** `rischG0K_refused_iff`: each refusal, exactly.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.G0K

open Risch Risch.G0 Polynomial
open scoped Differential Risch

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- A source expression written in `t` names no generator. -/
lemma toTK_hasGen {w : G0KWitness K} {e : XYExpr} {v : LvlK K 0} (he : toTK w e = some v) :
    e.hasGen = false := by
  induction e generalizing v with
  | x => rfl
  | y => rfl
  | gen i => cases he
  | rat q => rfl
  | add a b iha ihb =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    simp [XYExpr.hasGen, iha ha, ihb hb]
  | neg a iha =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    simp [XYExpr.hasGen, iha ha]
  | mul a b iha ihb =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    simp [XYExpr.hasGen, iha ha, ihb hb]
  | inv a iha =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at he
    obtain ⟨va, ha, -⟩ := he
    simp [XYExpr.hasGen, iha ha]
  | pow a k iha =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    simp [XYExpr.hasGen, iha ha]

/-- A source expression written in `t`, mapped by `φ`, is the expression evaluated at
`φ(X)`, `φ(Y)`. -/
theorem toTK_eval {w : G0KWitness K} {L : Type u} [Field L] (φ : LvlK K 0 →+* L) {x y : L}
    (hX : φ w.X = x) (hY : φ w.Y = y) (θ : ℕ → L) {e : XYExpr} {v : LvlK K 0}
    (he : toTK w e = some v) : e.eval x y θ = φ v := by
  induction e generalizing v with
  | x => cases he; exact hX.symm
  | y => cases he; exact hY.symm
  | gen i => cases he
  | rat q => cases he; simp [XYExpr.eval]
  | add a b iha ihb =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_add, ← iha ha, ← ihb hb]; rfl
  | neg a iha =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_neg, ← iha ha]; rfl
  | mul a b iha ihb =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, rfl⟩ := he
    rw [map_mul, ← iha ha, ← ihb hb]; rfl
  | inv a iha =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at he
    obtain ⟨va, ha, he⟩ := he
    split_ifs at he with h0
    cases he
    rw [map_inv₀, ← iha ha]; rfl
  | pow a k iha =>
    simp only [toTK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨va, ha, rfl⟩ := he
    rw [map_pow, ← iha ha]; rfl

/-- `d/dt` on `K(t)` is `ratDerivation` on `RatFunc K`. -/
lemma toRK_D (g : LvlK K 0) :
    letI : Differential K := ⟨0⟩
    haveI : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
    toRK ((TowerK.base : TowerK K 0).D g) = (toRK g)′ := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  have hD : Frac.toRF ((TowerK.base : TowerK K 0).D g) =
      monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1)) (Frac.toRF (show Frac K from g)) :=
    Frac.toRF_derivation _ _
  rw [Frac.tpRF_C, map_one] at hD
  change Frac.toRF _ = ratDeriv (Frac.toRF (show Frac K from g))
  rw [hD, ← monomialDerivation_apply, monomialDerivation_one]
  rfl

lemma toRK_ofRatFnK (v : RatFn K) : toRK (ofRatFnK v) = v.toRatFunc := Frac.toRF_mk v

lemma toRK_ofPolyK (p : Poly K) :
    toRK (ofPolyK p) = algebraMap K[X] (RatFunc K) p.toPoly := by
  change Frac.toRF (Frac.ofP p) = _
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly]

/-- A passing certificate is the identity `g = v′ + Σ cᵢ·Gᵢ′/Gᵢ` in `K(t)`. -/
theorem identityK {g : LvlK K 0} {ic : IntegralCert K}
    (hi : checkIntegral (show Frac K from g).1 ic = true) :
    g = (TowerK.base : TowerK K 0).D (ofRatFnK ic.v) +
      (ic.logs.map fun cG => LvlK.const cG.1 *
        ((TowerK.base : TowerK K 0).D (ofPolyK cG.2) / ofPolyK cG.2)).sum := by
  let _ : Differential K := ⟨0⟩
  have : Fact (∀ c : K, c′ = 0) := ⟨fun _ => rfl⟩
  obtain ⟨h, -⟩ := checkIntegral_sound hi
  apply toRK_injective
  rw [map_add, map_list_sum, List.map_map, toRK_D, toRK_ofRatFnK]
  refine h.trans ?_
  congr 2
  apply List.map_congr_left
  intro cG _
  simp only [Function.comp_apply, map_mul, map_div₀, toRK_const, toRK_D, toRK_ofPolyK]
  rfl

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- An `integral` answer holds, for any witness that passes the three checks. -/
theorem holds_integral [Algebra.IsAlgebraic ℚ K] {inp : G0KInput K} {w : G0KWitness K}
    (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true) {ic : IntegralCert K}
    (hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true)
    (R : OrigRealizationK inp C L) : (G0KResult.integral w hc hs ic hi).Holds R := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  simp only [checkSrcK, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hs
  obtain ⟨hsteps, htk⟩ := hs
  obtain ⟨h1, h2, h3⟩ := checkParamK_sound hc R
  have hcr := chain_ruleK R.ρ (deriv_const_eq_zero R.ρ)
  refine ⟨hsteps, toTK_hasGen htk, ?_⟩
  set s := (R.ρ (LvlK.x 0))′
  calc R.srcVal inp.src.f = R.ρ inp.f := toTK_eval R.ρ h1 h2 _ htk
    _ = R.ρ (gOfK inp w) * s := by rw [gOfK, map_mul, mul_assoc, h3, mul_one]
    _ = _ := by
      rw [identityK hi, map_add, map_list_sum, List.map_map, add_mul, ← List.sum_map_mul_right,
        ← hcr]
      congr 2
      apply List.map_congr_left
      intro cG _
      simp only [Function.comp_apply, map_mul, map_div₀, Differential.logDeriv, hcr]
      ring

/-- **K1 (soundness), for every producer** (ADR 0012, signed off). -/
theorem rischG0K_sound [Algebra.IsAlgebraic ℚ K] (prod : G0KInput K → Option (G0KWitness K))
    (inp : G0KInput K) (R : OrigRealizationK inp C L) : (rischG0K prod inp).Holds R := by
  unfold rischG0K
  split
  · trivial
  · rename_i w _
    split_ifs with hc hs
    · split
      · trivial
      · split_ifs with hi
        · exact holds_integral hc hs hi R
        · trivial
    · trivial
    · trivial

/-- **K1′ (corollary)** (ADR 0012, signed off). -/
theorem rischG0K_hasElementaryIntegral [Algebra.IsAlgebraic ℚ K] [CharZero L]
    (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) (R : OrigRealizationK inp C L)
    {w : G0KWitness K} {hc : checkParamK inp w = true} {hs : checkSrcK inp w = true}
    {ic : IntegralCert K} {hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true}
    (h : rischG0K prod inp = .integral w hc hs ic hi) :
    HasElementaryIntegral L (R.srcVal inp.src.f) := by
  have hH := rischG0K_sound prod inp R
  rw [h] at hH
  obtain ⟨-, -, hid⟩ := hH
  apply hasElementaryIntegral_of_liouville
  refine ⟨Fin ic.logs.length, inferInstance, fun i => R.ρ (LvlK.const ic.logs[i.1].1),
    fun i => deriv_const_eq_zero R.ρ _, fun i => R.ρ (ofPolyK ic.logs[i.1].2),
    R.ρ (ofRatFnK ic.v), ?_⟩
  rw [hid, add_comm]
  congr 1
  exact (Fin.sum_univ_fun_getElem ic.logs
    (fun cG => R.ρ (LvlK.const cG.1) * Differential.logDeriv (R.ρ (ofPolyK cG.2)))).symm

/-- **K3 (refusals, exactly)** (ADR 0012, signed off). -/
theorem rischG0K_refused_iff (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) :
    (rischG0K prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (rischG0K prod inp = .refused .certificateRejected ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = false) ∧
    (rischG0K prod inp = .refused .sourceMismatch ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = false) ∧
    (rischG0K prod inp = .refused .noIntegral ↔
      ∃ w, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = true ∧
        w.integral = none) ∧
    (rischG0K prod inp = .refused .integralRejected ↔
      ∃ w ic, prod inp = some w ∧ checkParamK inp w = true ∧ checkSrcK inp w = true ∧
        w.integral = some ic ∧ checkIntegral (show Frac K from gOfK inp w).1 ic = false) := by
  unfold rischG0K
  split
  · rename_i hp
    simp [hp]
  · rename_i w hp
    split_ifs with hc hs
    · split
      · rename_i hI
        simp_all
      · rename_i ic hI
        split_ifs with hi <;> simp_all
    · simp_all
    · simp_all

end Risch.G0K
