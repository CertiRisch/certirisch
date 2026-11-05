import Risch.P11b.Spec.LogDeriv3Spec
import Risch.Exp.Spec.ExpPoly
import Risch.Exp.Spec.DerivExpSpec
import Risch.Exp.Spec.BaseDecided

/-!
# P11b: P9b never fails on a regular tower (S8b, `logDeriv3_ne_none`)

`logDeriv3`'s `none` exits: `stripL` failing (never: `stripG_ne_none`), the base level's
`logDerivO` (never, as in `BaseDecided`), and the re-check of a `yes`:
* at a log level, `z = z₀·z₁` with `Dz₀/z₀` the remainder (`ld_log_check`);
* at an exp level, `z = w·tˢ·z₁` with the oracle's `yes` (`ld_exp_check`; an `OracleCorrectAll`
  `yes` is exact on a regular tower).
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Exp.OracleSpec
open scoped Differential

set_option linter.unusedSectionVars false

section Checks

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- `D(tˢ) = s·η₀·tˢ` in `Frac K` at an exp level. -/
theorem fracX_zpow_deriv (η₀ : K) (s : ℤ) :
    Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) (Frac.X ^ s) =
      Frac.C ((s : K) * η₀) * Frac.X ^ s := by
  apply Frac.toRF_injective
  have hXs : Frac.toRF ((Frac.X : Frac K) ^ s) = RatFunc.X ^ s := by
    rw [← Frac.toRFHom_apply, map_zpow₀, Frac.toRFHom_apply, Frac.toRF_X]
  have hR : Frac.toRF (Frac.C ((s : K) * η₀) * (Frac.X : Frac K) ^ s) =
      RatFunc.C ((s : K) * η₀) * RatFunc.X ^ s := by
    rw [← Frac.toRFHom_apply, map_mul, Frac.toRFHom_apply, Frac.toRFHom_apply, Frac.toRF_C, hXs]
  rw [toRF_derivX, hXs, hR, deriv_X_zpow, RatFunc.algebraMap_eq_C]

/-- A polynomial of degree `0`, as a fraction, is its constant. -/
theorem ofP_deg0 (r : Poly K) (hdeg : r.natDegree = 0) : Run.ofP r = Frac.C (r.coeff 0) := by
  apply Frac.toRF_injective
  have h0 : (CompPoly.CPolynomial.toPoly r).natDegree = 0 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hdeg
  rw [Risch.Run.toRF_ofP, Frac.toRF_C, Polynomial.eq_C_of_natDegree_eq_zero h0,
    RatFunc.algebraMap_C, CompPoly.CPolynomial.coeff_toPoly]

/-- **The log-level `yes` re-check passes**: `z = z₀·z₁` with `Dz₀/z₀ = r` and
`α − Dz₁/z₁ = r` gives `α = Dz/z`. -/
theorem ld_log_check (tp : Poly K) (α z₁ : Frac K) (r : Poly K) (hz₁ : z₁ ≠ 0)
    (hr' : α - Frac.derivation tp z₁ / z₁ = Run.ofP r) (hdeg : r.natDegree = 0) (z₀ : K)
    (hz₀ : z₀ ≠ 0) (hrz : r.coeff 0 = z₀′ / z₀) :
    Frac.C z₀ * z₁ ≠ 0 ∧
      α = Frac.derivation tp (Frac.C z₀ * z₁) / (Frac.C z₀ * z₁) := by
  have hC : (Frac.C z₀ : Frac K) ≠ 0 := (map_ne_zero Frac.C).mpr hz₀
  refine ⟨mul_ne_zero hC hz₁, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Frac.derivation_C]
  rw [ofP_deg0 r hdeg, hrz] at hr'
  have hCd : Frac.C (z₀′ / z₀) = Frac.C (z₀′) / Frac.C z₀ := map_div₀ Frac.C _ _
  rw [hCd] at hr'
  have hα : α = Frac.C z₀′ / Frac.C z₀ + Frac.derivation tp z₁ / z₁ := by rw [← hr']; ring
  rw [hα]
  field_simp
  ring

/-- **The exp-level `yes` re-check passes**: `z = w·tˢ·z₁` with `r = s·η₀ + Dw/w` and
`α − Dz₁/z₁ = r` gives `α = Dz/z`. -/
theorem ld_exp_check (η₀ : K) (α z₁ : Frac K) (r : Poly K) (hz₁ : z₁ ≠ 0)
    (hr' : α - Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) z₁ / z₁ =
      Run.ofP r) (hdeg : r.natDegree = 0) (s : ℤ) (w : K) (hw : w ≠ 0)
    (hrw : r.coeff 0 = (s : K) * η₀ + w′ / w) :
    Frac.C w * Frac.X ^ s * z₁ ≠ 0 ∧
      α = Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
        (Frac.C w * Frac.X ^ s * z₁) / (Frac.C w * Frac.X ^ s * z₁) := by
  set D := Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)
  have hC : (Frac.C w : Frac K) ≠ 0 := (map_ne_zero Frac.C).mpr hw
  have hX : (Frac.X : Frac K) ≠ 0 := fun h => by
    have := congrArg Frac.toRF h
    rw [Frac.toRF_X] at this
    exact RatFunc.X_ne_zero (this.trans (by
      rw [← Frac.toRFHom_apply, map_zero]))
  have hXs : (Frac.X : Frac K) ^ s ≠ 0 := zpow_ne_zero _ hX
  refine ⟨mul_ne_zero (mul_ne_zero hC hXs) hz₁, ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Frac.derivation_C, fracX_zpow_deriv]
  rw [ofP_deg0 r hdeg, hrw, map_add, map_div₀, map_mul, map_intCast] at hr'
  have hα : α = (s : Frac K) * Frac.C η₀ + Frac.C w′ / Frac.C w + D z₁ / z₁ := by
    rw [← hr']; ring
  rw [hα, map_mul, map_intCast]
  field_simp
  ring

end Checks

/-- **S8b: P9b never fails on a regular tower** (review M-1; statements v4
`logDeriv3_ne_none`). -/
theorem logDeriv3_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) :
    ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ α : Lvl n, logDeriv3 orc T α ≠ none
  | 0, .base, _, α => by
    let _ : Differential ℚ := ⟨0⟩
    have hs := stripG_ne_none OracleSpec.ratLawful (CompPoly.CPolynomial.C 1) (ofL0 α)
    have e : strip0 α = stripG (CompPoly.CPolynomial.C 1) (ofL0 α) := by unfold strip0; rfl
    simp only [logDeriv3, logDerivO, e]
    rcases h : stripG (CompPoly.CPolynomial.C 1) (ofL0 α) with _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · obtain ⟨hz₁, hr⟩ := OracleSpec.stripG_some _ h
      dsimp only
      split_ifs with hr0 hcond
      · simp
      · simp
      · exfalso
        apply hcond
        refine ⟨hz₁, ?_⟩
        rw [not_not.mp hr0, OracleSpec.ofP_zero', sub_eq_zero] at hr
        exact hr
  | _, .snoc T' (.log u hu), hreg, α => by
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    have hreg' := IsRegularTower.of_snoc hreg
    have e : stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
        stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := by unfold stripL; rfl
    have hs := stripG_ne_none (lvlToRat_lawful _) (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α)
    simp only [logDeriv3, e]
    rcases h : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have ih := logDeriv3_ne_none orc hc T' hreg' (r.coeff 0)
        have hspec := logDeriv3_spec orc hc T' hreg' (r.coeff 0)
        rcases hb : logDeriv3 orc T' (r.coeff 0) with _ | ⟨ans, qs⟩
        · exact absurd hb ih
        cases ans with
        | yes z₀ =>
          rw [hb] at hspec
          obtain ⟨hz₀, hrz⟩ := hspec
          obtain ⟨hz₁, hr'⟩ := stripG_some _ h
          have hck := ld_log_check (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) z₁ r hz₁ hr'
            (by omega) z₀ hz₀ hrz
          dsimp only
          split_ifs with hcond
          · simp
          · exact absurd hck hcond
        | no => simp
  | _, .snoc T' (.exp b0), hreg, α => by
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    have hreg' := IsRegularTower.of_snoc hreg
    have hη := not_radical_of_regular_exp T' b0 hreg
    have e : stripL T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) α =
        stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL α) := by
      unfold stripL; rfl
    have hs := stripG_ne_none (lvlToRat_lawful _)
      (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL α)
    simp only [logDeriv3, e]
    rcases h : stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL α) with
      _ | _ | ⟨z₁, r⟩
    · exact absurd h hs
    · simp
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have hco := hc T' hreg' (T'.D b0) (r.coeff 0) hη
        dsimp only at hco
        rcases hans : orc T' (T'.D b0) (r.coeff 0) with ⟨s, w⟩ | _ | _
        · rw [hans] at hco
          obtain ⟨hw, hrw⟩ := hco
          obtain ⟨hz₁, hr'⟩ := stripG_some _ h
          have hck := ld_exp_check (T'.D b0) (ofL α) z₁ r hz₁ hr' (by omega) s w hw hrw
          dsimp only
          split_ifs with hcond
          · simp
          · exact absurd hck hcond
        · simp
        · simp

end Risch.P11b
