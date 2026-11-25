import Risch.TB.Spec2

/-!
# ADR 0055, stage 1: TB-S2, the specialization theorem

With a descent and without witness generators, at the actual values, the tower over `K₀` has a
differential embedding sending the top value over `K₀` to `e₀`'s evaluation. The embedding `ρ` is
built over the regular tower `T₀` with ADR 0018's K10 (`extend_stepK`), each generator sent to the
value TB-S2a's specialization gives the walk's generator; it agrees with that specialization
through `mapF ι` on every element (`ρ` is injective, so every denominator's value is a unit of the
local subring). The steps match by `towEq`, whose `w`s are compared through `mapF` commuting with
the derivations (`TowerK.mapF_D`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog zcomb zprod map_zcomb map_zprod)
open scoped Differential
open Polynomial

universe u

set_option linter.unusedSectionVars false

/-! ## The coefficient map commutes with the derivations -/

section MapDeriv

variable {A B : Type} [Field A] [Field B]

/-- On `RatFunc`: the coefficient map of a derivation-compatible hom commutes with the monomial
derivations. -/
theorem ratFuncMap_monomialDeriv [Differential A] [Differential B] (φ : A →+* B)
    (hφ : ∀ a, φ a′ = (φ a)′) (w : RatFunc A) (f : RatFunc A) :
    ratFuncMap φ (monomialDeriv w f) = monomialDeriv (ratFuncMap φ w) (ratFuncMap φ f) := by
  have hmc : ∀ p : A[X], (Differential.mapCoeffs p).map φ = Differential.mapCoeffs (p.map φ) := by
    intro p; ext i; simp [Differential.coeff_mapCoeffs, hφ]
  have hpd : ∀ p : A[X], ratFuncMap φ (monomialPolyDeriv w p) =
      monomialPolyDeriv (ratFuncMap φ w) (p.map φ) := by
    intro p
    simp only [monomialPolyDeriv, map_add, map_mul, ratFuncMap_algebraMap, hmc,
      Polynomial.derivative_map]
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    have hq' : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
    rw [monomialDeriv_mk, RatFunc.mk_eq_div, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap,
      ← RatFunc.mk_eq_div, monomialDeriv_mk, monomialDerivAux, monomialDerivAux]
    simp only [map_div₀, map_sub, map_mul, map_pow, ratFuncMap_algebraMap, hpd]

/-- On `Frac`. -/
theorem Frac.mapF_derivation [DecidableEq A] [DecidableEq B] [Differential A] [Differential B]
    (φ : A →+* B) (hφ : ∀ a, φ a′ = (φ a)′) (tp : Poly A) (tp' : Poly B)
    (htp : Frac.tpRF tp' = ratFuncMap φ (Frac.tpRF tp)) (f : Frac A) :
    Frac.mapF φ (Frac.derivation tp f) = Frac.derivation tp' (Frac.mapF φ f) :=
  Frac.toRF_injective (by
    rw [Frac.toRF_mapF, Frac.toRF_derivation, Frac.toRF_derivation, Frac.toRF_mapF,
      ratFuncMap_monomialDeriv φ hφ, htp])

end MapDeriv

section TowerMap

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

/-- `LvlK.mapF` as a ring hom. -/
noncomputable def LvlK.mapRH (φ : K →+* K') : (n : ℕ) → LvlK K n →+* LvlK K' n
  | 0 => Frac.mapRingHom φ
  | n + 1 => Frac.mapRingHom (LvlK.mapRH φ n)

theorem LvlK.mapRH_coe (φ : K →+* K') : ∀ n, ⇑(LvlK.mapRH φ n) = LvlK.mapF φ n
  | 0 => rfl
  | n + 1 => by
    show Frac.mapF (LvlK.mapRH φ n) = Frac.mapF (LvlK.mapF φ n)
    rw [LvlK.mapRH_coe φ n]

theorem LvlK.mapF_injective (φ : K →+* K') (n : ℕ) : Function.Injective (LvlK.mapF φ n) := by
  rw [← LvlK.mapRH_coe]; exact (LvlK.mapRH φ n).injective

theorem LvlK.mapF_up (φ : K →+* K') (n : ℕ) (a : LvlK K n) :
    LvlK.mapF φ (n + 1) (LvlK.up a) = LvlK.up (LvlK.mapF φ n a) := by
  show Frac.mapF (LvlK.mapF φ n) (Frac.C a) = Frac.C (LvlK.mapF φ n a)
  rw [← LvlK.mapRH_coe]; exact Frac.mapF_C _ a

theorem LvlK.mapF_t (φ : K →+* K') (n : ℕ) : LvlK.mapF φ (n + 1) (LvlK.t n) = LvlK.t n := by
  show Frac.mapF (LvlK.mapF φ n) Frac.X = Frac.X
  rw [← LvlK.mapRH_coe]; exact Frac.mapF_X _

theorem TowerK.mapF_log (φ : K →+* K') {n : ℕ} (T : TowerK K n) (u : LvlK K n) (hu : u ≠ 0) :
    TowerK.mapF φ (T.snoc (.log u hu)) =
      (TowerK.mapF φ T).snoc (.log (LvlK.mapF φ n u)
        (fun h => hu (LvlK.mapF_injective φ n (h.trans (by rw [← LvlK.mapRH_coe, map_zero]))))) := by
  have hne : LvlK.mapF φ n u ≠ 0 := fun h =>
    hu (LvlK.mapF_injective φ n (h.trans (by rw [← LvlK.mapRH_coe, map_zero])))
  simp only [TowerK.mapF, dif_neg hne]

/-- **The coefficient map commutes with the tower's derivation** (as a ring hom). -/
theorem TowerK.mapRH_D (φ : K →+* K') : ∀ {n : ℕ} (T : TowerK K n) (a : LvlK K n),
    LvlK.mapRH φ n (T.D a) = (TowerK.mapF φ T).D (LvlK.mapRH φ n a)
  | 0, .base, a => by
    let _ : Differential K := ⟨0⟩
    let _ : Differential K' := ⟨0⟩
    show Frac.mapF φ (Frac.derivation (CompPoly.CPolynomial.C 1) a) =
      Frac.derivation (CompPoly.CPolynomial.C 1) (Frac.mapF φ a)
    refine Frac.mapF_derivation φ (fun c => ?_) _ _ ?_ a
    · show φ ((0 : Derivation ℤ K K) c) = (0 : Derivation ℤ K' K') (φ c)
      simp
    · simp [Frac.tpRF, ratFuncMap_algebraMap]
  | _, .snoc T (.log u hu), a => by
    rw [TowerK.mapF_log]
    let _ : Differential (LvlK K _) := ⟨T.D⟩
    let _ : Differential (LvlK K' _) := ⟨(TowerK.mapF φ T).D⟩
    have hφ : ∀ b, LvlK.mapRH φ _ b′ = (LvlK.mapRH φ _ b)′ := fun b => TowerK.mapRH_D φ T b
    show Frac.mapF (LvlK.mapRH φ _) _ = _
    refine Frac.mapF_derivation (LvlK.mapRH φ _) hφ _ _ ?_ a
    simp only [Frac.tpRF, CompPoly.CPolynomial.C_toPoly, ratFuncMap_algebraMap, Polynomial.map_C,
      map_div₀]
    rw [TowerK.mapRH_D φ T u, ← congrFun (LvlK.mapRH_coe φ _) u]
  | _, .snoc T (.exp b), a => by
    let _ : Differential (LvlK K _) := ⟨T.D⟩
    let _ : Differential (LvlK K' _) := ⟨(TowerK.mapF φ T).D⟩
    have hφ : ∀ c, LvlK.mapRH φ _ c′ = (LvlK.mapRH φ _ c)′ := fun c => TowerK.mapRH_D φ T c
    show Frac.mapF (LvlK.mapRH φ _) _ = _
    refine Frac.mapF_derivation (LvlK.mapRH φ _) hφ _ _ ?_ a
    simp only [Frac.tpRF, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.X_toPoly, ratFuncMap_algebraMap, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
    rw [TowerK.mapRH_D φ T b, ← congrFun (LvlK.mapRH_coe φ _) b]

theorem TowerK.mapF_D (φ : K →+* K') {n : ℕ} (T : TowerK K n) (a : LvlK K n) :
    LvlK.mapF φ n (T.D a) = (TowerK.mapF φ T).D (LvlK.mapF φ n a) := by
  rw [← LvlK.mapRH_coe]; exact TowerK.mapRH_D φ T a

end TowerMap

end Risch.TB
