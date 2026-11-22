import Risch.AlgC.M1.ResAt
import Risch.Rational.NoInternalError

/-!
# ADR 0054 stage P5 (M1⁰): M1-S13⁰ `resZero_iff`

On `J = red inp`, `g = g₀ + g_up` with `g₀ = H₀′ + P₀ + A₀/D₀` (rational Hermite, `decompose`) and
`g_up = h′ + G/D` (`hermOf`). At a finite place through `(α, β)` the residue of `g` is
`e·(A₀(α)/D₀′(α) + G(α, β)/D′(α))` (each term only at a root); at a place over `∞` the `yᵏ` terms
(`k ≥ 1`) have none (`res_inf_y`) and the rest are derivatives once `A₀ = 0`. The residue polynomials'
product formulas (`rt_isMono_iff`, `rMath_isMono_iff`) turn monomiality into `A₀ = 0` at the roots of
`D₀` and `G = 0` over the roots of `D`; places through every point (`exists_dplace`) give the converse.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly
open scoped Differential Risch

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)
local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- **The rational part in a realization:** `g₀ = (Φ H₀)′ + (Φ ∫P₀)′ + A₀/D₀`. -/
lemma g0Val_decomp {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) (R : AlgReal J Ck L) :
    g0Val R = ((R.toG hS).Φ₀ (Risch.decompose (g0Fn J hd)).1.toRatFunc +
      (R.toG hS).Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn J hd)).2.1))))′ +
      R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.1))) / R.ψ (ι (mC (tp (Risch.decompose (g0Fn J hd)).2.2.2))) := by
  haveI : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  set G := R.toG hS
  obtain ⟨hf, -, -, -, -⟩ := Risch.decompose_spec (g0Fn J hd)
  have hΦψ : ∀ q : ℚ[X], G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) q) = R.ψ (ι (mC q)) := fun q => by
    rw [G.Φ₀_algebraMap, R.ψ_algebraMap, aeval_map_algebraMap]; rfl
  have hg0 : g0Val R = G.Φ₀ (g0Fn J hd).toRatFunc := by
    rw [g0Val, RatFn.toRatFunc_def, map_div₀, G.Φ₀_algebraMap, G.Φ₀_algebraMap]; rfl
  have hP : G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.decompose (g0Fn J hd)).2.1)) =
      (G.Φ₀ (algebraMap ℚ[X] (RatFunc ℚ) (tp (Risch.Poly.antideriv (Risch.decompose (g0Fn J hd)).2.1))))′ := by
    rw [← G.Φ₀_deriv]
    congr 1
    symm
    exact (Risch.ratDeriv_algebraMap _).trans (congrArg _ (Risch.derivative_antideriv _))
  rw [hg0, hf, map_add, map_add, map_div₀, G.Φ₀_deriv, map_add, hP, hΦψ, hΦψ]
  rw [hΦψ]

end Risch.AlgC.M1
