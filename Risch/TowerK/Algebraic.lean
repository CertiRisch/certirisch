import Risch.TowerK.Check

/-!
# `ConstCoords K` makes `K` algebraic over `ℚ` (ADR 0018, review L-3; S1)

`ConstCoords K` is an injective `ℚ`-linear map `K → ℚ^dim`, so `K` is finite-dimensional over `ℚ`,
hence algebraic. The statements of ADR 0018 keep their explicit `[Algebra.IsAlgebraic ℚ K]`
hypothesis (signed off unchanged); this instance discharges it for every `K` the run accepts.
The proof is the ADR 0018 review's (`constCoords_isAlgebraic`,
`~/scratch/review-adr18/lean/Probe/Tower.lean`), adopted with attribution.
-/

namespace Risch

/-- `ConstCoords K` gives `Algebra.IsAlgebraic ℚ K` (the ADR 0018 review's proof, L-3). -/
instance (priority := 100) constCoords_isAlgebraic (K : Type) [Field K] [CharZero K]
    [ConstCoords K] : Algebra.IsAlgebraic ℚ K := by
  let f : K →ₗ[ℚ] (Fin (ConstCoords.dim K) → ℚ) :=
    { toFun := ConstCoords.coords
      map_add' := ConstCoords.coords_add
      map_smul' := fun q a => by
        rw [Algebra.smul_def, eq_ratCast]; exact ConstCoords.coords_ratMul q a }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a h => ConstCoords.coords_eq_zero a h
  have : Module.Finite ℚ K := Module.Finite.of_injective f hinj
  exact Algebra.IsAlgebraic.of_finite ℚ K

end Risch
