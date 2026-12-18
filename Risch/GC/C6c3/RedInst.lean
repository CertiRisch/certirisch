import Risch.GC.C6c3.Defs
import Risch.GC.C6.C5c.RedInst

/-!
# ADR 0065 C6c-3, S1: the reduced curve's instances

Behind `goodRedCK`, C6-7c's `goodRedCK_sound` gives the reduced certificate's absolute irreducibility (over
`𝔽̄_p[x][y]`) and `goodRedCK_data` the reduced `checkMax`. A monic polynomial irreducible after the map to `𝔽̄_p` is
irreducible over `𝔽_p[x]` (`Monic.irreducible_of_irreducible_map`), hence over `𝔽_p(x)` (Gauss); separability is
L0 (`isSeparable_of_checkMax`, any characteristic). Over `𝔽̄_p` these are C6-7c's `fact_redCurveK`, `sep_redCurveK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Ord

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem)
open Risch.GC.C5c.OverK (redCurveK redDivK)
open Risch.GC.C5c (Kbar)

section Red

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]
variable (R : DegOnePrime K) [Fact R.p.Prime]

/-- **C6c-3-S1 `redInst`.** Behind `goodRedCK` and `p ∤ n`, the reduced curve is irreducible and separable over `𝔽_p`
and over `𝔽̄_p` (`irreducible_of_checkAccept`, `accept_sound_any` on the reduced certificate; `n ≠ 0` in `𝔽_p`
makes `∂F̄/∂y ≠ 0`). This discharges the instance arguments of `torsion_iff_red_C_K`/`_ext` too. -/
theorem redInst (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (C0 : Curve (ZMod R.p)) (hC0 : Risch.GC.C6.redCK R C = some C0)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (hpn : C.n % R.p ≠ 0) :
    Irreducible C0.toPolyK ∧ Algebra.IsSeparable (RatFunc (ZMod R.p)) (FF C0) ∧
      Irreducible (redCurveK R C).toPolyK ∧ Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C)) := by
  obtain ⟨C', B', mc', hC', -, -, hirr, -⟩ := Risch.GC.C5c.OverK.goodRedCK_sound R C B mc Bi mci δ hgood
  obtain ⟨C'', B'', mc'', hC'', -, -, hmax⟩ := Risch.GC.C5c.OverK.goodRedCK_data R C hgood
  rw [hC0, Option.some.injEq] at hC' hC''
  subst hC' hC''
  have h1 : Irreducible C0.toPoly :=
    Polynomial.Monic.irreducible_of_irreducible_map
      (Polynomial.mapRingHom (algebraMap (ZMod R.p) (AlgebraicClosure (ZMod R.p)))) _ (Risch.GC.K.toPoly_monic _) hirr
  have hirr0 : Irreducible C0.toPolyK :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (Risch.GC.K.toPoly_monic _)).1 h1
  have : Fact (Irreducible C0.toPolyK) := ⟨hirr0⟩
  have : Fact (Irreducible (redCurveK R C).toPolyK) := ⟨Risch.GC.C5c.OverK.fact_redCurveK R C hgood⟩
  exact ⟨hirr0, Risch.GC.K.isSeparable_of_checkMax C0 B'' mc'' hmax, Risch.GC.C5c.OverK.fact_redCurveK R C hgood,
    Risch.GC.C5c.OverK.sep_redCurveK R C hgood⟩

end Red

end Risch.GC.C6c.Ord
