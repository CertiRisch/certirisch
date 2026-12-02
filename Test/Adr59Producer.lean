import Risch.Roots.Producer

/-!
# ADR 0059 Part P: `dynR` (R-D17), conservativity (R-S15), `DynLikeR` (R-S16a, R-S16b), R-S18

Over `K₀ = ℚ` with `ℚ`'s root system (the base stage's form, `@dynR K₀ K₀ (selfConst K₀) F`; the
zero-derivation row of §10.2).
-/

namespace Risch.Roots.T59P
open CompPoly Risch Risch.S2 Risch.Roots

/-- The same elements, as sets. -/
def sameSet {K : Type} [DecidableEq K] (l m : List K) : Bool :=
  l.length == m.length && l.all (· ∈ m) && m.all (· ∈ l)

abbrev dQ : FactorProducer ℚ ℚ := @FactorProducer.dynR ℚ _ _ ℚ _ _ (selfConst ℚ) rootFinderQ
def Z : Poly ℚ := CPolynomial.X

-- `dynR`'s roots: the finder's, without `0`
#guard sameSet (dQ.roots (Z * (Z - 1) * (Z + CPolynomial.C (1 / 2)))) [1, -1 / 2]
#guard dQ.roots (Z * Z + 1) == []
-- R-S15: with the empty finder, `dynR` is `dyn` (and proposes nothing)
example : @FactorProducer.dynR ℚ _ _ ℚ _ _ (selfConst ℚ) (RootFinder.empty ℚ) =
    @FactorProducer.dyn ℚ _ _ ℚ _ _ (selfConst ℚ) := dynR_empty ℚ ℚ
#guard (@FactorProducer.dynR ℚ _ _ ℚ _ _ (selfConst ℚ) (RootFinder.empty ℚ)).roots (Z * (Z - 1)) == []
-- the rest of the producer is `dyn`'s
#guard dQ.sqfree (Z * Z * (Z - 1)) == (@FactorProducer.dyn ℚ _ _ ℚ _ _ (selfConst ℚ)).sqfree (Z * Z * (Z - 1))
-- R-S16b at the base stage
example : DynLikeR (RingHom.id ℚ) dQ := @dynLikeR_dynR ℚ _ _ ℚ _ _ (selfConst ℚ) _ selfConst_lawful _
-- R-S18: `rest` does not depend on the roots' order
#guard CPolynomial.divR (Z * (Z - 1) * (Z - 2)) (linK [1, 2]) ==
  CPolynomial.divR (Z * (Z - 1) * (Z - 2)) (linK [2, 1])
example : CPolynomial.divR (Z * (Z - 1) * (Z - 2)) (linK [(1 : ℚ), 2]) =
    CPolynomial.divR (Z * (Z - 1) * (Z - 2)) (linK [2, 1]) :=
  divR_linK_perm _ (List.Perm.swap _ _ _)

end Risch.Roots.T59P
