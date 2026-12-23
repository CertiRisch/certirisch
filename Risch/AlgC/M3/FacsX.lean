import Risch.AlgC.M3.FibreBC3
import Risch.GK.BC.FacsX

/-!
# ADR 0060 stage S3: part A's base change of a fibre over `π = x` (general)

**General.** Over any `K`, `x` stays irreducible: `b2_facs Fs (mapP x) = [x]`, so part A's filter keeps
every factor of every place's `μ` (`b2_piOf … = x`), the `K`-places over `x` are all `(w, μₖ)`, and their
sum condition is the ℚ fibre's (`Σ_{μₖ ∣ μ} deg μₖ = deg μ`). Used for the fibre at infinity (`π = t`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField IsDedekindDomain
open scoped Risch.GK.BC.RatInst

namespace Risch.AlgC.M2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

local notation "tp" => CPolynomial.toPoly

lemma tp_mapP_pX : tp (mapP (K := K) pX) = X :=
  Risch.GK.BC.tp_mapP_pX (Rat.castHom K)

lemma mapP_pX_ne : mapP (K := K) pX ≠ 0 :=
  Risch.GK.BC.mapP_pX_ne (Rat.castHom K)

/-- **`x` stays irreducible over `K`.** -/
lemma b2_facs_pX (Fs : FactorSystem K) : b2_facs Fs (mapP pX) = [pXK] :=
  Risch.GK.BC.b2_facs_pX (Rat.castHom K) Fs

/-- The degrees of a squarefree monic polynomial's factors add up to its degree. -/
lemma sum_natDegree_facs (Fs : FactorSystem K) {g : Poly K} (hg : g ≠ 0) (hlc : g.leadingCoeff = 1)
    (hsq : Squarefree (tp g)) : ((b2_facs Fs g).map fun q => q.natDegree).sum = g.natDegree :=
  Risch.GK.BC.sum_natDegree_facs Fs hg hlc hsq

lemma sum_map_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum :=
  Risch.GK.BC.sum_map_flatMap_nat l f g

/-- **The sum condition over `x`:** the `K`-places of a checked ℚ fibre over `π = x` satisfy the ℚ
fibre's sum condition. -/
lemma b2_sum_pX (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K) {D : Curve}
    [Fact (Irreducible D.toPolyK)] {B : OrderBasis}
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ D B z.1 = true) (hπ : z.1.π = pX) :
    (((b2_H S Fs z pXK).map Prod.fst).map fun w => w.e * (w.μ.natDegree / (pXK : Poly K).natDegree)).sum =
      D.n :=
  Risch.GK.BC.b2_sum_pX (Rat.castHom K) S₀ S Fs z hlen hfw hπ

end Risch.AlgC.M2
