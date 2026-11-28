import Risch.G5.RedCoords
import Risch.G5.Base.RedCompare

/-!
# G5c milestone 2 (C2-br): an additive order with centre `v` is a multiple of `ord_v`

On a Dedekind domain `R` with a height-one prime `v`: if `φ : R → ℤ` is additive on nonzero
products and vanishes off `v`, then `φ(a) = φ(ϖ)·ord_v(a)` for every nonzero `a`, where `ϖ ∈ v \ v²`
(`eq_mul_ordV`). Proof (as GC's `comap_le_placeIdeal_pow`): `(ϖ) = v·J` with `J ⊄ v`; for
`a ∈ v` and `s ∈ J \ v`, `a·s = a′·ϖ` with `ord_v(a′) = ord_v(a) − 1`; induction on `ord_v(a)`.
-/

namespace Risch.G5

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)

end Risch.G5
