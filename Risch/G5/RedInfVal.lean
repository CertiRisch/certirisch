import Risch.G5.RedInfDeg
import Risch.K0.G5Compat

/-!
# G5c milestone 2 (C2-br): the infinite place (`gcd(n, deg f) = 1`)

* `vInf_R`: for `z = Σ bₖ yᵏ ≠ 0` and an infinite place `w`,
  `n·log v_w(z) = max_k (n·deg bₖ + k·deg f)·log v_w(x)` (the terms have distinct values;
  `inf_wdeg`'s argument).
* `log_vInf_xF`: `log v_w(x) = n`. Every value `log v_w(z)` (`z = r/s`, `r, s ∈ R`) is a multiple of
  `log v_w(x)/n`, an integer since `n ∣ log v_w(x)` (`n·log v_w(y) = deg f·log v_w(x)`, `gcd = 1`);
  the valuation is normalized (a uniformizer has value `−1`), so the quotient is `1`.
* `infPlace_unique`, `exists_infPlace'`: there is exactly one infinite place.
* `ordK_bridge_inf`: D-S2 at `∞`: `ordK(∞) = −deg N(b) = ord_w(z)` (`natDegree_nrmK_eq`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- **`log v_w(x) = n`** at every infinite place (`gcd(n, deg f) = 1`). -/
theorem log_vInf_xF (f : PQ) (hf : superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (w : InfPlace C) :
    WithZero.log (vInf C w (xF C)) = C.n :=
  by
  have h := Risch.G5.K.log_vInf_xFK C f hf hgcd ⟨gw.s, gw.t⟩ hgw w
  convert h using 3
  simp only [vInf, Risch.G5.K.vInf, Risch.K0.Wrap.phiInf_eq]

/-- **At most one infinite place.** -/
theorem infPlace_unique (f : PQ) (hf : superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (w₁ w₂ : InfPlace C) :
    w₁ = w₂ :=
  Risch.G5.K.infPlace_uniqueK C f hf hgcd ⟨gw.s, gw.t⟩ hgw w₁ w₂

/-- **An infinite place exists.** -/
theorem exists_infPlace' : Nonempty (InfPlace C) :=
  Risch.G5.K.exists_infPlace'K C

end Risch.G5
