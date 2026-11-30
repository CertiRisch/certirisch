import Risch.G5.Gauss
import Risch.G5.K.S5Psi
import Risch.K0.G5Compat

/-!
# ADR 0038 P4, part 20: `ψ` at the sister places and at infinity

For `ψ = (x − x_A)^{Nd}·φ` with `div φ = N·(E − d·A)`:
* `phi_val_le_one` (deleted in debt 21 S6): `ord_v φ ≥ 0` at every finite `v ≠ v_A`;
* `Risch.G5.K.psi_val_sisterK`: `ord_v ψ ≥ Nd` at every finite `v ≠ v_A` over `x_A`;
* `psi_val_inf` (deleted in debt 21 S6): `v_w(ψ) = v_w(x)^{Nd}` at every infinite place (`E` is zero at infinity);
* `exists_infPlace` (deleted in debt 21 S6): an infinite place exists.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **An infinite place exists.** -/
lemma exists_infPlace_of {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    {Bi : OrderBasis} {mci : MaxCert} {s : WSupp} (hsupp : SuppFacts C B mc Bi mci s)
    (hn : 1 ≤ C.n) : Nonempty (InfPlace C) :=
  Risch.G5.K.exists_infPlace_ofK (suppFacts_toK C hsupp) hn

end Risch.G5
