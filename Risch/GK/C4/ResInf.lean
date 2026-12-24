import Risch.GC.C4.ResInf
import Risch.GK.C4.NormPoly

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S4/S5: the halves at infinity, and S4/S5

Ported from `Risch/GC/C4/ResInf.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `resInfC_eq`: `R_∞` is `normPoly` of the readings' list;
* `resInf_mono_iff`, `resInf_lin_iff`: `R_∞` exists and is a monomial (resp. splits over `K`) iff every reading at
  infinity is `0` (resp. rational);
* **`resZeroC_iff`** (C4-S4 v3) and **`resRatC_iff`** (C4-S5 v3): with `V` monic (v2) and the valid-curve hypotheses
  `2 ≤ n`, `low.length = n` (v3: they give the basis at infinity and its fibre's checks).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding emb_eq_iff infEntry


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2
open Risch.GC

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure K

/-- D3's reading map. -/
def infEntry (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) : Option ((Poly K) × (Poly K)) :=
  (readInfC C B R w).map fun v => (w.μ, nred w.μ (pCK (1 / (w.e : K)) * v))

/-- An `K`-embedding of a field detects rational values. -/
lemma emb_eq_iff {L : Type} [Field L] [Algebra K L] (σ : L →ₐ[K] Qb) (x : L) (r : K) :
    σ x = algebraMap K Qb r ↔ x = algebraMap K L r := by
  rw [← σ.commutes r]; exact σ.toRingHom.injective.eq_iff

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

variable {B : OrderBasis K} {mc : MaxCert K}

end Risch.GK.C4
