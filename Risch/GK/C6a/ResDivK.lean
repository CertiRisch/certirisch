import Risch.GK.M2.BCData
import Risch.GK.C4.ResZero
import Risch.GK.M4.P8.RemBlocksP
import Risch.GC.C6a.ResDivDefs

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the root-block residue divisor over `Kᵢ`, split by `coordQ`

Port of C6a-4 (`Risch/GC/C6a/ResDivDefs.lean`) over `K` with decisions (5) and (7) (lead, 2026-12-22, §28.53):

* **`resPolyC`, `resFactorsC`**: the joined residue polynomial `R_fin·R_∞` over `K` (group 3's `resFinC`, `resInfC`) and
  its monic irreducible factors over `K` (the run's service `ClassCBase.fs`, through `factorK`; "linear" means linear
  over `K`);
* **`resPresC`/`resOkC`**: the `i`-th factor's residue field `Kᵢ = NF (presField w)`, `w = ClassCBase.pres Rᵢ`, used only
  when `deg Rᵢ ≥ 2` and `checkPres Rᵢ w` passes (S-K6; `PresComplete` makes it pass on every nonlinear factor);
* **`suppK`**: the residue support over `K` (the generic `fibreC2` with the run's services over the factors of the
  remainder's denominator, and over `x` on `C.atInf` with the pair `R2.finite C.atInf`; the support of group 5's
  `resSharedK`, computed from the curve and the remainder, rule 9c);
* **`avgFinC`, `avgInfC`**: the readings averaged over the `Kᵢ`-factors of each place (`Tr/deg` along `ι = presHom`,
  the averaging map relative to `Kᵢ`);
* **`crdKQ`**: an element of `Kᵢ` by its coordinates over `K` in the basis `θᵏ` (`backOf`), each split by `coordQ`;
* **`resDivCK`** (decision 5): the scale `m`, the support base-changed to `Kᵢ` (`bcSupp` along `ι`), and
  `deg Rᵢ · d` divisors, coordinate `(k, j)` at index `k·d + j` (log coefficient `c_k · basis_j`).

At `K = ℚ` (`d = 1`, `coordQ q = q`) the divisors are C6a-4-D5's. Definitions only (untrusted helpers of the run).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6a

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK Risch.GK.GCInt
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **C6a-4-D1 over `K`.** The joined residue polynomial `R_fin·R_∞` (`none` when `R_∞` is). -/
def resPolyC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) : Option (Poly K) :=
  (Risch.GK.C4.resInfC C B R).map (Risch.GK.C4.resFinC C.n mc R * ·)

/-- **C6a-4-D2 over `K`.** Its monic irreducible factors over `K` (`ClassCBase.fs`, `[]` at `0`). -/
def resFactorsC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) : List (Poly K) :=
  match resPolyC C B mc R with
  | some p => (Risch.GK.M4.P8.factorK p).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1
  | none => []

/-- The producer's presentation of the `i`-th factor's residue field (checked before use, `resOkC`). -/
def resPresC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) : PresW :=
  ClassCBase.pres ((resFactorsC C B mc R).getD i 0)

/-- **C6a-4-D3 over `K`.** The `i`-th factor goes to the root-block run: nonlinear over `K`, and its presentation
passes `checkPres` (S-K6). -/
def resOkC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) : Prop :=
  2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree ∧
    checkPres ((resFactorsC C B mc R).getD i 0) (resPresC C B mc R i) = true

instance (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) :
    Decidable (resOkC C B mc R i) := by unfold resOkC; infer_instance

/-- **The residue support over `K`**: the pair at infinity, the fibres (generic `fibreC2` with `Fk`, `FDk`, `Sk`) over
the factors over `K` of the remainder's denominator and over `x` on `C.atInf`. -/
def suppK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) :
    Option (OrderBasis K × MaxCert K × Risch.GC.K.WSuppK K Unit) :=
  (Risch.GC.R2.finite C.atInf).map fun BM =>
    (BM.1, BM.2, ⟨(Risch.GK.M4.P8.factorK R.d).map
        (fun qe => Risch.GK.C2.fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) C B mc qe.1),
      Risch.GK.C2.fibreC2 (Risch.GK.C4.Fk K) Risch.GK.C4.FDk (Risch.GK.C4.Sk K) C.atInf BM.1 BM.2 pXK⟩)

section Avg

variable {L : Type} [Field L] [DecidableEq L] [CharZero L] [Inhabited L]

/-- **C6a-4-D4 over `K`.** The averaged readings of a `K`-fibre at the `L`-factors `πj` (along `φ`). -/
def avgFinC (φ : K →+* L) (Fs : FactorSystem L) (C : Curve K) (B : OrderBasis K) (R : BElt K)
    (z : Risch.GC.K.FibreWK K Unit) (πj : Poly L) : Option (List L) :=
  (z.places.mapM fun w => Risch.GK.C4.readFinC C B R w).map fun rs => Risch.GK.M2.avgInfK φ Fs z rs πj

def avgInfC (φ : K →+* L) (Fs : FactorSystem L) (C : Curve K) (B : OrderBasis K) (R : BElt K)
    (z : Risch.GC.K.FibreWK K Unit) (πj : Poly L) : Option (List L) :=
  (z.places.mapM fun w => Risch.GK.C4.readInfC C B R w).map fun rs => Risch.GK.M2.avgInfK φ Fs z rs πj

end Avg

/-- **Coordinate `(k, j)`** of `a ∈ Kᵢ = NF (presField w)` (`n = deg Rᵢ`): `coordQ` of its `k`-th coordinate over `K`
in the basis `θᵏ` (`backOf`), entry `j`. -/
def crdKQ (n : ℕ) (w : PresW) (a : NF (presField w)) (k : ℕ) (j : Fin (ClassCBase.d K)) : ℚ :=
  ClassCBase.coordQ ((backOf (K₀ := K) n w a).getD k 0) j

/-- The divisor index of coordinate `(k, j)`: `k·d + j`. -/
def crdIdx (k : ℕ) (j : Fin (ClassCBase.d K)) : ℕ := k * ClassCBase.d K + j.val

/-- All coordinates of `a`, in index order `k·d + j` (`k < n`). -/
def crdAll (n : ℕ) (w : PresW) (a : NF (presField w)) : List ℚ :=
  (List.range n).flatMap fun k => (List.finRange (ClassCBase.d K)).map fun j => crdKQ n w a k j

/-- **C6a-4-D5 over `K`, `resDivCK` (decision 5).** The residue divisor over `Kᵢ = NF (presField w)` (`w` presents
`K[z]/(Rᵢ)`, `h` its check): the scale `m`, the support (`suppK`'s, base-changed along `presHom`), and one `Mults` per
coordinate `(k, j)`, `k < deg Rᵢ`, `j < d`, in index order `k·d + j`. -/
def resDivCK (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) (i : ℕ) (w : PresW)
    (h : checkPres ((resFactorsC C B mc R).getD i 0) w = true) :
    Option (ℕ × Risch.GC.K.WSuppK (NF (presField w)) Unit × List Mults) :=
  haveI := Risch.GK.M2.fact_presField _ w h
  let ι := Risch.GK.M2.presHom _ w h
  let Fs := Risch.GK.C4.FDk (presField w)
  let S : IrrCertSystem (NF (presField w)) Unit := Fs.toIrrCert
  let dR := ((resFactorsC C B mc R).getD i 0).natDegree
  match suppK C B mc R with
  | none => none
  | some (_, mcs, s') => do
    let s := Risch.GK.M2.bcSupp ι Fs S C mc mcs s'
    let πI := (Risch.AlgC.M2.b2_facs Fs (CM.pm ι s'.inf.π)).headD pXK
    let avg ← (s'.fins.mapM fun z =>
      (Risch.AlgC.M2.b2_facs Fs (CM.pm ι z.π)).mapM fun πj => avgFinC ι Fs C B R z πj).map List.flatten
    let avgI ← avgInfC ι Fs C B R s'.inf πI
    let m := Risch.AlgC.M1.denLcmL ((avg.flatten ++ avgI).flatMap fun a => crdAll (K := K) dR w a)
    pure (m, s, (List.range dR).flatMap fun k => (List.finRange (ClassCBase.d K)).map fun j =>
      ⟨avg.map (·.map fun a => ((m : ℚ) * crdKQ (K := K) dR w a k j).num), avgI.map fun a => ((m : ℚ) * crdKQ (K := K) dR w a k j).num⟩)

end Risch.GK.C6a
