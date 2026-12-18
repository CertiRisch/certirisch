import Risch.GC.C6a.BCDefs
import Risch.GC.C4.ResDiv
import Risch.AlgC.M3.ResDivNF3Defs

/-!
# ADR 0065 C6a-4: definitions (signed, §27.11; draft `a29b966b…`)

The residue divisor over `Kᵢ` in P8-D3's shape on C4's readings.
-/

set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GC.C2 Risch.GC.C4 Risch.NumField
open IsDedekindDomain Risch.Hyp.Laurent Risch.GCInt

namespace Risch.GC.C6a

local notation "tp" => CPolynomial.toPoly

/-! ## (a) Definitions -/

/-- **C6a-4-D1.** The joined residue polynomial `R_fin·R_∞` (`none` when `R_∞` is). -/
def resPolyC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : Option PQ :=
  (resInfC C B R).map (resFinC C.n mc R * ·)

/-- **C6a-4-D2.** Its monic irreducible factors over ℚ. -/
def resFactorsC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : List PQ :=
  match resPolyC C B mc R with
  | some p => (factorQ p).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1
  | none => []

/-- **C6a-4-D3.** The field of the `i`-th factor (a default field when its degree is `< 2`; linear factors stay with
C4's `resDivC`). -/
def resFieldC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ) :
    CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactorsC C B mc R).getD i 0).natDegree then nfParams ((resFactorsC C B mc R).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one

/-- **C6a-4-D4.** The averaged readings of a ℚ-fibre at the `K`-factors `πj` (M3's `avgInfK` on C4's readings). -/
def avgFinC {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K) (C : Curve) (B : OrderBasis)
    (R : BElt) (z : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (πj : Poly K) :
    Option (List K) :=
  (z.places.mapM fun w => readFinC C B R (ofK w)).map fun rs => M3.avgInfK Fs z rs πj

def avgInfC {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] (Fs : FactorSystem K) (C : Curve) (B : OrderBasis)
    (R : BElt) (z : Risch.GC.K.FibreWK ℚ (IrrCert × Option Risch.NumField.ZCert)) (πj : Poly K) :
    Option (List K) :=
  (z.places.mapM fun w => readInfC C B R (ofK w)).map fun rs => M3.avgInfK Fs z rs πj

/-- **C6a-4-D5. `resDivCK`**: the residue divisor over `Kᵢ = resFieldC … i`: the scale `m`, the support
(`bcSupp` of C4's `resSuppC`, D-C6a34-3), and one `Mults` per coordinate `k < deg Rᵢ`. -/
def resDivCK (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) (i : ℕ)
    [Fact (Irreducible (resFieldC C B mc R i).poly)] :
    Option (ℕ × Risch.GC.K.WSuppK (NF (resFieldC C B mc R i)) Unit × List Mults) := do
  let P := resFieldC C B mc R i
  let Fs := F P
  let dR := ((resFactorsC C B mc R).getD i 0).natDegree
  let (_, mci) ← Risch.GC.R2.finite C.atInf
  let s' ← resSuppC C B mc R
  let s := Risch.GC.C6a.bcSupp F P C mc mci s'
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let avg ← (s'.fins.mapM fun z => (b2_facs Fs (mapP z.π)).mapM fun πj => avgFinC Fs C B R z πj).map
    List.flatten
  let avgI ← avgInfC Fs C B R s'.inf πI
  let m := M1.denLcmL ((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a))
  pure (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

end Risch.GC.C6a
