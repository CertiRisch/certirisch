import Risch.GK.C3.Defs
import Risch.GK.C4b.Defs
import Risch.GK.M1.RunLog
import Risch.GK.M1.RunRem
import Risch.GK.M4.P4.ResFin
import Risch.GC.C2.ToB
import Risch.GC.Places.NumPolyL

/-!
# ADR 0065 GK group 5 (over a constant field `K`): C6c-1's integrand on `B` and the residue-free tail

Ported from `Risch/GC/C6c/Defs.lean` (C6c-1-D2/D3; ADR 0065 §28.49–§28.52, route R), over `K`; same bodies with the
generic twins (`Risch.GK.C3.{nmT,hermC,derivC}`, `Risch.GK.C4b.sysC`, `Risch.GK.M4.P3.colReplV`, `Risch.GK.M1.{bAElt,
remIn}`, `AEltK`, `AlgResult2K`). The ℚ file is unchanged. Needed by the generalized rational branch
(`Risch/GK/C6c/RatK.lean`, `Risch/GK/C6c5/RatK1.lean`), which finishes through `residueFreeC`.

* `yCoordsC`, `gC` (C6c-1-D2: the integrand on `B`), `remC` (its Hermite remainder);
* `antiCoordsC`, `aeltOfB`, `residueFreeC` (C6c-1-D3: Hermite, then C4b's system on the remainder).
-/

set_option autoImplicit false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **C6c-1-D2a** over `K`: `y`'s coordinates on `B` (Cramer on `Nmᵀ`). -/
def yCoordsC (n : ℕ) (B : OrderBasis K) : List (Poly K) :=
  let e1 : List (Poly K) := (List.range n).map fun l => if l = 1 then 1 else 0
  (List.range n).map fun k =>
    lget B.den k * mdet (Risch.GK.M4.P3.colReplV (Risch.GK.C3.nmT B n) n k e1) n / mdet (Risch.GK.C3.nmT B n) n

/-- **C6c-1-D2b** over `K`: the integrand on `B` (`toB` with `θ = y`), over `den`. -/
def gC (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) : BElt K :=
  ⟨Risch.GC.C2.toB inp.C.n mc (yCoordsC inp.C.n B) (yreduce inp.C.n inp.C.low inp.num), inp.den⟩

/-- The Hermite remainder of the integrand on `B`. -/
def remC (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) : BElt K :=
  (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r

/-- **C6c-1-D3a** over `K`: P5's `antiNsP` on `B`. -/
def antiCoordsC (n : ℕ) (h : BElt K) (us : List (ℕ × ℕ)) (cs : List K) : BElt K :=
  ⟨(List.range n).map fun k => lget h.c k + h.d * ((List.range us.length).map fun t =>
      if (us.getD t (0, 0)).2 = k then pCK (cs.getD t 0) * pXK ^ (us.getD t (0, 0)).1 else 0).sum, h.d⟩

/-- **C6c-1-D3b** over `K`: a `BElt` on `B` as an `AEltK` on the power basis. -/
def aeltOfB (n : ℕ) (B : OrderBasis K) (e : BElt K) : AEltK K :=
  Risch.GK.M1.bAElt n ⟨numPolyL B n e.c, e.d * denExcept B n n⟩

/-- **C6c-1-D3c** over `K`: **the residue-free branch** (Hermite on `gC`, C4b's `sysC` on the remainder). -/
def residueFreeC (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ) : AlgResult2K K inp :=
  let hw := Risch.GK.C3.hermC inp.C B (gC inp B mc)
  match Risch.GK.C4b.sysC inp.C.n (Risch.GK.C3.derivC inp.C B) hw.r δ with
  | (.sol cs, us) => .integral ⟨aeltOfB inp.C.n B (antiCoordsC inp.C.n hw.h us cs), []⟩
  | (.incons _, _) => .notElementary

end Risch.GK.C6c
