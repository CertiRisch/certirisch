import Risch.GK.C6c.RatK
import Risch.Algebraic.Generic.AlgC.M1.PrinDefs
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.GC.C4.LiftFast  -- class C speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.GC.C6c.PrinFast  -- class C speed-up: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the generalized rational branch at genus ≥ 1 (decision 1, signed off
2026-12-22, §28.52)

**GK-D-R7 `ratBranchC1K`** is C6c-5-D3 `ratBranchC1` with the residue divisor by coordinates (`Risch.GK.C4`'s
`resSharedK`, `resDenK`, `resCoordK`; the shared part computed once, its pair at infinity reused for `checkSuppK`), on
the curve itself (no base change, no averaging; `rbFactorC1`'s per-coordinate loop at `Kᵢ = K`): per nonzero
coordinate `j` the scale `gⱼ`, `m₁ⱼ = Δⱼ/gⱼ`; the degree gate; the support re-check (`checkSuppK`, giving `SuppFacts`);
`ordAtC` per coordinate at the base point, `N` the lcm of the orders (any `none` ↦ refused); the support lifted once;
`prinOfC` on `N·m₁ⱼ` (any `none` ↦ `notElementary`); one block `(z, [(basisⱼ·gⱼ/(m·N), uⱼ/δⱼ)]ⱼ)`; the tail
(`finishC`).

**The base point is an argument** (`K′`, `D′`, `ι : K →+* K′`, `x_A`, `y_A`), checked here by `baseCheckC` (a witness,
rule 9c: `ordAtC_spec` holds for any passing base point). The ℚ body searches it inside (`xASearch` over `ℚ(i)`); the
search over `K` belongs to the genus ≥ 1 run's assembly (group 5), which passes its result here. At `K = ℚ` with the
ℚ run's base point the body is `ratBranchC1`'s (`Test/Adr65GKRat.lean`).
-/

set_option autoImplicit false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)
open Risch.GC.K (DegOnePrimeSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

omit [CharZero K] [ClassCBase K] in
/-- An accepted curve is irreducible over `K(x)`. -/
theorem irr_of_accept {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) : Irreducible C.toPolyK :=
  R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ hA)

omit [CharZero K] [ClassCBase K] in
/-- … and stays irreducible over every field of characteristic `0` it is mapped to. -/
theorem irr_mapC_of_acceptK {K' : Type} [Field K'] [DecidableEq K'] [CharZero K'] (ι : K →+* K') {C : Curve K}
    {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept C B mc Bi mci δ = true) : Irreducible (CM.mapC ι C).toPolyK :=
  R2.irreducible_toPolyK_of_absIrr (AC.accept_sound_any _ _ _ _ _ _ (by rw [AC.checkAccept_map]; exact hA))

/-- **GK-D-R7 `ratBranchC1K`: the generalized rational branch at genus ≥ 1** (see the module docstring). -/
def ratBranchC1K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (δ : List ℤ) (hA : AC.checkAccept inp.C B mc Bi mci δ = true) {K' : Type} [Field K'] [DecidableEq K']
    [CharZero K'] (D' : DegOnePrimeSystem K') (ι : K →+* K') (xA yA : K') : AlgResult2K K inp :=
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irr_of_accept hA⟩
  haveI : Fact (Irreducible (CM.mapC ι inp.C).toPolyK) := ⟨irr_mapC_of_acceptK ι hA⟩
  match Risch.GK.C4.resSharedK inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some sh =>
    let m := Risch.GK.C4.resDenK sh
    let s := sh.s
    let ds := coordDivs (K := K) ((List.finRange (ClassCBase.d K)).map (Risch.GK.C4.resCoordK sh m))
    if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2.2 != 0) then .notElementary
    else
      if hcs : Risch.GC.K.checkSuppK (Risch.GK.C4.Sk K) inp.C B mc sh.Bs sh.mcs s = true then
        let a := Risch.GC.C6c.Srch.aOfY (CM.mapC ι inp.C) (CM.mapB ι B) xA yA
        if hbase : Risch.GC.C6c.Srch.baseCheckC (CM.mapC ι inp.C) (CM.mapB ι B) (CM.mapMC ι mc) δ xA yA a = true then
          let Nks := ds.map fun gd =>
            Risch.GC.C6c.D5.ordAtC D' ι (Risch.GK.C4.Sk K) inp.C hA s (Risch.GC.K.checkSupp_facts inp.C hcs)
              xA yA a hbase gd.2.2
          if Nks.all Option.isSome then
            let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
            let s' := liftSuppC inp.C s
              ((ds.map fun gd => precNC inp.C B Bi δ s (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)).foldl max 0)
            let us := ds.map fun gd => prinOfC inp.C B mc Bi δ s' (Risch.AlgC.M1.Mults.smul (N : ℤ) gd.2.2)
            if us.all Option.isSome then
              let bs : List (Poly K × List (Poly K × AEltK K)) :=
                [(pXK, (ds.zip us).map fun gu =>
                  (coeffK gu.1.1 ((gu.1.2.1 : ℚ) / ((m : ℚ) * N)),
                    aeltOfB inp.C.n B ⟨(gu.2.getD default).u,
                      piPow (s'.fins.map (·.π)) (gu.2.getD default).aexp⟩))]
              finishC inp B mc δ bs
            else .notElementary
          else .refused .outOfScope
        else .refused .outOfScope
      else .refused .outOfScope

end Risch.GK.C6c
