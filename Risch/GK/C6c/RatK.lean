import Risch.GK.C6c.Tail
import Risch.GK.C4.ResDivK
import Risch.GK.M2.RB.RemDefs
import Risch.Algebraic.Generic.AlgC.M2.Defs
import Risch.Algebraic.Generic.AlgC.M2.RB.Run2
import Risch.GC.C4.LiftFast  -- class C speed-up D1: @[csimp] liftWN_eq_F (compiled code only)
import Risch.GC.C6c.PrinFast  -- class C speed-up: @[csimp] prinOfC_eq_F (compiled code only)

/-!
# ADR 0065 GK group 5 (over a constant field `K`): the generalized rational branch at genus 0 (decision 1, signed off
2026-12-22, §28.52)

When every residue lies in `K` (`Risch.GK.C4.resRatC`), the run takes the rational branch generalized as Trager does:
each residue `q` is written in `K`'s ℚ-basis, `q = Σⱼ coordQ(q)ⱼ·basisⱼ`; coordinate `j` gives an integer divisor `Δⱼ`
with the common denominator `m` (`Risch.GK.C4.resDivK`); the answer exists iff every coordinate's divisor is principal
after its scale `gⱼ` is divided out, and the log part is `Σⱼ basisⱼ·(gⱼ/m)·log uⱼ`.

**GK-D-R6 `ratBranchC0K`** is C6c-2-D7e `ratBranchC0` with `resDivK` for C4's `resDivC`, on the curve itself (no base
change, no averaging; `rbFactorC0`'s per-coordinate loop at `Kᵢ = K`): per nonzero coordinate the scale `gⱼ` and
`m₁ⱼ = Δⱼ/gⱼ`; the degree gate (any nonzero degree ↦ `notElementary`); the support lifted once to the largest
`precNC`; `prinOfC` per coordinate (any `none` ↦ `notElementary`); one block `(z, [(basisⱼ·gⱼ/m, uⱼ/δⱼ)]ⱼ)`; the remainder
finished by `residueFreeC`. Zero coordinates are skipped (their divisor is `0`, their log a constant). At `K = ℚ`
(`d = 1`, `basis₀ = 1`) and a nonzero residue divisor (always on the run's path, which sends zero residues to C4b) the
body is `ratBranchC0`'s.
-/

set_option autoImplicit false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open Risch.GC.C6c (liftSuppC precNC prinOfC)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- A divisor's multiplicities are all `0`. -/
def multsZero (m : Mults) : Bool := m.fin.all (·.all (· == 0)) && m.inf.all (· == 0)

/-- The nonzero coordinates with their scale and scaled divisor: `(j, gⱼ, Δⱼ/gⱼ)`. -/
def coordDivs (Δs : List Mults) : List (Fin (ClassCBase.d K) × ℕ × Mults) :=
  ((List.finRange (ClassCBase.d K)).zip Δs).filterMap fun jΔ =>
    if multsZero jΔ.2 then none
    else some (jΔ.1, Risch.AlgC.M2.scaleOf jΔ.2, Risch.AlgC.M2.divMults (Risch.AlgC.M2.scaleOf jΔ.2) jΔ.2)

/-- The log coefficient of coordinate `j`: `basisⱼ·c` as a constant polynomial. -/
def coeffK (j : Fin (ClassCBase.d K)) (c : ℚ) : Poly K := pCK (ClassCBase.basis j * (c : K))

/-- The remainder after the blocks, finished by `residueFreeC` (P8's tail). -/
def finishC (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (δ : List ℤ)
    (bs : List (Poly K × List (Poly K × AEltK K))) : AlgResult2K K inp :=
  match residueFreeC (Risch.GK.M1.remIn inp (Risch.GK.M2.bReduce (Risch.GK.M4.P8.remBlocksP inp bs))) B mc δ with
  | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
  | .notElementary => .notElementary
  | .refused why => .refused why

/-- **GK-D-R6 `ratBranchC0K`: the generalized rational branch at genus 0** (see the module docstring). -/
def ratBranchC0K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) :
    AlgResult2K K inp :=
  match Risch.GK.C4.resDivK inp.C B mc (remC inp B mc) with
  | none => .refused .outOfScope
  | some (m, s, Δs) =>
    let ds := coordDivs (K := K) Δs
    if ds.any (fun gd => Risch.AlgC.M2.degWK s gd.2.2 != 0) then .notElementary
    else
      let s' := liftSuppC inp.C s ((ds.map fun gd => precNC inp.C B Bi δ s gd.2.2).foldl max 0)
      let us := ds.map fun gd => prinOfC inp.C B mc Bi δ s' gd.2.2
      if us.all Option.isSome then
        let bs : List (Poly K × List (Poly K × AEltK K)) :=
          [(pXK, (ds.zip us).map fun gu =>
            (coeffK gu.1.1 ((gu.1.2.1 : ℚ) / (m : ℚ)),
              aeltOfB inp.C.n B ⟨(gu.2.getD default).u,
                piPow (s'.fins.map (·.π)) (gu.2.getD default).aexp⟩))]
        finishC inp B mc δ bs
      else .notElementary

end Risch.GK.C6c
