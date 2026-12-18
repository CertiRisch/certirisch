import Risch.GC.C6c.SoundRun
import Risch.GC.C6c.CompRun
import Risch.GC.C6c.CompPrin
import Risch.GC.C6c.CompOne
import Risch.GC.C6c.PrinPrec
import Risch.AlgC.M4.P8.TorsionPK
import Risch.AlgC.M2.RB.DescKOver
import Risch.AlgC.M2.RB.RemTailNE
import Risch.GC.C6a.BCSigned
import Risch.GC.C5c.Genus0

/-!
# ADR 0065 C6c-6: definitions (signed, §28.19; draft v2 `21f1f2d9…`)

`DOverC`: a `DPlace` of a realization over a place of `C` with index `e` (M1's `DOver` on the generic places).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c

open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicD6 (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

section Semantic

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **C6c-6-D1 `DOverC`.** `p` lies over the place `P` of `C` (over ℚ) with index `e`: M1's `DOver` on
`Risch.GC.K.Place` (`DOverK` at `K = ℚ` without the base change). -/
def DOverC [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (P : Risch.GC.K.Place inp.C) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ (a : FF inp.C) (j : ℤ), a ≠ 0 → Risch.GC.K.Place.val inp.C P a = WithZero.exp (-j) →
    (p.φ (M1.embR R a)).order = (e : ℤ) * j

/-! ## C6-4 -/





/-! ## C6-6 -/




end Semantic

/-! ## The structure argument -/

section Degree

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]


end Degree

section Torsion

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]



/-! ## The tails -/



end Torsion

/-! ## The headline piece -/


end Risch.GC.C6c
