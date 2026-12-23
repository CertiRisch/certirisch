import Risch.GK.C6c.RBK
import Risch.GK.C6c.RatK

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the root-block branch's tail and the log-part dispatch at genus 0

Decision (6) (lead, 2026-12-22, §28.53): mixed linear and nonlinear residue factors mirror ℚ (H-1), "linear" meaning
linear over `K` and the averaging map relative to `K`:

* **`rbBranchC0K`** (C6c-2-D7d over `K`): `rbCoreC0K` on the Hermite remainder `remC`; `refused` ↦ refused
  (`outOfScope`), `notElem` ↦ `notElementary`, the blocks ↦ the tail `finishC` (`remBlocksP`, `bReduce`,
  `residueFreeC`), as ℚ's `rbBranchC0`;
* **`logBranchC0K`** (the body of ℚ's `integrateMC0` past acceptance and the genus test): zero residues ↦ C4b
  (`residueFreeC`); every residue in `K` (`resRatC` over `K`) ↦ the generalized rational branch `ratBranchC0K`;
  otherwise ↦ `rbBranchC0K`, where the factors linear over `K` (residues in `K`, possibly in `K∖ℚ`) get `ψ = 0` and
  their residues are folded into the nonlinear factors' blocks (`exists_recon` over `K`: `E` is the identity on the
  `K`-span of all roots). Residues in `K∖ℚ` never reach ℚ-only code.

The generic run (validity, `absIrrDecide`, acceptance, genus) is group 5's assembly; this takes the accepted data.
-/

set_option autoImplicit false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **`rbBranchC0K`** (C6c-2-D7d over `K`): the root-block run on the Hermite remainder, finished by the tail. -/
def rbBranchC0K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) :
    AlgResult2K K inp :=
  match rbCoreC0K inp B mc Bi δ (remC inp B mc) with
  | .refused => .refused .outOfScope
  | .notElem => .notElementary
  | .blocks lb => finishC inp B mc δ lb

/-- **`logBranchC0K`: the log-part dispatch at genus 0 over `K`** (decision 6). -/
def logBranchC0K (inp : AlgInputK K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (δ : List ℤ) :
    AlgResult2K K inp :=
  if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
  else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0K inp B mc Bi δ
  else rbBranchC0K inp B mc Bi δ

end Risch.GK.C6c
