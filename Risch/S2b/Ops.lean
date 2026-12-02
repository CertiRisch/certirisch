import Risch.S2b.OpsCore
import Risch.S2b.Run
import Risch.S2b.Int

/-!
# ADR 0051 (S2b), stage S2b-F: the constant operations of the re-typed bodies (B-D10, B-S5c)

Moved from the signed-off draft (Part B, section `Ops`). `ExpOps.span` (the readers over a
`ConstSpan` field) needs Part A's readers: added with stage S2b-A.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run
open scoped Differential

/-! ## B-D10, B-S5c (v2, H-2): the constant operations of the re-typed bodies, and their `ℚ` pins

The exp path's bodies re-typed in place (decision 1) take their constant readers from one record,
`ExpOps`. Their `ℚ` instance `ExpOps.ofQ` is today's readers, so each re-typed body at `ℚ` is
today's text, **by `rfl`** where its result type is unchanged (the drivers: `Tower n` is
`TowerK ℚ n` by `abbrev`; the weak normalizer's witness with `r₀ : Poly K₀`, `WeakNormEvX K` becoming
`WeakNormEvXG ℚ K`), and by a proved equality through `.toC` where a result type gains `K₀`
(`logPartT`, `expLogStage`: residues in `K₀`, `RootSumC`). The full list, each with its pin's Lean
text, is the ADR's table v2.6; the one below is written and its pin proved (`rfl`). -/

section Ops

/-- **B-D10 (amendment). The positive integer roots over a `ConstSpan` field** (Part A's
coordinates): below the Cauchy bound of the first nonzero coordinate polynomial, the `n ≥ 1` at which
every coordinate polynomial vanishes (as `noPosIntRootK`). -/
def posIntRootsK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    (g : Poly K₀) : List ℚ :=
  match (coordPolys g).find? (· ≠ 0) with
  | none => []
  | some g₀ => (List.range (Risch.Exp.cauchyBoundX g₀)).filterMap fun i =>
      if (coordPolys g).all (fun gj => decide (gj.eval ((i + 1 : ℕ) : ℚ) = 0)) then
        some ((i + 1 : ℕ) : ℚ)
      else none

/-- **B-D10. The readers over a `ConstSpan` field** (Part A), along a lawful `ToConst` (ADR 0039's
`lvlToConst` on levels). -/
def ExpOps.span (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ToConst K₀ K] (ι : K₀ →+* K) : ExpOps K₀ K :=
  ⟨fun x => (ToConst.toConst? x : Option K₀).bind spanToRat, readMonicK,
    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι, posIntRootsK⟩

end Ops

end Risch.S2b
