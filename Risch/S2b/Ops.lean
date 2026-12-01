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

/-- **B-D10. The constant operations** a re-typed exp-path body takes. -/
structure ExpOps (K₀ K : Type) [Field K₀] [Field K] where
  /-- rational reader (integer tests: `intOfG`, `intLimFrom`, `stripG`'s residues) -/
  toRat? : K → Option ℚ
  /-- the monic resultant's coefficients read into `K₀` (`logPartT`, the weak normalizer) -/
  readMonic : Poly K → Option (Poly K₀)
  /-- "nonzero, no positive integer root" over `K₀` (the weak normalizer's check) -/
  posInt : Poly K₀ → Bool
  /-- `K₀[z] → K[z]` -/
  liftP : Poly K₀ → Poly K

/-- **B-D10. Today's readers** (`ℚ`). -/
def ExpOps.ofQ (K : Type) [Field K] [DecidableEq K] [CharZero K] [Risch.Run.ToRat K] :
    ExpOps ℚ K :=
  ⟨Risch.Run.ToRat.toRat?, Risch.Run.readMonic, Risch.Exp.noPosIntRootX, toK K⟩

/-- **B-D10. The readers over a `ConstSpan` field** (Part A), along a lawful `ToConst` (ADR 0039's
`lvlToConst` on levels). -/
def ExpOps.span (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ToConst K₀ K] (ι : K₀ →+* K) : ExpOps K₀ K :=
  ⟨fun x => (ToConst.toConst? x : Option K₀).bind spanToRat, readMonicK,
    noPosIntRootK, CompPoly.CPolynomial.mapRingHom ι⟩

/-- **B-D10 (re-types `WeakNormEvX`, `r₀ : Poly ℚ ↦ Poly K₀`).** -/
structure WeakNormEvXG (K₀ K : Type) [Field K₀] [Field K] where
  sp : SplitEvX K
  g1 : GcdEvX K
  g2 : GcdEvX K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdEvX K
  r₀ : Poly K₀
  A : Poly K
  B : Poly K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **B-D10 (re-types `WeakNormEvX.check` with the operations).** -/
def WeakNormEvXG.check {K₀ : Type} [Field K₀] [FastResultant K] (ops : ExpOps K₀ K) (η : Poly K)
    (f : Frac K) (e : WeakNormEvXG K₀ K) : Bool :=
  e.sp.check η f.1.den && e.g1.check e.sp.dn (Poly.polyDM η e.sp.dn) &&
    e.g2.check e.g1.qa e.g1.g && decide (f.1.den = e.g2.qa * e.c) &&
    decide (f.1.num = e.a * e.c + e.b * e.g2.qa) &&
    e.rs.check (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)
      (CompPoly.CPolynomial.derivative (rtResultantF e.a (Poly.polyDM η e.g2.qa) e.g2.qa)) &&
    decide (ops.liftP e.r₀ = e.A * e.rs.qa + e.B * dz e.rs.qa) && ops.posInt e.r₀

/-- **B-S5c (proved, `rfl`; v2, H-2: a pin).** At `ℚ` with today's readers the re-typed check is
today's `WeakNormEvX.check`. -/
theorem WeakNormEvXG.check_ofQ [Risch.Run.ToRat K] [FastResultant K] (η : Poly K) (f : Frac K)
    (e : Risch.Exp.WeakNormEvX K) :
    WeakNormEvXG.check (ExpOps.ofQ K) η f ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ =
      e.check η f :=
  rfl

end Ops

end Risch.S2b
