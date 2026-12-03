import Risch.S2b.PosIntRoots

/-!
# ADR 0051 (S2b), stage S2b-E: the weak normalizer over `K₀`, its `ℚ` pins (v3.10 item 6)

The re-typed weak normalizer (`weakNormEvForGK`, `weakNormWitGK`, `weakNormWitK`) is defined in
`Risch/S2b/OpsCore.lean` with `ops : ExpOps K₀ K` (B-D10 as amended: `ops.readMonic` reads `r₀`
into `K₀[z]`, `ops.posIntRoots` lists its positive integer roots). Its pins at `ℚ` with today's
readers: `weakNormEvForGK_ofQ` (`rfl`, field for field), `weakNormEvForGK_check_ofQ` (through B-S5c),
`weakNormWitGK_ofQ` (the same `q` and witness; proved through today's `weakNormWitG_eq`, since
today's side is a projection of an `if`), `weakNormWitK_fst_ofQ`. `weakNormEvForGK_ofQ` and
`weakNormWitGK_ofQ` are in `Risch/Exp/Spec/WeakNormTotal.lean` (moved in E2-c, so that `ℚ`'s
completeness is an instance of the generic one).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

-- `weakNormEvForGK_ofQ`: moved to `Risch/Exp/Spec/WeakNormTotal.lean` (E2-c), text unchanged.

/-- **(proved)** at `ℚ`, the re-typed check of the re-typed witness is today's check of today's. -/
theorem weakNormEvForGK_check_ofQ [ToRat K] [FastResultant K] (η tp : Poly K)
    (split : Poly K → SplitEvX K) (f g : Frac K) :
    (weakNormEvForGK (ExpOps.ofQ K) tp split f).check (ExpOps.ofQ K) η g =
      (weakNormEvForG tp split f).check η g := by
  rw [weakNormEvForGK_ofQ]
  exact WeakNormEvXG.check_ofQ η g _

-- `weakNormWitGK_ofQ`: moved to `Risch/Exp/Spec/WeakNormTotal.lean` (E2-c), text unchanged.

theorem weakNormWitGK_fst_ofQ [ToRat K] [FastResultant K] (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) :
    (weakNormWitGK (ExpOps.ofQ K) tp split f).1 = (weakNormWitG tp split f).1 := by
  rw [weakNormWitGK_ofQ]

theorem weakNormWitK_fst_ofQ [ToRat K] [FastResultant K] (η₀ : K) (f : Frac K) :
    (weakNormWitK (ExpOps.ofQ K) η₀ f).1 = (weakNormWit η₀ f).1 := by
  unfold weakNormWitK weakNormWit
  rw [weakNormWitGK_ofQ]

end Risch.S2b
