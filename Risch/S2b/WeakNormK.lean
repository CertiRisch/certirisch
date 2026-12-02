import Risch.S2b.PosIntRoots

/-!
# ADR 0051 (S2b), stage S2b-E: the weak normalizer over `K₀`, its `ℚ` pins (v3.10 item 6)

The re-typed weak normalizer (`weakNormEvForGK`, `weakNormWitGK`, `weakNormWitK`) is defined in
`Risch/S2b/OpsCore.lean` with `ops : ExpOps K₀ K` (B-D10 as amended: `ops.readMonic` reads `r₀`
into `K₀[z]`, `ops.posIntRoots` lists its positive integer roots). Its pins at `ℚ` with today's
readers: `weakNormEvForGK_ofQ` (`rfl`, field for field), `weakNormEvForGK_check_ofQ` (through B-S5c),
`weakNormWitGK_ofQ` (the same `q` and witness; proved through today's `weakNormWitG_eq`, since
today's side is a projection of an `if`), `weakNormWitK_fst_ofQ`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **(proved, `rfl`; v3.10 item 6's pin)** at `ℚ` with today's readers, the re-typed producer is
today's, field for field. -/
theorem weakNormEvForGK_ofQ [ToRat K] [FastResultant K] (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) :
    weakNormEvForGK (ExpOps.ofQ K) tp split f =
      let e := weakNormEvForG tp split f
      ⟨e.sp, e.g1, e.g2, e.c, e.a, e.b, e.rs, e.r₀, e.A, e.B⟩ :=
  rfl

/-- **(proved)** at `ℚ`, the re-typed check of the re-typed witness is today's check of today's. -/
theorem weakNormEvForGK_check_ofQ [ToRat K] [FastResultant K] (η tp : Poly K)
    (split : Poly K → SplitEvX K) (f g : Frac K) :
    (weakNormEvForGK (ExpOps.ofQ K) tp split f).check (ExpOps.ofQ K) η g =
      (weakNormEvForG tp split f).check η g := by
  rw [weakNormEvForGK_ofQ]
  exact WeakNormEvXG.check_ofQ η g _

/-- **(proved, `rfl`; v3.10 item 6's pin, with the B-D10 amendment)** at `ℚ` with today's readers,
the re-typed weak normalization is today's: the same `q`, the same witness field for field. -/
theorem weakNormWitGK_ofQ [ToRat K] [FastResultant K] (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) :
    weakNormWitGK (ExpOps.ofQ K) tp split f =
      let w := weakNormWitG tp split f
      (w.1, ⟨w.2.sp, w.2.g1, w.2.g2, w.2.c, w.2.a, w.2.b, w.2.rs, w.2.r₀, w.2.A, w.2.B⟩) := by
  rw [Risch.Exp.WN.weakNormWitG_eq]
  unfold weakNormWitGK
  simp only [weakNormEvForGK_ofQ]
  change (if (posIntRootsQ (weakNormEvForG tp split f).r₀).isEmpty = true then _ else _) = _
  rw [posIntRootsQ_eq_nsOf]
  by_cases hc : (Risch.Exp.WN.nsOf (weakNormEvForG tp split f).r₀).isEmpty = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]
    rfl

theorem weakNormWitGK_fst_ofQ [ToRat K] [FastResultant K] (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) :
    (weakNormWitGK (ExpOps.ofQ K) tp split f).1 = (weakNormWitG tp split f).1 := by
  rw [weakNormWitGK_ofQ]

theorem weakNormWitK_fst_ofQ [ToRat K] [FastResultant K] (η₀ : K) (f : Frac K) :
    (weakNormWitK (ExpOps.ofQ K) η₀ f).1 = (weakNormWit η₀ f).1 := by
  unfold weakNormWitK weakNormWit
  rw [weakNormWitGK_ofQ]

end Risch.S2b
