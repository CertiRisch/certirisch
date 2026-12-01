import Risch.S2b.Ops

/-!
# ADR 0051 (S2b), stage S2b-E: the weak normalizer's witness over `K₀` (v3.10 item 6)

`weakNormEvForGK`: today's `weakNormEvForG` (`Exp/PolyStages`, an unverified producer) re-typed
with the constant operations `ops : ExpOps K₀ K` (B-D10): the residue polynomial's monic part is
read into `K₀[z]` by `ops.readMonic`, so the witness is a `WeakNormEvXG K₀ K` (`r₀ : Poly K₀`),
decided by `WeakNormEvXG.check ops` (B-D10, its pin B-S5c). Written beside today's body (signed-off
bodies are not edited). Its pin (item 6's row, "same text, readers from `ops`") is `rfl`:
`weakNormEvForGK_ofQ`.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp

variable {K₀ : Type} [Field K₀] [DecidableEq K₀]
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- **The weak-normality witness over `K₀`** (`weakNormEvForG` with `readMonic ↦ ops.readMonic`,
`r₀ : Poly ℚ ↦ Poly K₀`; an unverified producer, `WeakNormEvXG.check ops` decides), for `Dt = tp`
and a splitting producer. -/
def weakNormEvForGK [FastResultant K] (ops : ExpOps K₀ K) (tp : Poly K)
    (split : Poly K → SplitEvX K) (f : Frac K) : WeakNormEvXG K₀ K :=
  let sp := split f.1.den
  let g1 := gcdWit sp.dn (Poly.polyDM tp sp.dn)
  let g2 := gcdWit g1.qa g1.g
  let d₁ := g2.qa
  let c := CompPoly.CPolynomial.divR f.1.den d₁
  let bz := gcdWit c d₁
  let a := CompPoly.CPolynomial.modU (bz.s * f.1.num) d₁
  let b := CompPoly.CPolynomial.divR (f.1.num - a * c) d₁
  let r := rtResultantF a (Poly.polyDM tp d₁) d₁
  let rs := gcdWit r (CompPoly.CPolynomial.derivative r)
  let gk := gcdWit rs.qa (dz rs.qa)
  let r₀ := (ops.readMonic gk.g).getD 1
  ⟨sp, g1, g2, c, a, b, rs, r₀, gk.s, gk.t⟩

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

end Risch.S2b
