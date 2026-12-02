import Risch.S2b.OfQSound
import Risch.S2b.Ops
import Risch.ParamFront.Sound
import Risch.Const.CheckSpanK
import Risch.TB.Instance

/-!
# Rule 9d on S2b's run entry point `rischK₀E` (the lead, 2026-12-01)

Rule 9d: every run entry point has a guard on an unreduced input, checking that the answer agrees
with the reduced input's.

**The non-canonical forms of `rischK₀E P check T f`'s input:**

- **`f`: none, by type.** `f : LvlK K₀ n` is a `Frac` (`{f : RatFn _ // f.IsReduced}`: monic
  denominator, coprime numerator; `Frac.toRF_injective`), so an unreduced numerator or denominator
  (rule 9d's `num.length > C.n` case) cannot be passed. Every constructor (`Frac.mk`) normalizes.
- **`K₀ = FQ k`: the pairs.** `FQ k` is a quotient of pairs `n / d` (ADR 0047), so `c₀` and
  `2c₀ / 2` are equal elements, and nothing in `Risch/` can tell them apart: `rischK₀E` takes no
  representative (ADR 0055's `FQRep` is the builder's, not the run's). Their answers are equal by
  `congrArg` (`answer_pair_eq` below). The compiled code does compute on the pairs, so a guard runs
  both too.
- **The tower: an unused generator.** The same `f` posed on a regular tower with an extra step that
  `f` does not use (`f` lifted by `Frac.C`) is the same function in a larger field. The answer's kind
  must not change (B-S5 and `risch_correct` on both towers). This is the form a builder can produce,
  so it gets guards on log and exp padding, below and above `f`'s generators, with `integral` and
  `notElementary` answers.

`integrateE` (ADR 0051 C-D3) is not written yet (S2b-M). Its input is an expression `e₀`, which has
many non-canonical forms; its rule-9d guard is an obligation of the stage that writes it (recorded
in ADR 0051's stage table).
-/

namespace Risch.S2b.Rule9d
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF

/-! ## The `ℚ` instance (`RunParamsE.ofQ`, concrete): padded towers -/

def kq {n : ℕ} (T : Tower n) (f : Lvl n) : String := kindK (rischK₀E RunParamsE.ofQ checkQ T f)

def qx : Lvl 0 := LvlK.x 0
/-- `ℚ(x)(eˣ)` -/
def QE : Tower 1 := Tower.base.snoc (.exp qx)
/-- `ℚ(x)(log x)` -/
def QL : Tower 1 := Tower.base.snoc (.log qx (LvlK.x_ne_zero 0))
/-- `ℚ(x)(log x)(eˣ)`: `QL` padded by an exp step above -/
def QLE : Tower 2 := QL.snoc (.exp (LvlK.x 1))
/-- `ℚ(x)(eˣ)(log x)`: `QE` padded by a log step above -/
def QEL : Tower 2 := QE.snoc (.log (LvlK.x 1) (LvlK.x_ne_zero 1))
/-- `ℚ(x)(e^{x²})`, and padded by `log x` above -/
def QE2 : Tower 1 := Tower.base.snoc (.exp (qx * qx))
def QE2L : Tower 2 := QE2.snoc (.log (LvlK.x 1) (LvlK.x_ne_zero 1))

-- the towers are regular (so padding is not refused as a relation)
#guard kq QLE (Frac.C (LvlK.t 0)) != "invalidTower"
#guard kq QEL (Frac.C (LvlK.t 0)) != "invalidTower"
#guard kq QE2L (Frac.C (LvlK.t 0)) != "invalidTower"

-- `1/x` on `ℚ(x)`, and on `ℚ(x)(eˣ)` (padded by exp)
#guard kq Tower.base (1 / qx) == "integral"
#guard kq QE (Frac.C (1 / qx)) == kq Tower.base (1 / qx)
-- `x·eˣ` on `ℚ(x)(eˣ)`, and on `ℚ(x)(eˣ)(log x)` (padded by log above)
def qxe : Lvl 1 := LvlK.up qx * LvlK.t 0
#guard kq QE qxe == "integral"
#guard kq QEL (Frac.C qxe) == kq QE qxe
-- `log x` and `1/log x` on `ℚ(x)(log x)`, and on `ℚ(x)(log x)(eˣ)` (padded by exp above)
#guard kq QL (LvlK.t 0) == "integral"
#guard kq QLE (Frac.C (LvlK.t 0)) == kq QL (LvlK.t 0)
#guard kq QL (1 / LvlK.t 0) == "notElementary"
#guard kq QLE (Frac.C (1 / LvlK.t 0)) == kq QL (1 / LvlK.t 0)
-- `e^{x²}` on `ℚ(x)(e^{x²})`, and padded by `log x` above
#guard kq QE2 (LvlK.t 0) == "notElementary"
#guard kq QE2L (Frac.C (LvlK.t 0)) == kq QE2 (LvlK.t 0)
-- `1/(eˣ + 1)` (a log part at the exp level), padded by log above
def qlg2 : Lvl 1 := 1 / (LvlK.t 0 + 1)
#guard kq QE qlg2 == "integral"
#guard kq QEL (Frac.C qlg2) == kq QE qlg2
-- control: padding by a dependent generator is a different input, refused (`e^{2x}` over `eˣ`)
def QEE : Tower 2 := QE.snoc (.exp (2 * LvlK.x 1))
#guard kq QEE (Frac.C qxe) == "invalidTower"

/-! ## `FQ 0`: an unreduced pair, and a padded tower (ADR 0039's `PD` with S2b's stub exp
components, as `Test/S2bF.lean`) -/

abbrev F1 := FQ 0
def c0 : F1 := FQ.fvar 0 0
/-- `c₀` as the unreduced pair `2c₀ / 2`. -/
def c0u : F1 :=
  FQ.mk ⟨⟨SP.p 0 [(1, SP.c 2)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩,
      ⟨1, SP.c 2, [], rfl, by omega⟩⟩, Nat.zero_lt_one⟩,
    ⟨SP.c 2, trivial, trivial⟩, rfl⟩

/-- The pairs are equal elements of `FQ 0`. -/
theorem c0u_eq : c0u = c0 := by decide +kernel

def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def xK : LvlK F1 0 := LvlK.x 0
def cK (c : F1) : LvlK F1 0 := LvlK.cst 0 c
def PE : RunParamsE F1 := { (PD : RunParamsK F1) with
  stageE := fun _ _ _ => .err, rdeE := fun _ _ _ _ => .err }
def TL : TowerK F1 1 := TowerK.base.snoc (.log xK (by decide))

/-- **The pair cannot be observed:** any answer of the run is the same on both pairs. -/
theorem answer_pair_eq (f : F1 → LvlK F1 0) :
    kd (rischK₀E PE checkTowerS TowerK.base (f c0u)) =
      kd (rischK₀E PE checkTowerS TowerK.base (f c0)) := by
  rw [c0u_eq]

-- the compiled run on both pairs: `c₀/x`, `1/(x − c₀)`, `1/(x² − c₀)`
#guard kd (rischK₀E PE checkTowerS TowerK.base (cK c0u / xK)) == "integral"
#guard kd (rischK₀E PE checkTowerS TowerK.base (cK c0u / xK)) ==
  kd (rischK₀E PE checkTowerS TowerK.base (cK c0 / xK))
#guard kd (rischK₀E PE checkTowerS TowerK.base (1 / (xK - cK c0u))) ==
  kd (rischK₀E PE checkTowerS TowerK.base (1 / (xK - cK c0)))
#guard kd (rischK₀E PE checkTowerS TowerK.base (1 / (xK * xK - cK c0u))) ==
  kd (rischK₀E PE checkTowerS TowerK.base (1 / (xK * xK - cK c0)))
-- padded: `c₀/x` on `FQ 0(x)(log x)`
#guard kd (rischK₀E PE checkTowerS TL (Frac.C (cK c0u / xK))) ==
  kd (rischK₀E PE checkTowerS TowerK.base (cK c0 / xK))

end Risch.S2b.Rule9d
