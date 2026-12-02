import Risch.S2b.LiNonLog

/-!
# ADR 0051 (S2b), stage S2b-E1: tests for `liNonLogOrcK` over `K₀ = ℚ(c)`

Limited integration `f = Db + k·w` on the exp level `t = eˣ` over `ℚ(c)`, through the generic
drivers with the span readers (`ExpOps.span`; the level reader `lvlToConst` then `spanToRat`) and a
stub oracle (the cases below ask no exp question). The answers' `sol` are re-checked
(`Db + k·w = f`): `c·eˣ + c` (the constant `k = c ∈ K₀`, not rational) and `eˣ/x` (Ei: `no`). A
control shows the check rejects a forged solution. The `ℚ` instance is today's drivers (proved:
`liNonLogOrcK_ofQ`). Each call is about 50 s (interpreted), so only the informative cases are here.
-/
namespace Risch.S2b.TL
open Risch Risch.Run Risch.S2 Risch.S2b Risch.P11b Risch.Exp

abbrev K0 := QT 0
abbrev c : K0 := cvar 0 0
abbrev X : LvlK K0 0 := LvlK.x 0
abbrev t : LvlK K0 1 := LvlK.t 0
abbrev x1 : LvlK K0 1 := LvlK.up X
abbrev cc (a : K0) : LvlK K0 1 := LvlK.cst 1 a
abbrev T1 : TowerK K0 1 := TowerK.base.snoc (.exp X)

/-- the level readers over `K₀`: `lvlToConst`, then `spanToRat` -/
@[instance_reducible] def lvlRd (n : ℕ) : ToRat (LvlK K0 n) := ⟨fun x => (lvlToConst n x).bind spanToRat⟩
def ops0 : ExpOps K0 K0 := @ExpOps.span K0 K0 _ _ _ _ _ _ _ (selfConst K0) (RingHom.id K0)
def opsN (n : ℕ) : ExpOps K0 (LvlK K0 n) := ExpOps.span K0 (LvlK K0 n) (LvlK.cst n)
def stubOrc : ElemOracleFamK K0 := fun _ _ _ => .undecided

def li (T : TowerK K0 1) (f w : LvlK K0 1) : LIAnswer (LvlK K0 1) :=
  @liNonLogOrcK K0 _ _ _ (spanToRatInst K0) (genFastRes K0) lvlRd (fun _ => genFastRes _)
    ops0 opsN (fun T => limitedIntegrateXK T) stubOrc 1 T f w

/-- kind, and for `sol b k` whether `Db + k·w = f` -/
def liKind (T : TowerK K0 1) (f w : LvlK K0 1) : String :=
  match li T f w with
  | .sol b k => if T.D b + k * w = f then "sol-checked" else "sol-wrong"
  | .no => "no"
  | .fail => "fail"

/-- the same check on a given answer (the harness's control) -/
def checkAns (T : TowerK K0 1) (a : LIAnswer (LvlK K0 1)) (f w : LvlK K0 1) : Bool :=
  match a with
  | .sol b k => decide (T.D b + k * w = f)
  | _ => false

-- the constant of a `K₀`-linear combination: `c·eˣ + c = D(c·eˣ) + c·1`
#guard liKind T1 (cc c * t + cc c) 1 == "sol-checked"
-- `∫ eˣ/x` is Ei: `no`
#guard liKind T1 (t / x1) 1 == "no"
-- control: the check rejects a forged solution (`b = t`, `k = 0` for `t + 1`), accepts the honest one
#guard !checkAns T1 (.sol t 0) (t + 1) 1
#guard checkAns T1 (.sol t 1) (t + 1) 1
end Risch.S2b.TL
