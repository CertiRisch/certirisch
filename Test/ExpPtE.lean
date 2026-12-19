import Risch.Interval.Basic

/-!
# `expPt`'s compiled form (`expPtE`, known debt `2026-12-17-interval-taylor-exact-sums`)

`expPt_eq_expPtE` (`@[csimp]`) makes compiled code run `expPtE`, so `#eval expPt …` no longer
runs the signed-off body. `expPtRef` below is that body, verbatim, under another name (no
`csimp` applies to it): it still sums through `taylor` in normalized `ℚ`.

- **Guard:** on 15 points (0, ±1/2, ±1, ±100, tiny dyadics, …) at 6 precisions (0 to 160) the
  compiled `expPt` equals `expPtRef`, both bounds exactly.
- **Control:** `expPtBad` rounds the upper bound down (`dDownZ` in place of `dUpZ`); the same
  comparison must find a difference, so the guard can see a wrong fast path.
- **The csimp is in effect for callers:** `logLoPt 2 160` here runs in well under a second
  (before: 0.58 s natively for that call alone; T-l05 does about two such).
-/

namespace Risch.Interval.Test.ExpPtE
open Risch.Interval

/-- `expPt`'s signed-off body, verbatim. -/
def expPtRef (y : ℚ) (prec : ℕ) : ℚ × ℚ :=
  let k := halvings y
  let z := y / 2 ^ k
  let n := prec / 2 + 8
  let (s, r) := taylor z n
  let sq (lh : ℚ × ℚ) : ℚ × ℚ :=
    (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
      (dUp (lh.2 * lh.2) (prec + 8)).toRat)
  (List.range k).foldl (fun lh _ => sq lh)
    ((dDown (s - r) (prec + 8)).toRat, (dUp (s + r) (prec + 8)).toRat)

/-- A wrong fast path (control): the upper bound rounded down. -/
def expPtBad (y : ℚ) (prec : ℕ) : ℚ × ℚ :=
  let k := halvings y
  let n := prec / 2 + 8
  let a := y.num
  let b : Nat := y.den * 2 ^ k
  let t := tLoop a b (n - 1) 1 (1, 1, a)
  let m : Nat := b * n * n
  let RN : Int := ((a.natAbs ^ n * (n + 1) : Nat) : Int)
  let sq (lh : ℚ × ℚ) : ℚ × ℚ :=
    (if 0 < lh.1 then (dDown (lh.1 * lh.1) (prec + 8)).toRat else 0,
      (dUp (lh.2 * lh.2) (prec + 8)).toRat)
  (List.range k).foldl (fun lh _ => sq lh)
    ((dDownZ (t.1 * m - RN) (t.2.1 * m) (prec + 8)).toRat,
      (dDownZ (t.1 * m + RN) (t.2.1 * m) (prec + 8)).toRat)

def ys : List ℚ :=
  [0, 1/2, -1/2, 1, -1, 2, -3, 100, -100, 1/3, 7/5, (1 : ℚ) / 2 ^ 40, -(5 : ℚ) / 2 ^ 33, 63/4, -64]
def precs : List ℕ := [0, 1, 8, 24, 64, 160]

#guard ys.all fun y => precs.all fun p => expPt y p == expPtRef y p
#guard ys.any fun y => precs.any fun p => expPtBad y p != expPtRef y p

-- `logLoPt` at the precision T-l05 needs (through the compiled `expPt`): a finite answer.
#guard (logLoPt 2 160).isSome

end Risch.Interval.Test.ExpPtE
