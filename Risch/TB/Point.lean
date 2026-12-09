import Risch.TB.Builder

/-!
# ADR 0055: the point layer of the configuration over `FQ k` (amendment S′)

Moved verbatim from `Risch/TB/Interface.lean` (amendment S′, ADR 0051 v3.10 item 3: the point layer
sits below C-S9c, `Risch/TB/PointExists.lean`, which `searchPt` uses), with ADR 0051's per-entry
check `outSpanAt` and its stop condition `decEntry` (C-D17c′, C-D17c) added.
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open scoped Differential

/-- **TB-D8 (v3, H4). A representative of `FQ`'s elements: an untrusted argument** of the run (every
use is checked, `FQ.mk r = x`), so `Risch/` needs no `@[implemented_by]` (ADR 0052 R2(a)). The
compiled one (`Quot.unquot`) lives with the runner and the tests, outside `Risch/`; every statement
holds for every representative. -/
abbrev FQRep := ∀ {n : ℕ}, FQ n → FQpair n

namespace FQOps

open Risch.FF

/-- A checked representative. -/
def rep? (rep : FQRep) {k : ℕ} (x : FQ k) : Option (FQpair k) :=
  let r := rep x
  if FQ.mk r = x then some r else none

mutual
/-- Evaluation of a sparse polynomial at a rational point. -/
def evalSP (pt : ℕ → ℚ) : SP → ℚ
  | .c z => z
  | .p v ts => evalTs pt v ts
def evalTs (pt : ℕ → ℚ) (v : ℕ) : List (ℕ × SP) → ℚ
  | [] => 0
  | (d, a) :: ts => evalSP pt a * pt v ^ d + evalTs pt v ts
end

/-- The value of a checked representative at a point (`none` if its denominator vanishes). -/
def evalAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (x : FQ k) : Option ℚ := do
  let r ← rep? rep x
  let d := evalSP pt r.d.val
  if d = 0 then none else some (evalSP pt r.n.val / d)

/-- The points tried (two). -/
def points : List (ℕ → ℚ) := [fun i => (3 + 2 * i : ℚ), fun i => (7 + 5 * i : ℚ)]

/-- One refinement step of a list of naturals toward a coprime base: the first pair with a common
factor `g > 1` is replaced by `g`, `a/g`, `b/g` (ones dropped). -/
def refineStep (xs : List ℕ) : Option (List ℕ) :=
  let xs := xs.filter (· > 1)
  (List.range xs.length).findSome? fun i => (List.range xs.length).findSome? fun j =>
    if i < j then
      let a := xs.getD i 1; let b := xs.getD j 1; let g := Nat.gcd a b
      if g > 1 then
        some (((xs.eraseIdx j).eraseIdx i ++ [g, a / g, b / g]).filter (· > 1))
      else none
    else none

/-- A coprime base of the naturals `> 1` in `xs` (gcd refinement, fuel; untrusted: every use checks
the reconstruction). -/
def cbase : ℕ → List ℕ → List ℕ
  | 0, xs => xs.filter (· > 1)
  | fuel + 1, xs => match refineStep xs with
    | some ys => cbase fuel ys
    | none => (xs.filter (· > 1)).eraseDups

/-- The multiplicity of `f > 1` in `n ≥ 1`. -/
def multB : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, f, n => if f > 1 ∧ n > 0 ∧ n % f = 0 then multB fuel f (n / f) + 1 else 0

/-- Exponent vectors of nonzero rationals over a coprime base of their numerators and denominators
(signs dropped), as elements of `ℚ(x)` (`Σ eᵢ xⁱ`) so that `spanQS` decides their `ℚ`-span exactly;
`none` unless every rational is reconstructed exactly from its vector. -/
def expVecs (qs : List ℚ) : Option (List (LvlK ℚ 0)) :=
  let ns := qs.flatMap fun q => [q.num.natAbs, q.den]
  -- (amendment F, ADR 0051 v3.2 re-review R-1) the fuel from the size: each refinement step divides
  -- the product of the list (ones dropped) by `g ≥ 2`, so `log₂ (Π ns) + 1` steps reach a coprime
  -- base (v3's `8·n² + 8` was a count, and `[2, 6¹⁴⁰]` ran out of it)
  let ps := cbase (Nat.log 2 ns.prod + 1) ns
  let e (f n : ℕ) : ℕ := multB (Nat.log 2 n + 1) f n
  let ok := qs.all fun q =>
    (ps.map fun f => f ^ e f q.num.natAbs).prod = q.num.natAbs ∧
      (ps.map fun f => f ^ e f q.den).prod = q.den
  -- (amendment, the lead 2026-11-25, decision 2) the base is checked here, not assumed of `cbase`
  -- (whose fuel can run out): every element `> 1` and the elements pairwise coprime
  let cop := ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)
  if !(ok && cop) then none else
  some <| qs.map fun q => (ps.zipIdx.map fun pi =>
    LvlK.cst 0 ((((e pi.1 q.num.natAbs : ℤ) - (e pi.1 q.den : ℤ) : ℤ) : ℚ)) * LvlK.x 0 ^ pi.2).sum

/-- Independence of `bs ++ [κ]` certified at a point: every exponent vector outside the span of the
earlier ones (sound: TB-S10a). -/
def indepAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match expVecs qs with
    | none => false
    | some vs =>
    (List.range vs.length).all fun i =>
      let pre := vs.take i
      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD i 0)).isNone

/-- A candidate relation `κ^N = ± Π bᵢ^{mᵢ}` from a point (checked by the builder). -/
def relAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) :
    Option (ℕ × List ℤ) := do
  let qs ← (bs ++ [κ]).mapM (evalAt rep pt)
  if qs.any (· = 0) then none else
  let vs ← expVecs qs
  let pre := vs.take bs.length
  let r ← spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)
  let N := denL r
  let m := (List.finRange pre.length).map fun j => ((N : ℚ) * r j).num
  if 0 < N ∧ npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 then
    pure (N, m) else none

/-- `ℕ → ℤ`, onto: `0, −1, 1, −2, 2, …` (amendment S, ADR 0051 v3.8). -/
def zz (n : ℕ) : ℚ := if n % 2 = 0 then ((n / 2 : ℕ) : ℚ) else -(((n + 1) / 2 : ℕ) : ℚ)

/-- The `i`-th component of `n` under iterated `Nat.unpair`. -/
def ptComp : ℕ → ℕ → ℕ
  | n, 0 => n.unpair.1
  | n, i + 1 => ptComp n.unpair.2 i

/-- **(amendment S)** The enumeration of integer points: every finitely supported point of `ℤ^ℕ` is
`ptEnum n` for some `n`. -/
def ptEnum (n : ℕ) : ℕ → ℚ := fun i => zz (ptComp n i)

/-- **(amendment S)** The search's fuel. -/
def searchFuel : ℕ := 64

/-- **(amendment S″, untrusted; debt 27 step 0b)** The first `c` primes (a prime below `20c + 30`
for every `c` used here). -/
def nzPrimes (c : ℕ) : List ℕ := ((List.range (20 * c + 30)).filter fun n => Nat.Prime n).take c

/-- **(amendment S″)** The `j`-th point with every coordinate `0..k` nonzero: coordinate `i` is the
`((k+1)·j + i)`-th prime, signed `(−1)^j`; coordinates past `k` are `0`. -/
def nzPt (k j : ℕ) : ℕ → ℚ :=
  let ps := nzPrimes ((k + 1) * (j + 1))
  fun i => if i ≤ k then (if j % 2 = 0 then 1 else -1) * ((ps.getD ((k + 1) * j + i) 2 : ℕ) : ℚ)
    else 0

/-- **(amendment S″)** The number of such points tried. -/
def nzFuel : ℕ := 16

/-- **(amendment S′; ADR 0051 C-D17c′, v3.3 R-2) `κ` outside the span of `bs` at a point**: every
value defined and nonzero, the exponent vectors exist, and `κ`'s vector is outside the `ℚ`-span of
`bs`'s. Unlike `indepAt`, it says nothing about `bs` itself, so a dependent prefix does not block it
(sound: ADR 0051's C-S9a′, `outSpanAt_sound`). -/
def outSpanAt (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  match (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => false
  | some qs =>
    if qs.any (· = 0) then false else
    match expVecs qs with
    | none => false
    | some vs =>
      let pre := vs.take bs.length
      (spanQS (k := 0) (fun j : Fin pre.length => pre.get j) (vs.getD bs.length 0)).isNone

/-- **(amendment S′; ADR 0051 C-D17c, v3.3 R-2) A point decides an entry** `κ` against the entries
before it, `bs`: `κ` is outside their span there (`outSpanAt`), or `relAt` gives a relation that its
exact check (`npowB` in `FQ k`, not at the point) accepts. -/
def decEntry (rep : FQRep) {k : ℕ} (pt : ℕ → ℚ) (bs : List (FQ k)) (κ : FQ k) : Bool :=
  outSpanAt rep pt bs κ || (relAt rep pt bs κ).isSome

end FQOps

end Risch.TB
