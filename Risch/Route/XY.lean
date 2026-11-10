import Risch.Build.Expr
import Risch.G0.Defs
import Risch.G0.Sub.Defs

/-!
# ADR 0014, R1: `toXY` and its meaning lemma (F1–F3, K1)

Signed off 2026-11-10 (ADR 0014, Appendix A). F1–F3 are the signed-off text, verbatim; K1 is
`toXY_sound`.

`toXY` computes the routed problem `(route, n, a, src)` of an ADR 0008 expression **from `e`**
(rule 9c), syntactically: radical nodes `exp(c · log a)`, linear exponentials `exp(q · x)`, the
radicand's `log a` as a step. K1 says that in every exp/log structure in which `e` is defined the
problem has values `y`, `θ` satisfying its equations, with the source integrand's value `e`'s,
and that they generate the same field as `X` and the subterms' values.
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.G0 Risch.G0.Sub
open scoped Differential

/-! ## F1: atoms -/

/-- **F1.** A radical node `exp(c · log a)`. -/
def radNode? : Expr → Option (ℚ × Expr)
  | .exp (.mul (.rat c) (.log a)) => some (c, a)
  | _ => none

/-- **F1.** A linear exponential `exp x` or `exp(q · x)`, `q ≠ 0`. -/
def linExp? : Expr → Option ℚ
  | .exp .x => some 1
  | .exp (.mul (.rat q) .x) => if q = 0 then none else some q
  | _ => none

/-- `exp` or `log`. -/
def isExpLog : Expr → Bool
  | .exp _ | .log _ => true
  | _ => false

/-- **F1.** The radicand and `n`: the radical nodes with `c ∉ ℤ` must share one radicand;
`n` is the lcm of their denominators. `some none`: no such node; `none`: two radicands. -/
def radicand (e : Expr) : Option (Option (Expr × ℕ)) :=
  e.subterms.foldl (fun acc s => do
    let cur ← acc
    match radNode? s with
    | some (c, a) =>
      if c.den = 1 then pure cur else
      match cur with
      | none => pure (some (a, c.den))
      | some (a', N) => if a = a' then pure (some (a', Nat.lcm N c.den)) else none
    | none => pure cur) (some none)

/-- The positive rational gcd of a list (`0` for the empty list): gcd of numerators over lcm of
denominators. -/
def ratGcd (qs : List ℚ) : ℚ :=
  ((qs.foldl (fun g q => Nat.gcd g q.num.natAbs) 0 : ℕ) : ℚ) /
    ((qs.foldl (fun l q => Nat.lcm l q.den) 1 : ℕ) : ℚ)

/-- `v^k` for an integer `k`. -/
def zpowXY (v : XYExpr) (k : ℤ) : XYExpr :=
  if 0 ≤ k then .pow v k.toNat else .inv (.pow v (-k).toNat)

/-- **F1.** The atoms' table lookup, then the structure. An `exp`/`log` node that is not an atom
has no translation. -/
def tr (env : List (Expr × XYExpr)) (e : Expr) : Option XYExpr :=
  match env.lookup e with
  | some v => some v
  | none =>
    match e with
    | .x => some .x
    | .rat q => some (.rat q)
    | .add a b => do pure (.add (← tr env a) (← tr env b))
    | .mul a b => do pure (.mul (← tr env a) (← tr env b))
    | .neg a => do pure (.neg (← tr env a))
    | .inv a => do pure (.inv (← tr env a))
    | .zpow a k => do pure (zpowXY (← tr env a) k)
    | .exp _ | .log _ => none

/-- The subterms visible outside the atoms (an atom is listed, its inside is not). -/
def visible (isAtom : Expr → Bool) : Expr → List Expr
  | e@(.x) | e@(.rat _) => [e]
  | e@(.add a b) | e@(.mul a b) =>
      if isAtom e then [e] else e :: (visible isAtom a ++ visible isAtom b)
  | e@(.neg a) | e@(.inv a) | e@(.zpow a _) | e@(.exp a) | e@(.log a) =>
      if isAtom e then [e] else e :: visible isAtom a

/-! ## F2: the radicand as a rational function -/

/-- **F2.** An `exp`/`log`-free expression as an element of `ℚ(·)`, reading `x` as `xv` (or
rejecting `x`, `xv = none`) and the atoms by `atom`. `none` on an inverse of zero. -/
def toLvl0 (xv : Option (Lvl 0)) (atom : Expr → Option (Lvl 0)) : Expr → Option (Lvl 0)
  | e@(.x) => (atom e).orElse fun _ => xv
  | e@(.rat q) => (atom e).orElse fun _ => some (q : Lvl 0)
  | e@(.add a b) => (atom e).orElse fun _ => do pure ((← toLvl0 xv atom a) + (← toLvl0 xv atom b))
  | e@(.mul a b) => (atom e).orElse fun _ => do pure ((← toLvl0 xv atom a) * (← toLvl0 xv atom b))
  | e@(.neg a) => (atom e).orElse fun _ => do pure (-(← toLvl0 xv atom a))
  | e@(.inv a) => (atom e).orElse fun _ => do
      let v ← toLvl0 xv atom a
      if v = 0 then none else pure v⁻¹
  | e@(.zpow a k) => (atom e).orElse fun _ => do
      let v ← toLvl0 xv atom a
      if k < 0 ∧ v = 0 then none else pure (v ^ k)
  | e@(.exp _) | e@(.log _) => atom e

/-! ## F3: the problem -/

/-- **F3.** The route. -/
inductive RouteKind where
  | g0
  | sub (k : SubKind)
  deriving DecidableEq, Repr

/-- **F3.** The problem `toXY` computes from `e`: the route, `yⁿ = a` (`a ∈ ℚ(x)` for `g0`,
`a ∈ ℚ(u)`, `u` read as `θ₀`, for `sub`), and the source. Problem data only (rule 9c). -/
structure XYProblem where
  kind : RouteKind
  n : ℕ
  a : Lvl 0
  src : Source

/-- The atoms for the radical (`exp(c·log a) ↦ y^{n·c}`). -/
def radAtoms (e a : Expr) (n : ℕ) : List (Expr × XYExpr) :=
  e.subterms.filterMap fun s => match radNode? s with
    | some (c, a') => if a' = a then some (s, zpowXY .y (c * n).num) else none
    | none => none

/-- The atoms for `θ₀ = exp(q₀·x)` (`exp(q·x) ↦ θ₀^{q/q₀}`). -/
def expAtoms (e : Expr) (q₀ : ℚ) : List (Expr × XYExpr) :=
  e.subterms.filterMap fun s => (linExp? s).map fun q => (s, zpowXY (.gen 0) (q / q₀).num)

/-- The steps: the visible non-atom `exp`/`log` subterms in `e.subterms` order, then `extra`
(the radicand's `log a`) if it is not among them. -/
def stepNodes (e : Expr) (atoms : List (Expr × XYExpr)) (extra : Option Expr) : List Expr :=
  let isAtom := fun s => (atoms.lookup s).isSome
  let vis := visible isAtom e
  let ss := e.subterms.filter fun s => isExpLog s && !isAtom s && vis.contains s
  match extra with
  | some l => if ss.contains l then ss else ss ++ [l]
  | none => ss

/-- A step node's source step, its argument translated. -/
def srcStep (env : List (Expr × XYExpr)) : Expr → Option SrcStep
  | .exp b => do pure ⟨.exp, ← tr env b⟩
  | .log b => do pure ⟨.log, ← tr env b⟩
  | _ => none

/-- Assemble the problem from the atoms (`θ₀`'s step first for `sub`). -/
def assemble (e : Expr) (kind : RouteKind) (n : ℕ) (a : Lvl 0) (atoms : List (Expr × XYExpr))
    (θ₀ : Option SrcStep) (extra : Option Expr) : Option XYProblem := do
  let nodes := stepNodes e atoms extra
  let off := if θ₀.isSome then 1 else 0
  let env := atoms ++ nodes.zipIdx.map fun p => (p.1, XYExpr.gen (p.2 + off))
  let steps ← nodes.mapM (srcStep env)
  let f ← tr env e
  pure ⟨kind, n, a, ⟨θ₀.toList ++ steps, f⟩⟩

/-- **F3. `toXY`**: the routed problem of `e`, or `none`. -/
def toXY (e : Expr) : Option XYProblem := do
  let lins := e.subterms.filterMap linExp?
  let q₀ := ratGcd lins
  match ← radicand e with
  | none =>
    -- no radical: the exp-pair route, `n = 1`, `y = θ₀`
    if (lins.eraseDups.length < 2) then none else
    assemble e (.sub (.exp q₀)) 1 (Lvl.x 0) (expAtoms e q₀)
      (some ⟨.exp, .mul (.rat q₀) .x⟩) none
  | some (a, n) =>
    let rad := radAtoms e a n
    let inner := a.subterms.filter isExpLog
    if inner.isEmpty then
      -- `a ∈ ℚ(x)`
      let av ← toLvl0 (some (Lvl.x 0)) (fun _ => none) a
      assemble e .g0 n av rad none (some (.log a))
    else if inner.all (fun s => (linExp? s).isSome) then
      -- `a ∈ ℚ(θ₀)`, `θ₀ = exp(q₀·x)`; no other `x` in `a`
      let ex := expAtoms e q₀
      let av ← toLvl0 none (fun s => (linExp? s).map fun q => (Lvl.x 0) ^ (q / q₀).num) a
      assemble e (.sub (.exp q₀)) n av (rad ++ ex) (some ⟨.exp, .mul (.rat q₀) .x⟩)
        (some (.log a))
    else if inner = [.log .x] then
      -- `a ∈ ℚ(θ₀)`, `θ₀ = log x`
      let av ← toLvl0 none (fun s => if s = .log .x then some (Lvl.x 0) else none) a
      assemble e (.sub .log) n av (rad ++ [(.log .x, .gen 0)]) (some ⟨.log, .x⟩) (some (.log a))
    else none

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- The value of `θ₀` (route `sub`) or `x` (route `g0`): what `u` (`Lvl.x 0`) is read as in the
radicand. -/
def RouteKind.uVal (X : L) (θ : ℕ → L) : RouteKind → L
  | .g0 => X
  | .sub _ => θ 0

/-- **K1 (the meaning lemma of `toXY`).** In every exp/log structure in which `e` is defined
there are `y` and generator values `θ` with: `yⁿ = a` (read at `x` or `θ₀`), `y ≠ 0`; each
source step's law, in `x`, `y` and the earlier generators, with its argument nonzero (log) or its
value nonzero (exp); the source integrand's value is `e`'s; and every subterm's value, `y` and
the generators lie in the field generated by `X`, `y` and the generators, resp. by `X` and the
subterms' values. -/
theorem toXY_sound [CharZero L] (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y : L) (θ : ℕ → L),
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = p.kind.uVal X θ → y ^ p.n = ev p.a) ∧ y ≠ 0 ∧
      (∀ (i : ℕ) (st : SrcStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X y θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X y θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X y θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X y θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (insert y (θ '' Set.Iio p.src.steps.length)))) ∧
      (insert y (θ '' Set.Iio p.src.steps.length) ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  sorry

end Meaning

end Risch.Route
