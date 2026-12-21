import Risch.C7a.Reads
import Risch.GC.C6c7.Main

/-!
# ADR 0065 C7b: several radicals merged into one (definitions C7b-D0..D5)

Signed off as statement draft v1 with amendment v1.1 (ADR 0065 §28.41, §28.42); copied verbatim from
`~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean` (the statements are in `Front.lean`, `Check.lean`, `Bridge.lean`).

Merge-only first cut (lead, 2026-12-21): nested radicals and the primitive-element fallback deferred.

- **C7b-D1 `toXYm`** (problem data, computed from `e`): the radicals `rᵢ = bᵢ^(1/nᵢ)`, one per radicand expression
  `bᵢ` (radical nodes with the same base grouped, `nᵢ` the lcm of their exponents' denominators), the source in `x`
  and the `rᵢ`.
- **C7b-D2 witness**: the exponents `e` (and the input `inp`); `m`, `q`, `T` and the curve are computed (D3).
- **C7b-D4 `checkSrcM`** (trusted): an exact identity in `A = ℚ(x)[r]/(rᵢ^nᵢ − aᵢ)`; no numerics.
- Statements: `toXYm_groups`, `toXYm_def`, `notAbsIrr_of_pow` (dependent radicals), `checkSrcM_eval`, `bridgeM`,
  `readsM_of_sound`, `integrateMC_readsM`. The sign lemma is §28.39's (frozen separately).
-/

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

/-! ## C7b-D0: source expressions in `x` and several radicals -/

/-- **C7b-D0.** An expression in `x`, the radicals `r i` and the generators `gen i`. -/
inductive MExpr where
  | x
  | r (i : ℕ)
  | gen (i : ℕ)
  | rat (q : ℚ)
  | add (a b : MExpr)
  | neg (a : MExpr)
  | mul (a b : MExpr)
  | inv (a : MExpr)
  | pow (a : MExpr) (k : ℕ)
  deriving Repr, Inhabited, DecidableEq

/-- A source step: `θ = log(arg)` or `θ = exp(arg)`. -/
structure MStep where
  kind : StepKind
  arg : MExpr
  deriving Repr

/-- The source: the steps and the integrand. -/
structure MSource where
  steps : List MStep
  f : MExpr
  deriving Repr

/-- The value of a source expression. -/
def MExpr.eval {L : Type} [Field L] (x : L) (r θ : ℕ → L) : MExpr → L
  | .x => x
  | .r i => r i
  | .gen i => θ i
  | .rat q => (q : L)
  | .add a b => a.eval x r θ + b.eval x r θ
  | .neg a => -a.eval x r θ
  | .mul a b => a.eval x r θ * b.eval x r θ
  | .inv a => (a.eval x r θ)⁻¹
  | .pow a k => a.eval x r θ ^ k

/-- Every inverse in `f` has a nonzero argument. -/
def MDef {L : Type} [Field L] (x : L) (r θ : ℕ → L) : MExpr → Prop
  | .x | .r _ | .gen _ | .rat _ => True
  | .add a b | .mul a b => MDef x r θ a ∧ MDef x r θ b
  | .neg a | .pow a _ => MDef x r θ a
  | .inv a => MDef x r θ a ∧ a.eval x r θ ≠ 0

/-- `v^k` for an integer `k`. -/
def zpowM (v : MExpr) (k : ℤ) : MExpr := if 0 ≤ k then .pow v k.toNat else .inv (.pow v (-k).toNat)

/-! ## C7b-D1: the front end `toXYm` (computed from `e`; rule 9c) -/

/-- The real cube root as main's input lowers it (`Tool/Syntax.lean`'s `cbrtE`): `u·(u²)^(−1/3)`. -/
def cbrtE (u : Expr) : Expr := .mul u (.exp (.mul (.rat (-1 / 3)) (.log (.zpow u 2))))

/-- **The cube radicals**: each `u` with `cbrtE u` a subterm, once (first-occurrence order). -/
def cubeBases (e : Expr) : List Expr :=
  (e.subterms.filterMap fun s => match s with
    | .mul u (.exp (.mul (.rat c) (.log (.zpow u' 2)))) => if c = -1 / 3 ∧ u = u' then some u else none
    | _ => none).eraseDups

/-- A radical node `exp(c·log(u²))` of a cube radical `u` with `3c ∈ ℤ`: it reads `(r/u)^(−3c)`. -/
def cubeNode? (cs : List Expr) (c : ℚ) (b : Expr) : Option ℕ :=
  match b with
  | .zpow u 2 => if (3 * c).den = 1 then cs.findIdx? (· == u) else none
  | _ => none

/-- The radicals: each radicand of a radical node `exp(c·log b)` with `c ∉ ℤ`, once, in first-occurrence order,
with the lcm of the denominators of its nodes' exponents (**grouping**: `√x` and `∛x` give one radical `x^(1/6)`). -/
def radBases (e : Expr) : List (Expr × ℕ) :=
  e.subterms.foldl (fun acc s =>
    match radNode? s with
    | some (c, b) =>
      if c.den = 1 ∨ (cubeNode? (cubeBases e) c b).isSome then acc else
      if acc.any (·.1 == b) then acc.map fun p => if p.1 == b then (p.1, Nat.lcm p.2 c.den) else p
      else acc ++ [(b, c.den)]
    | none => acc) []

/-- The bases of all radical nodes (integer exponents included), once each. -/
def nodeBases (e : Expr) : List Expr :=
  (e.subterms.filterMap fun s => (radNode? s).map (·.2)).eraseDups

/-- **The atoms.** A radical node `exp(c·log b)` with `b = bᵢ` reads `rᵢ^(c·nᵢ)`; one with `c ∈ ℤ` and another
base reads `b^c` (`tr₀ b` its translation, `b` free of `exp`/`log`). -/
def atomsM (e : Expr) (bs : List (Expr × ℕ)) (tr₀ : Expr → Option MExpr) : List (Expr × MExpr) :=
  let cs := cubeBases e
  e.subterms.filterMap fun s => match radNode? s with
    | some (c, b) =>
      match cubeNode? cs c b with
      | some j => (tr₀ (cs.getD j .x)).map fun u =>
          (s, zpowM (.mul (.r (bs.length + j)) (.inv u)) (-(3 * c)).num)
      | none =>
      match bs.findIdx? (·.1 == b) with
      | some i => some (s, zpowM (.r i) (c * (bs.getD i (b, 1)).2).num)
      | none => if c.den = 1 then (tr₀ b).map fun v => (s, zpowM v c.num) else none
    | none => none

/-- The translation through a table of atoms (as C7a's `tr`). -/
def trM (env : List (Expr × MExpr)) (e : Expr) : Option MExpr :=
  match env.lookup e with
  | some v => some v
  | none =>
    match e with
    | .x => some .x
    | .rat q => some (.rat q)
    | .add a b => do pure (.add (← trM env a) (← trM env b))
    | .mul a b => do pure (.mul (← trM env a) (← trM env b))
    | .neg a => do pure (.neg (← trM env a))
    | .inv a => do pure (.inv (← trM env a))
    | .zpow a k => do pure (zpowM (← trM env a) k)
    | .exp _ | .log _ => none

/-- The steps: the visible non-atom `exp`/`log` subterms, then `log bᵢ` for every node base not among them. -/
def stepNodesM (e : Expr) (atoms : List (Expr × MExpr)) : List Expr :=
  let isAtom := fun s => (atoms.lookup s).isSome
  let vis := visible isAtom e
  let ss := e.subterms.filter fun s => isExpLog s && !isAtom s && vis.contains s
  ss ++ ((nodeBases e).map Expr.log).filter (fun l => !ss.contains l)

/-- A step node's source step. -/
def srcStepM (env : List (Expr × MExpr)) : Expr → Option MStep
  | .exp b => do pure ⟨.exp, ← trM env b⟩
  | .log b => do pure ⟨.log, ← trM env b⟩
  | _ => none

/-- An element of `ℚ(x)` that is constant. -/
def isConstQ (v : Lvl 0) : Bool := v.1.num.natDegree == 0 && v.1.den.natDegree == 0

/-- **C7b-D1. The problem**: the radicands (expressions and values), the indices, the source. Problem data only. -/
structure XYMProblem where
  bases : List Expr
  cube : List Bool
  n : List ℕ
  a : List (Lvl 0)
  src : MSource

/-- **C7b-D1. `toXYm`**: the radicals are the plain ones (`radBases`), then the cube ones (`cubeBases`, index 3);
at least two radicals, each radicand free of `exp`/`log` (no nested radicals) and a
non-constant element of `ℚ(x)` (no constant radicals; `toLvl0` with no atoms fails on any `exp`/`log`, so no
nested radicals); the atoms, the steps and the source. -/
def toXYm (e : Expr) : Option XYMProblem := do
  let bs := radBases e ++ (cubeBases e).map fun u => (u, 3)
  if bs.length < 2 then none else
  let avs ← bs.mapM fun p => do
    let v ← toLvl0 (some (Lvl.x 0)) (fun _ => none) p.1
    if isConstQ v then none else pure v
  let atoms := atomsM e (radBases e) (trM [])
  let nodes := stepNodesM e atoms
  let env := atoms ++ nodes.zipIdx.map fun p => (p.1, MExpr.gen p.2)
  let steps ← nodes.mapM (srcStepM env)
  let f ← trM env e
  pure ⟨bs.map (·.1), (List.replicate (radBases e).length false) ++ (cubeBases e).map fun _ => true,
    bs.map (·.2), avs, ⟨steps, f⟩⟩

/-! ## C7b-D3: data computed from the problem and the exponents -/

/-- **C7b-D3.** The merged index: the least `m ≥ 1` with `nᵢ ∣ m·eᵢ` (§28.39). -/
def mergeM (n e : List ℕ) : ℕ := (List.zipWith (fun ni ei => ni / Nat.gcd ni ei) n e).foldl Nat.lcm 1

/-- **C7b-D3.** `q = ∏_{eᵢ > 0} den(aᵢ)` (so `T` is a polynomial). -/
def qM (p : XYMProblem) (ex : List ℕ) : PQ :=
  ((List.zip p.a ex).filter (fun z => 0 < z.2)).foldl (fun acc z => acc * z.1.1.den) 1

/-- **C7b-D3.** `T = q^m ∏ aᵢ^(m eᵢ/nᵢ) = ∏_{eᵢ>0} num(aᵢ)^kᵢ den(aᵢ)^(m−kᵢ)`, `kᵢ = m eᵢ/nᵢ`. -/
def curveTM (p : XYMProblem) (ex : List ℕ) : PQ :=
  let m := mergeM p.n ex
  (List.zip (List.zip p.a p.n) ex).foldl (fun acc z =>
    if z.2 = 0 then acc else
    let k := m * z.2 / z.1.2
    acc * z.1.1.1.num ^ k * z.1.1.1.den ^ (m - k)) 1

/-- **C7b-D3.** The curve `w^m − T = 0`. -/
def curveM (p : XYMProblem) (ex : List ℕ) : Curve := ⟨mergeM p.n ex, (-curveTM p ex) :: List.replicate (mergeM p.n ex - 1) 0⟩

/-! ## C7b-D4: arithmetic in `A = ℚ(x)[r]/(rᵢ^nᵢ − aᵢ)` and the check -/

/-- Elements of `A`, dense in the reduced monomials `r^α` (`αᵢ < nᵢ`), index `Σ αᵢ·∏_{j<i} nⱼ`. -/
abbrev AP := List (Lvl 0)

/-- The exponent vector of an index. -/
def vecOf : List ℕ → ℕ → List ℕ
  | [], _ => []
  | n :: ns, j => (j % n) :: vecOf ns (j / n)

/-- The index of a reduced exponent vector. -/
def idxOf : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | n :: ns, α => α.headD 0 + n * idxOf ns α.tail

def apGet (u : AP) (j : ℕ) : Lvl 0 := u.getD j 0

def apZero (n : List ℕ) : AP := List.replicate n.prod 0

def apAdd (u v : AP) : AP := (List.range (max u.length v.length)).map fun j => apGet u j + apGet v j

def apNeg (u : AP) : AP := u.map (- ·)

def apScale (c : Lvl 0) (u : AP) : AP := u.map (c * ·)

/-- `c·r^α`, reduced: `αᵢ = qᵢnᵢ + ρᵢ` gives `c·∏ aᵢ^qᵢ·r^ρ`. -/
def apMono (n : List ℕ) (a : List (Lvl 0)) (α : List ℕ) (c : Lvl 0) : AP :=
  let ρ := List.zipWith (· % ·) α n
  let coef := (List.zip (List.zipWith (· / ·) α n) a).foldl (fun acc z => acc * z.2 ^ z.1) c
  (apZero n).set (idxOf n ρ) coef

def apMul (n : List ℕ) (a : List (Lvl 0)) (u v : AP) : AP :=
  (List.range u.length).foldl (fun acc j => (List.range v.length).foldl (fun acc' l =>
    apAdd acc' (apMono n a (List.zipWith (· + ·) (vecOf n j) (vecOf n l)) (apGet u j * apGet v l))) acc)
    (apZero n)

def apPow (n : List ℕ) (a : List (Lvl 0)) (u : AP) : ℕ → AP
  | 0 => apMono n a [] 1
  | k + 1 => apMul n a (apPow n a u k) u

def apIsZero (u : AP) : Bool := u.all (· == 0)

/-- **C7b-D4.** The source as a fraction `N/M` over `A`. `none` on a generator (not algebraic), a radical index out
of range, or an inverse of `0`. -/
def fracGCm (n : List ℕ) (a : List (Lvl 0)) : MExpr → Option (AP × AP)
  | .x => some (apMono n a [] (Lvl.x 0), apMono n a [] 1)
  | .r i => if i < n.length then some (apMono n a ((List.range n.length).map fun j => if j = i then 1 else 0) 1,
      apMono n a [] 1) else none
  | .gen _ => none
  | .rat q => some (apMono n a [] (q : Lvl 0), apMono n a [] 1)
  | .add u v => do
    let (nu, mu) ← fracGCm n a u
    let (nv, mv) ← fracGCm n a v
    pure (apAdd (apMul n a nu mv) (apMul n a nv mu), apMul n a mu mv)
  | .neg u => do
    let (nu, mu) ← fracGCm n a u
    pure (apNeg nu, mu)
  | .mul u v => do
    let (nu, mu) ← fracGCm n a u
    let (nv, mv) ← fracGCm n a v
    pure (apMul n a nu nv, apMul n a mu mv)
  | .inv u => do
    let (nu, mu) ← fracGCm n a u
    if apIsZero nu then none else pure (mu, nu)
  | .pow u k => do
    let (nu, mu) ← fracGCm n a u
    pure (apPow n a nu k, apPow n a mu k)

/-- **C7b-D4.** `w = q·∏ rᵢ^eᵢ` as an element of `A`. -/
def wA (p : XYMProblem) (ex : List ℕ) : AP := apMono p.n p.a ex (Frac.ofP (qM p ex))

/-- **C7b-D4. The source check** (trusted): shape (`k` exponents, each `eᵢ < nᵢ`, `m ≥ 2`), the curve is `curveM`,
`den ≠ 0`, `m` coefficients, and `N·den ≡ M·Σⱼ numⱼ·w^j` in `A` for `fracGCm`'s `N/M`. -/
def checkSrcM (p : XYMProblem) (ex : List ℕ) (inp : AlgInput) : Bool :=
  let m := mergeM p.n ex
  ex.length == p.n.length && p.a.length == p.n.length &&
  (List.zipWith (fun ei ni => decide (ei < ni)) ex p.n).all id && decide (2 ≤ m) &&
  decide (inp.C.n = (curveM p ex).n) && decide (inp.C.low = (curveM p ex).low) &&
  inp.den != 0 && inp.num.length == m &&
  match fracGCm p.n p.a p.src.f with
  | some (N, M) =>
    let w := wA p ex
    let G := (List.range m).foldl (fun acc j =>
      apAdd acc (apScale (Frac.ofP (inp.num.getD j 0)) (apPow p.n p.a w j))) (apZero p.n)
    apIsZero (apAdd (apMul p.n p.a G M) (apNeg (apScale (Frac.ofP inp.den) N)))
  | none => false

/-- **C7b-D5.** The producer (untrusted): exponents and the input. -/
abbrev ProducerM := XYMProblem → Option (List ℕ × AlgInput)

end Risch.C7b
