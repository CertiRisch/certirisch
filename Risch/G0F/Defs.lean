import Risch.G0.Defs
import Risch.Structure.Switch

/-!
# ADR 0031 (G0-F): the definitions D1–D7, verbatim from Appendix A

Signed off by the lead (2026-11-15) as draft v3 (`notes/decisions/0031-g0f-genus0-general-curves.md`).
The statements are proved in the other files of `Risch/G0F/`; the controls C1–C4 are in
`Test/G0FControls.lean`.

* **G0F-D1** `RExpr`, `Node`, `G0FInput`: the user's integrand, translated syntactically
  (`b^{p/q} ↦ pow (root i) p`, node `i = (b, q)`; no combining of radicals).
* **G0F-D2** `AW`, the radical algebra `A = ℚ(x)[T₀,…,T_{k−1}]/(Tᵢ^{qᵢ} − baseᵢ)` as nested
  lists (level `j + 1` = polynomials in `T_j` of degree `< q_j` over level `j`), its operations,
  and `RExpr.evalA` (inverses: exact at level 0, else a witness `u` with `u·e = 1`).
* **G0F-D3** `Factor`, `G0FCert`: the witnesses (inverse witnesses; for each factor `F_j`, its
  coordinate `coord_j` and parametrization `X_j`, `W_j`).
* **G0F-D4** `checkParamF`, `checkG0F`: `Π_j F_j(E) = 0` in `A`, and for every `j`,
  `F_j(X_j, W_j) = 0`, `coord_j(X_j, W_j) = t`, `deg X_j = deg F_j ≥ 1`.
* **G0F-D5** `G0FResult`, `runG0F`: the run; each factor's `W_j·X_j′` by v1's `risch` on
  `Tower.base` (rational integration).
* **G0F-D6** `G0FRealization`, `RExpr.evalL`: what the input means in a differential field `L`:
  `x′ = 1`, and **each node takes any root** (`rᵢ^{qᵢ} = baseᵢ`, no branch chosen).
* **G0F-D7** `G0FResult.Holds`: the meaning, with **the source equation** `ρ(W_j) = E`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## G0F-D1: the source -/

/-- **G0F-D1.** An integrand in `x` and radical nodes. `root i` is node `i`'s value; a power
`b^{p/q}` is written `pow (root i) p` (or `inv (pow (root i) (-p))`) with node `i = (b, q)`. -/
inductive RExpr where
  | x
  | rat (q : ℚ)
  | add (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)
  | inv (a : RExpr)
  | pow (a : RExpr) (k : ℕ)
  | root (i : ℕ)
  deriving Repr, Inhabited

/-- **G0F-D1.** A radical node: a value `r` with `r^q = base`; `base` may use earlier nodes. -/
structure Node where
  base : RExpr
  q : ℕ
  deriving Repr, Inhabited

/-- **G0F-D1.** The problem: the nodes, in order, and the integrand. All of it is the user's
input as translated syntactically (no witness). -/
structure G0FInput where
  nodes : List Node
  f : RExpr
  deriving Repr, Inhabited

/-- The largest node index an expression uses, plus one (`0`: none). -/
def RExpr.refs : RExpr → ℕ
  | .x | .rat _ => 0
  | .add a b | .mul a b => max a.refs b.refs
  | .neg a | .inv a | .pow a _ => a.refs
  | .root i => i + 1

/-! ## G0F-D2: the radical algebra -/

/-- **G0F-D2.** An element of the radical algebra, read at a level `j` (passed separately):
level 0 is `c a`, `a ∈ ℚ(x)` (`Lvl 0`); level `j + 1` is `p cs`, a polynomial in `T_j` (the
coefficient list, ascending) over level `j`. A `c a` read at a higher level is the constant `a`. -/
inductive AW where
  | c (a : Lvl 0)
  | p (cs : List AW)
  deriving Inhabited

namespace AW

/-- The constant `a` at level `j`. -/
def const : ℕ → Lvl 0 → AW
  | 0, a => .c a
  | j + 1, a => .p [const j a]

def zero (j : ℕ) : AW := const j 0
def one (j : ℕ) : AW := const j 1

/-- The coefficient list of an element read at level `j + 1`. -/
def coeffs (j : ℕ) : AW → List AW
  | .c a => [const j a]
  | .p cs => cs

/-- The level-0 value of an element read at level 0. -/
def val0 : AW → Lvl 0
  | .c a => a
  | .p _ => 0

def add : ℕ → AW → AW → AW
  | 0, a, b => .c (a.val0 + b.val0)
  | j + 1, a, b =>
    let u := a.coeffs j
    let v := b.coeffs j
    .p ((List.range (max u.length v.length)).map fun i => add j (u.getD i (zero j)) (v.getD i (zero j)))

def neg : ℕ → AW → AW
  | 0, a => .c (-a.val0)
  | j + 1, a => .p ((a.coeffs j).map (neg j))

def isZero : ℕ → AW → Bool
  | 0, a => decide (a.val0 = 0)
  | j + 1, a => (a.coeffs j).all (isZero j)

/-- The level-0 value, if every coefficient of a positive power of every `T` is zero. -/
def toBase? : ℕ → AW → Option (Lvl 0)
  | 0, a => some a.val0
  | j + 1, a =>
    let u := a.coeffs j
    if (u.drop 1).all (isZero j) then toBase? j (u.getD 0 (zero j)) else none

/-- **Multiplication** at level `j`, given the indices `qs k` and the bases `bs.getD k` (node
`k`'s base, read at level `k`). After the plain product, `T_j^{q+m}` is replaced by
`base_j·T_j^m`, from the top down. -/
def mul (qs : ℕ → ℕ) (bs : List AW) : ℕ → AW → AW → AW
  | 0, a, b => .c (a.val0 * b.val0)
  | j + 1, a, b =>
    let u := a.coeffs j
    let v := b.coeffs j
    let q := qs j
    let base := bs.getD j (zero j)
    let prod : List AW := (List.range (u.length + v.length - 1)).map fun k =>
      ((List.range (k + 1)).map fun i => mul qs bs j (u.getD i (zero j)) (v.getD (k - i) (zero j))).foldl
        (add j) (zero j)
    let red := (List.range prod.length).foldl (fun (w : List AW) _ =>
      if w.length ≤ q then w else
        let d := w.length - 1
        let c := w.getD d (zero j)
        let w' := w.take d
        (List.range (max w'.length (d - q + 1))).map fun i =>
          if i = d - q then add j (w'.getD i (zero j)) (mul qs bs j c base) else w'.getD i (zero j)) prod
    .p red

/-- `T_i` at level `j` (`i < j`; else `0`). -/
def gen : ℕ → ℕ → AW
  | 0, _ => .c 0
  | j + 1, i => if i = j then .p [zero j, one j] else .p [gen j i]

/-- `e^k`. -/
def npow (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) (e : AW) (k : ℕ) : AW :=
  (List.range k).foldl (fun acc _ => mul qs bs j acc e) (one j)

/-- `Σ cᵢ eⁱ` (Horner), `cᵢ ∈ ℚ(x)`. -/
def evalPoly (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) (cs : List (Lvl 0)) (e : AW) : AW :=
  cs.foldr (fun c acc => add j (const j c) (mul qs bs j acc e)) (zero j)

end AW

/-- **G0F-D2.** The value of an expression at level `j`, consuming inverse witnesses (in
evaluation order). An inverse is exact when the value is in level 0 (and nonzero); otherwise the
next witness `u` must satisfy `u·v = 1`. `none` on a failed inverse or a node `≥ j`. -/
def RExpr.evalA (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) : RExpr → StateT (List AW) Option AW
  | .x => pure (AW.const j (Lvl.x 0))
  | .rat q => pure (AW.const j (q : Lvl 0))
  | .add a b => do pure (AW.add j (← a.evalA qs bs j) (← b.evalA qs bs j))
  | .neg a => do pure (AW.neg j (← a.evalA qs bs j))
  | .mul a b => do pure (AW.mul qs bs j (← a.evalA qs bs j) (← b.evalA qs bs j))
  | .pow a k => do pure (AW.npow qs bs j (← a.evalA qs bs j) k)
  | .root i => if i < j then pure (AW.gen j i) else failure
  | .inv a => do
    let v ← a.evalA qs bs j
    match AW.toBase? j v with
    | some c => if c = 0 then failure else pure (AW.const j c⁻¹)
    | none => do
      match (← get) with
      | [] => failure
      | u :: rest =>
        set rest
        if AW.isZero j (AW.add j (AW.mul qs bs j u v) (AW.const j (-1))) then pure u
        else failure

/-- The node indices. -/
def qsOf (nodes : List Node) : ℕ → ℕ := fun i => (nodes.getD i default).q

/-- **G0F-D2.** The bases, node by node: node `k`'s base at level `k` (with the bases before it),
consuming inverse witnesses; `none` if one fails. -/
def basesOf (nodes : List Node) : StateT (List AW) Option (List AW) :=
  (List.range nodes.length).foldlM (fun bs k => do
    let b ← (nodes.getD k default).base.evalA (qsOf nodes) bs k
    pure (bs ++ [b])) []

/-- **G0F-D2.** The bases, then the integrand at the top level `k = #nodes`. -/
def evalAll (inp : G0FInput) : StateT (List AW) Option (List AW × AW) := do
  let bs ← basesOf inp.nodes
  let e ← inp.f.evalA (qsOf inp.nodes) bs inp.nodes.length
  pure (bs, e)

/-! ## G0F-D3: the witnesses -/

/-- **G0F-D3.** One factor `F(x, w) = Σ cᵢ(x) wⁱ` with its parametrization `x = X(s)`,
`w = W(s)` and coordinate `s = Σ coordᵢ(x) wⁱ`. -/
structure Factor where
  F : List (Lvl 0)
  coord : List (Lvl 0)
  X : Lvl 0
  W : Lvl 0

/-- **G0F-D3.** The certificate: inverse witnesses (bases first, then the integrand, in
evaluation order) and the factors. Every field is a witness; nothing here is problem data. -/
structure G0FCert where
  invs : List AW
  factors : List Factor

/-! ## G0F-D4: the checkers -/

/-- `natDegree` of a coefficient list (its last nonzero entry). -/
def degW (F : List (Lvl 0)) : ℕ := (F.length - 1 - ((F.reverse.takeWhile (· = 0)).length))

/-- **G0F-D4.** The parametrization check (ADR 0009's `checkParam` with `Yⁿ = a(X)` replaced by
`F(X, W) = 0`): `F(X, W) = 0`, `coord(X, W) = s`, `deg X = deg_w F ≥ 1`. -/
def checkParamF (fa : Factor) : Bool :=
  let n := degW fa.F
  decide (1 ≤ n) &&
  decide (((fa.F.zipIdx.map fun p => subst fa.X p.1 * fa.W ^ p.2).sum) = 0) &&
  decide (evalCoord fa.coord fa.X fa.W = Lvl.x 0) &&
  decide (degX fa.X = n)

/-- **G0F-D4.** The certificate checker: nodes well formed (`q ≥ 2`, the base uses only earlier
nodes), the bases and the integrand evaluate in `A` (all inverse witnesses used), the factors'
product annihilates the integrand in `A`, and every factor passes `checkParamF`. -/
def checkG0F (inp : G0FInput) (c : G0FCert) : Bool :=
  let k := inp.nodes.length
  let qs := qsOf inp.nodes
  (List.range k).all (fun i => decide (2 ≤ qs i) && decide ((inp.nodes.getD i default).base.refs ≤ i)) &&
  decide (inp.f.refs ≤ k) && !c.factors.isEmpty &&
  match (evalAll inp).run c.invs with
  | some ((bs, e), []) =>
    AW.isZero k ((c.factors.map fun fa => AW.evalPoly qs bs k fa.F e).foldl (AW.mul qs bs k) (AW.one k)) &&
    c.factors.all checkParamF
  | _ => false

/-! ## G0F-D5: the run -/

/-- **G0F-D5.** Why the run refused: no certificate, a rejected one, or (never, S7) a factor whose
rational integral v1 did not answer `integral`. -/
inductive RefuseReason where
  | noCertificate
  | certificateRejected
  | rationalNotIntegral
  deriving DecidableEq, Repr

/-- **G0F-D5.** A factor's rational integrand `W·X′` (in `s`; `Tower.base`'s derivation is
`d/ds`). -/
def gF (fa : Factor) : Lvl 0 := fa.W * Tower.base.D fa.X

/-- **G0F-D5 (v2, review L-2).** A v1 certificate for `W·X′` **with its check**: answers carry
`checkTowerIntegral … = true`, as G0's answers carry v1's `RischResult`. -/
abbrev CheckedIC (fa : Factor) :=
  {ic : TowerIntegralCert Tower.base (gF fa) // checkTowerIntegral Tower.base (gF fa) ic = true}

/-- **G0F-D5.** The answer: `integral`, with each factor's checked v1 certificate. -/
inductive G0FResult (inp : G0FInput) where
  | integral (c : G0FCert) (hc : checkG0F inp c = true) (ics : List (Σ fa : Factor, CheckedIC fa))
  | refused (why : RefuseReason)

/-- The checked certificate of an `integral` answer. -/
def icOf? {n : ℕ} {T : Tower n} {g : Lvl n} :
    RischResult T g → Option {ic : TowerIntegralCert T g // checkTowerIntegral T g ic = true}
  | .integral ic h => some ⟨ic, h⟩
  | _ => none

/-- The checked integral certificates of the factors' `W·X′` (v1's `risch` on `Tower.base`). -/
def ratIntegrals (fas : List Factor) : Option (List (Σ fa : Factor, CheckedIC fa)) :=
  fas.mapM fun fa => ((icOf? (risch Tower.base (gF fa))).map fun ic =>
    (⟨fa, ic⟩ : Σ fa : Factor, CheckedIC fa))

/-- **G0F-D5.** The run, for any (untrusted) producer. -/
def runG0F (prod : G0FInput → Option G0FCert) (inp : G0FInput) : G0FResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkG0F inp c = true then
      match ratIntegrals c.factors with
      | some ics => .integral c hc ics
      | none => .refused .rationalNotIntegral
    else .refused .certificateRejected

def G0FResult.tag {inp : G0FInput} : G0FResult inp → String
  | .integral .. => "integral"
  | .refused .noCertificate => "refused:noCertificate"
  | .refused .certificateRejected => "refused:certificateRejected"
  | .refused .rationalNotIntegral => "refused:rationalNotIntegral"

/-! ## G0F-D6: realizations (what the input means) -/

universe u

/-- **G0F-D6.** The value of an expression in a field, given `x` and the node values `r`. The
inverse is the field inverse (`checkG0F` excludes inverting zero: an inverse is exact and nonzero
at level 0, or has a witness `u·v = 1` in `A`). -/
def RExpr.evalL {L : Type u} [Field L] (x : L) (r : ℕ → L) : RExpr → L
  | .x => x
  | .rat q => (q : L)
  | .add a b => a.evalL x r + b.evalL x r
  | .neg a => -a.evalL x r
  | .mul a b => a.evalL x r * b.evalL x r
  | .inv a => (a.evalL x r)⁻¹
  | .pow a k => a.evalL x r ^ k
  | .root i => r i

/-- **G0F-D6 (v2, review L-5).** An element of `A` read in a field `L`: level 0 through `ev`,
level `j + 1` as `Σᵢ cᵢ·r_j^i`. (The evaluation `A → L` of S1.) -/
def AW.toL {L : Type u} [Field L] (ev : Lvl 0 →+* L) (r : ℕ → L) : ℕ → AW → L
  | 0, a => ev a.val0
  | j + 1, a => ((a.coeffs j).zipIdx.map fun p => AW.toL ev r j p.1 * r j ^ p.2).sum

/-- **G0F-D6. A realization**, over the constants `C`: `ℚ(x) ⊆ L` with `x′ = 1`, and a value
`rᵢ` for every node with `rᵢ^{qᵢ} = baseᵢ` (evaluated in `x` and the earlier values). **No branch
is chosen:** any root is a realization. Constants are `C`. -/
structure G0FRealization (inp : G0FInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  x_deriv : (ev (Lvl.x 0))′ = 1
  r : ℕ → L
  rad : ∀ i < inp.nodes.length,
    r i ^ (inp.nodes.getD i default).q = (inp.nodes.getD i default).base.evalL (ev (Lvl.x 0)) r
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The integrand's value in a realization. -/
def G0FRealization.srcVal {inp : G0FInput} (R : G0FRealization inp C L) : L :=
  inp.f.evalL (R.ev (Lvl.x 0)) R.r

/-- `F(x, w)` in `L`, with `F`'s coefficients read by `ev`. -/
def Factor.evalAt (fa : Factor) (ev : Lvl 0 →+* L) (w : L) : L :=
  (fa.F.zipIdx.map fun p => ev p.1 * w ^ p.2).sum

/-- `coord(x, w)` in `L`: the coordinate map's value at `s`. -/
def Factor.coordAt (fa : Factor) (ev : Lvl 0 →+* L) (w : L) : L :=
  (fa.coord.zipIdx.map fun p => ev p.1 * w ^ p.2).sum

/-! ## G0F-D7: the meaning -/

/-- **G0F-D7 (v2: one certificate's clause, named).** In `R`, the factor `fa` with the v1
certificate `ic` reads the integrand: `F(x, E) = 0`, and some `ρ : ℚ(s) → L` has `ρ(X) = x` and
**`ρ(W) = E` (the source equation)**, along which `E` is the certificate's value (`certVal`). -/
def CertHolds {inp : G0FInput} (R : G0FRealization inp C L) (fa : Factor)
    (ic : TowerIntegralCert Tower.base (gF fa)) : Prop :=
  fa.evalAt R.ev R.srcVal = 0 ∧
    ∃ ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = R.srcVal ∧ R.srcVal = certVal C ρ ic

/-- **G0F-D7. What an answer means** in a realization `R`: `integral` — some answered factor's
clause holds; `refused` — nothing. -/
def G0FResult.Holds {inp : G0FInput} (R : G0FRealization inp C L) : G0FResult inp → Prop
  | .integral _ _ ics => ∃ p ∈ ics, CertHolds R p.1 p.2.1
  | .refused _ => True

end Risch.G0F
