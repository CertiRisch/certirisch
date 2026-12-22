import Risch

/-!
# ADR 0065 C7b's statements (§28.41–§28.43), machine-checked against the repository

Each signed theorem is restated verbatim from its frozen draft (statements S1–S7: `~/scratch/adr65/c7b/d1/stmt/Draft.v1.1.lean`,
statement draft v1 with amendment v1.1, ADR 0065 §28.41–§28.42; the sign lemma: `~/scratch/adr65/c7b/d1/Draft.v2.lean`,
frozen v2, §28.39, whose SP `sign_principal` was removed as false, §28.43, and is not pinned), proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as
`Test/Adr65C7aStatements.lean`). The copies live in `Risch.C7b.Pin` and `Risch.C7b.Sign.Pin`, so the names in their
texts resolve to the library's definitions. Every C7b definition named in a pinned statement, transitively within C7b's
own definitions, is body-pinned (`rfl` against a verbatim copy; recursive ones by their equations; the data structures
and `MExpr` by their constructors' types). The producer (`solveA`, `multiplesM`, `pickE`, `prodM`) is untrusted: only
`prodM`'s type is pinned, and the body of the pipeline `runC7b`, which runs `integrateMC` only on an input passing the
trusted check `checkSrcM`. If a repository text drifts, this file stops compiling. Negative control:
`scripts/test_adr65c7b_statements.py`. Docstrings are not compared.
-/

set_option linter.unusedVariables false
-- the copies are proved uniformly by `apply <repo lemma> <;> assumption`, which leaves no goal for some
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

open Polynomial CompPoly
open scoped Differential

namespace Risch.C7b.Pin

open Risch Risch.Build Risch.Route Risch.G0 Risch.GC Risch.GCRoute Risch.AlgC Risch.AlgC.M2

/-! ### Statements S1–S7 (statement draft v1 + amendment v1.1, §28.41–§28.42) -/

section Statements

variable {L : Type} [Field L] [Differential L]

local notation "τ" => CPolynomial.toPoly

-- C7b-S1 (grouping and scope)
theorem toXYm_groups {e : Expr} {p : XYMProblem} (hp : toXYm e = some p) :
    (List.zip p.bases p.cube).Nodup ∧ p.cube.length = p.bases.length ∧ p.n.length = p.bases.length ∧
    p.a.length = p.bases.length ∧ 2 ≤ p.bases.length ∧
    (∀ i (hi : i < p.bases.length),
      (p.cube.getD i false = true → p.n.getD i 0 = 3 ∧ cbrtE p.bases[i] ∈ e.subterms) ∧
      (p.cube.getD i false = false →
        p.n.getD i 0 = ((e.subterms.filterMap fun s => match radNode? s with
          | some (c, b) =>
            if b = p.bases[i] ∧ c.den ≠ 1 ∧ (cubeNode? (cubeBases e) c b).isNone then some c.den else none
          | none => none).foldl Nat.lcm 1)) ∧
      2 ≤ p.n.getD i 0 ∧
      (p.bases[i].subterms.any isExpLog) = false ∧
      toLvl0 (some (Lvl.x 0)) (fun _ => none) p.bases[i] = some (p.a.getD i 0) ∧
      isConstQ (p.a.getD i 0) = false) ∧
    (∀ s ∈ e.subterms, ∀ c b, radNode? s = some (c, b) → c.den ≠ 1 → (cubeNode? (cubeBases e) c b).isNone →
      ∃ i < p.bases.length, p.bases[i]? = some b ∧ p.cube.getD i false = false) ∧
    (∀ u, cbrtE u ∈ e.subterms → ∃ i < p.bases.length, p.bases[i]? = some u ∧ p.cube.getD i false = true) := by
  apply _root_.Risch.C7b.toXYm_groups <;> assumption

example : type_of% @toXYm_groups = type_of% @_root_.Risch.C7b.toXYm_groups := rfl
#same_binders toXYm_groups _root_.Risch.C7b.toXYm_groups

-- C7b-S2 (`toXYm`'s semantics)
theorem toXYm_def [CharZero L] (e : Expr) (p : XYMProblem) (hp : toXYm e = some p) (S : ExpLog L) (X : L)
    (hdef : e.Defined S X) :
    ∃ (r θ : ℕ → L),
      (∀ i < p.n.length, p.cube.getD i false = false →
        r i = S.E ((((p.n.getD i 1 : ℚ)⁻¹ : ℚ) : L) * S.Lg ((p.bases.getD i .x).eval S X))) ∧
      (∀ i < p.n.length, p.cube.getD i false = true →
        r i = (p.bases.getD i .x).eval S X * S.E (((-1 / 3 : ℚ) : L) * S.Lg (((p.bases.getD i .x).eval S X) ^ 2))) ∧
      (∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) ∧
      (∀ i < p.n.length, r i ≠ 0) ∧
      (∀ (i : ℕ) (st : MStep), p.src.steps[i]? = some st →
        match st.kind with
        | .log => st.arg.eval X r θ ≠ 0 ∧ (θ i)′ = Differential.logDeriv (st.arg.eval X r θ)
        | .exp => θ i ≠ 0 ∧ (θ i)′ = (st.arg.eval X r θ)′ * θ i) ∧
      (∀ i, p.src.steps.length ≤ i → θ i = 0) ∧
      p.src.f.eval X r θ = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length))) ∧
      (r '' Set.Iio p.n.length ∪ θ '' Set.Iio p.src.steps.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) ∧
      MDef X r θ p.src.f := by
  apply _root_.Risch.C7b.toXYm_def <;> assumption

example : type_of% @toXYm_def = type_of% @_root_.Risch.C7b.toXYm_def := rfl
#same_binders toXYm_def _root_.Risch.C7b.toXYm_def

-- C7b-S2c (the real cube root)
theorem cube_real (u : ℝ) (hu : u ≠ 0) :
    u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2)) = (SignType.sign u : ℝ) * |u| ^ ((1 : ℝ) / 3) ∧
      (u * Real.exp ((-1 / 3 : ℝ) * Real.log (u ^ 2))) ^ 3 = u := by
  apply _root_.Risch.C7b.cube_real <;> assumption

example : type_of% @cube_real = type_of% @_root_.Risch.C7b.cube_real := rfl
#same_binders cube_real _root_.Risch.C7b.cube_real

-- C7b-S3 (dependent radicals are outside class C)
theorem notAbsIrr_of_pow (p : XYMProblem) (ex : List ℕ) (c : ℚ) (U : ℚ[X]) (d : ℕ) (hd : 2 ≤ d)
    (hdm : d ∣ mergeM p.n ex) (hT : τ (curveTM p ex) = Polynomial.C c * U ^ d) :
    ¬ Risch.GC.C6c.SC ⟨curveM p ex, [], 1⟩ := by
  apply _root_.Risch.C7b.notAbsIrr_of_pow <;> assumption

example : type_of% @notAbsIrr_of_pow = type_of% @_root_.Risch.C7b.notAbsIrr_of_pow := rfl
#same_binders notAbsIrr_of_pow _root_.Risch.C7b.notAbsIrr_of_pow

-- C7b-S4 (the check's meaning; trusted)
theorem checkSrcM_eval [CharZero L] (p : XYMProblem) (ex : List ℕ) (inp : AlgInput)
    (hc : checkSrcM p ex inp = true) (ev : Lvl 0 →+* L) (X : L) (hX : ev (Lvl.x 0) = X) (r θ : ℕ → L)
    (hr : ∀ i < p.n.length, r i ^ p.n.getD i 1 = ev (p.a.getD i 0)) (hd : MDef X r θ p.src.f) :
    (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ mergeM p.n ex =
        ev (Frac.ofP (curveTM p ex)) ∧
      p.src.f.eval X r θ = (∑ j ∈ Finset.range inp.num.length, ev (Frac.ofP (inp.num.getD j 0)) *
        (ev (Frac.ofP (qM p ex)) * ∏ i ∈ Finset.range p.n.length, r i ^ ex.getD i 0) ^ j) /
        ev (Frac.ofP inp.den) := by
  apply _root_.Risch.C7b.checkSrcM_eval <;> assumption

example : type_of% @checkSrcM_eval = type_of% @_root_.Risch.C7b.checkSrcM_eval := rfl
#same_binders checkSrcM_eval _root_.Risch.C7b.checkSrcM_eval

-- C7b-S5 (the bridge)
theorem bridgeM (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (e : Expr)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : AlgReal inp C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) → HasElementaryIntegralAnyConstants K R.gVal) := by
  apply _root_.Risch.C7b.bridgeM <;> assumption

example : type_of% @bridgeM = type_of% @_root_.Risch.C7b.bridgeM := rfl
#same_binders bridgeM _root_.Risch.C7b.bridgeM

-- C7b-S6 (any run sound in every realization reads as an answer about `e`)
theorem readsM_of_sound (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) (r : AlgResult2 inp)
    (hr : ∀ (Ck L' : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L'] [Differential L'] [Algebra Ck L']
      [CharZero L'] (R : AlgReal inp Ck L'), r.Holds R) :
    Risch.C7a.Reads C S X e r := by
  apply _root_.Risch.C7b.readsM_of_sound <;> assumption

example : type_of% @readsM_of_sound = type_of% @_root_.Risch.C7b.readsM_of_sound := rfl
#same_binders readsM_of_sound _root_.Risch.C7b.readsM_of_sound

-- C7b-S7 (the transfer theorem, several radicals)
theorem integrateMC_readsM (C : Type) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYMProblem) (hp : toXYm e = some p) (ex : List ℕ) (inp : AlgInput)
    (hs : checkSrcM p ex inp = true) :
    Risch.C7a.Reads C S X e (Risch.GC.C6c7.integrateMC inp) := by
  apply _root_.Risch.C7b.integrateMC_readsM <;> assumption

example : type_of% @integrateMC_readsM = type_of% @_root_.Risch.C7b.integrateMC_readsM := rfl
#same_binders integrateMC_readsM _root_.Risch.C7b.integrateMC_readsM

end Statements

/-! ### Definitions C7b-D0: source expressions in `x` and several radicals -/

-- MExpr (C7b-D0), by its constructors' types and its case analysis (no other constructor)
example : type_of% @_root_.Risch.C7b.MExpr.x = _root_.Risch.C7b.MExpr := rfl
example : type_of% @_root_.Risch.C7b.MExpr.r = (ℕ → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.gen = (ℕ → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.rat = (ℚ → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.add =
  (_root_.Risch.C7b.MExpr → _root_.Risch.C7b.MExpr → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.neg = (_root_.Risch.C7b.MExpr → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.mul =
  (_root_.Risch.C7b.MExpr → _root_.Risch.C7b.MExpr → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.inv = (_root_.Risch.C7b.MExpr → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.pow = (_root_.Risch.C7b.MExpr → ℕ → _root_.Risch.C7b.MExpr) := rfl
example : type_of% @_root_.Risch.C7b.MExpr.casesOn.{u} =
  ({motive : _root_.Risch.C7b.MExpr → Sort u} → (t : _root_.Risch.C7b.MExpr) → motive .x →
    ((i : ℕ) → motive (.r i)) → ((i : ℕ) → motive (.gen i)) → ((q : ℚ) → motive (.rat q)) →
    ((a b : _root_.Risch.C7b.MExpr) → motive (.add a b)) → ((a : _root_.Risch.C7b.MExpr) → motive (.neg a)) →
    ((a b : _root_.Risch.C7b.MExpr) → motive (.mul a b)) → ((a : _root_.Risch.C7b.MExpr) → motive (.inv a)) →
    ((a : _root_.Risch.C7b.MExpr) → (k : ℕ) → motive (.pow a k)) → motive t) := rfl

-- MStep, MSource, by their constructors' types
example : type_of% @_root_.Risch.C7b.MStep.mk = (StepKind → _root_.Risch.C7b.MExpr → _root_.Risch.C7b.MStep) := rfl
example : type_of% @_root_.Risch.C7b.MSource.mk =
  (List _root_.Risch.C7b.MStep → _root_.Risch.C7b.MExpr → _root_.Risch.C7b.MSource) := rfl

-- MExpr.eval, by its equations
section
variable {L : Type} [Field L] (x : L) (r θ : ℕ → L)
example : _root_.Risch.C7b.MExpr.eval x r θ .x = x := rfl
example (i : ℕ) : _root_.Risch.C7b.MExpr.eval x r θ (.r i) = r i := rfl
example (i : ℕ) : _root_.Risch.C7b.MExpr.eval x r θ (.gen i) = θ i := rfl
example (q : ℚ) : _root_.Risch.C7b.MExpr.eval x r θ (.rat q) = (q : L) := rfl
example (a b : MExpr) : _root_.Risch.C7b.MExpr.eval x r θ (.add a b) = a.eval x r θ + b.eval x r θ := rfl
example (a : MExpr) : _root_.Risch.C7b.MExpr.eval x r θ (.neg a) = -a.eval x r θ := rfl
example (a b : MExpr) : _root_.Risch.C7b.MExpr.eval x r θ (.mul a b) = a.eval x r θ * b.eval x r θ := rfl
example (a : MExpr) : _root_.Risch.C7b.MExpr.eval x r θ (.inv a) = (a.eval x r θ)⁻¹ := rfl
example (a : MExpr) (k : ℕ) : _root_.Risch.C7b.MExpr.eval x r θ (.pow a k) = a.eval x r θ ^ k := rfl

-- MDef, by its equations
example : _root_.Risch.C7b.MDef x r θ .x = True := rfl
example (i : ℕ) : _root_.Risch.C7b.MDef x r θ (.r i) = True := rfl
example (i : ℕ) : _root_.Risch.C7b.MDef x r θ (.gen i) = True := rfl
example (q : ℚ) : _root_.Risch.C7b.MDef x r θ (.rat q) = True := rfl
example (a b : MExpr) : _root_.Risch.C7b.MDef x r θ (.add a b) = (MDef x r θ a ∧ MDef x r θ b) := rfl
example (a b : MExpr) : _root_.Risch.C7b.MDef x r θ (.mul a b) = (MDef x r θ a ∧ MDef x r θ b) := rfl
example (a : MExpr) : _root_.Risch.C7b.MDef x r θ (.neg a) = MDef x r θ a := rfl
example (a : MExpr) (k : ℕ) : _root_.Risch.C7b.MDef x r θ (.pow a k) = MDef x r θ a := rfl
example (a : MExpr) : _root_.Risch.C7b.MDef x r θ (.inv a) = (MDef x r θ a ∧ a.eval x r θ ≠ 0) := rfl
end

-- zpowM
example (v : MExpr) (k : ℤ) : _root_.Risch.C7b.zpowM v k =
  (if 0 ≤ k then .pow v k.toNat else .inv (.pow v (-k).toNat)) := rfl

/-! ### Definitions C7b-D1: the front end `toXYm` -/

-- cbrtE
example (u : Expr) : _root_.Risch.C7b.cbrtE u = .mul u (.exp (.mul (.rat (-1 / 3)) (.log (.zpow u 2)))) := rfl

-- cubeBases
example (e : Expr) : _root_.Risch.C7b.cubeBases e =
  (e.subterms.filterMap fun s => match s with
    | .mul u (.exp (.mul (.rat c) (.log (.zpow u' 2)))) => if c = -1 / 3 ∧ u = u' then some u else none
    | _ => none).eraseDups := rfl

-- cubeNode?
example (cs : List Expr) (c : ℚ) (b : Expr) : _root_.Risch.C7b.cubeNode? cs c b =
  (match b with
  | .zpow u 2 => if (3 * c).den = 1 then cs.findIdx? (· == u) else none
  | _ => none) := rfl

-- radBases
example (e : Expr) : _root_.Risch.C7b.radBases e =
  e.subterms.foldl (fun acc s =>
    match radNode? s with
    | some (c, b) =>
      if c.den = 1 ∨ (cubeNode? (cubeBases e) c b).isSome then acc else
      if acc.any (·.1 == b) then acc.map fun p => if p.1 == b then (p.1, Nat.lcm p.2 c.den) else p
      else acc ++ [(b, c.den)]
    | none => acc) [] := rfl

-- nodeBases
example (e : Expr) : _root_.Risch.C7b.nodeBases e =
  (e.subterms.filterMap fun s => (radNode? s).map (·.2)).eraseDups := rfl

-- atomsM
example (e : Expr) (bs : List (Expr × ℕ)) (tr₀ : Expr → Option MExpr) : _root_.Risch.C7b.atomsM e bs tr₀ =
  (let cs := cubeBases e
  e.subterms.filterMap fun s => match radNode? s with
    | some (c, b) =>
      match cubeNode? cs c b with
      | some j => (tr₀ (cs.getD j .x)).map fun u =>
          (s, zpowM (.mul (.r (bs.length + j)) (.inv u)) (-(3 * c)).num)
      | none =>
      match bs.findIdx? (·.1 == b) with
      | some i => some (s, zpowM (.r i) (c * (bs.getD i (b, 1)).2).num)
      | none => if c.den = 1 then (tr₀ b).map fun v => (s, zpowM v c.num) else none
    | none => none) := rfl

-- trM, by its unfolding equation (`trM.eq_def`: a plain `rfl` does not unfold the structural recursion here)
example (env : List (Expr × MExpr)) (e : Expr) : _root_.Risch.C7b.trM env e = (match env.lookup e with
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
    | .exp _ | .log _ => none) := _root_.Risch.C7b.trM.eq_def env e

-- stepNodesM
example (e : Expr) (atoms : List (Expr × MExpr)) : _root_.Risch.C7b.stepNodesM e atoms =
  (let isAtom := fun s => (atoms.lookup s).isSome
  let vis := visible isAtom e
  let ss := e.subterms.filter fun s => isExpLog s && !isAtom s && vis.contains s
  ss ++ ((nodeBases e).map Expr.log).filter (fun l => !ss.contains l)) := rfl

-- srcStepM, by its equations
example (env : List (Expr × MExpr)) (b : Expr) :
    _root_.Risch.C7b.srcStepM env (.exp b) = (do pure ⟨.exp, ← trM env b⟩) := rfl
example (env : List (Expr × MExpr)) (b : Expr) :
    _root_.Risch.C7b.srcStepM env (.log b) = (do pure ⟨.log, ← trM env b⟩) := rfl
example (env : List (Expr × MExpr)) : _root_.Risch.C7b.srcStepM env .x = none := rfl
example (env : List (Expr × MExpr)) (q : ℚ) : _root_.Risch.C7b.srcStepM env (.rat q) = none := rfl
example (env : List (Expr × MExpr)) (a b : Expr) : _root_.Risch.C7b.srcStepM env (.add a b) = none := rfl
example (env : List (Expr × MExpr)) (a b : Expr) : _root_.Risch.C7b.srcStepM env (.mul a b) = none := rfl
example (env : List (Expr × MExpr)) (a : Expr) : _root_.Risch.C7b.srcStepM env (.neg a) = none := rfl
example (env : List (Expr × MExpr)) (a : Expr) : _root_.Risch.C7b.srcStepM env (.inv a) = none := rfl
example (env : List (Expr × MExpr)) (a : Expr) (k : ℤ) : _root_.Risch.C7b.srcStepM env (.zpow a k) = none := rfl

-- isConstQ
example (v : Lvl 0) : _root_.Risch.C7b.isConstQ v = (v.1.num.natDegree == 0 && v.1.den.natDegree == 0) := rfl

-- XYMProblem, by its constructor's type
example : type_of% @_root_.Risch.C7b.XYMProblem.mk =
  (List Expr → List Bool → List ℕ → List (Lvl 0) → _root_.Risch.C7b.MSource → _root_.Risch.C7b.XYMProblem) := rfl

-- toXYm (C7b-D1)
example (e : Expr) : _root_.Risch.C7b.toXYm e = (do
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
    bs.map (·.2), avs, ⟨steps, f⟩⟩) := rfl

/-! ### Definitions C7b-D3: data computed from the problem and the exponents -/

-- mergeM
example (n e : List ℕ) : _root_.Risch.C7b.mergeM n e =
  (List.zipWith (fun ni ei => ni / Nat.gcd ni ei) n e).foldl Nat.lcm 1 := rfl

-- qM
example (p : XYMProblem) (ex : List ℕ) : _root_.Risch.C7b.qM p ex =
  ((List.zip p.a ex).filter (fun z => 0 < z.2)).foldl (fun acc z => acc * z.1.1.den) 1 := rfl

-- curveTM
example (p : XYMProblem) (ex : List ℕ) : _root_.Risch.C7b.curveTM p ex =
  (let m := mergeM p.n ex
  (List.zip (List.zip p.a p.n) ex).foldl (fun acc z =>
    if z.2 = 0 then acc else
    let k := m * z.2 / z.1.2
    acc * z.1.1.1.num ^ k * z.1.1.1.den ^ (m - k)) 1) := rfl

-- curveM
example (p : XYMProblem) (ex : List ℕ) : _root_.Risch.C7b.curveM p ex =
  ⟨mergeM p.n ex, (-curveTM p ex) :: List.replicate (mergeM p.n ex - 1) 0⟩ := rfl

/-! ### Definitions C7b-D4: arithmetic in `A = ℚ(x)[r]/(rᵢ^nᵢ − aᵢ)` and the check -/

-- AP
example : _root_.Risch.C7b.AP = List (Lvl 0) := rfl

-- vecOf, by its equations
example (j : ℕ) : _root_.Risch.C7b.vecOf [] j = [] := rfl
example (n : ℕ) (ns : List ℕ) (j : ℕ) : _root_.Risch.C7b.vecOf (n :: ns) j = (j % n) :: vecOf ns (j / n) := rfl

-- idxOf, by its equations
example (α : List ℕ) : _root_.Risch.C7b.idxOf [] α = 0 := rfl
example (n : ℕ) (ns : List ℕ) (α : List ℕ) :
    _root_.Risch.C7b.idxOf (n :: ns) α = α.headD 0 + n * idxOf ns α.tail := rfl

-- apGet, apZero, apAdd, apNeg, apScale
example (u : AP) (j : ℕ) : _root_.Risch.C7b.apGet u j = u.getD j 0 := rfl
example (n : List ℕ) : _root_.Risch.C7b.apZero n = List.replicate n.prod 0 := rfl
example (u v : AP) : _root_.Risch.C7b.apAdd u v =
  (List.range (max u.length v.length)).map fun j => apGet u j + apGet v j := by
  -- one unfolding, then a reducible comparison (as `checkSrcM` below): a plain `rfl` on a perturbed body runs out of
  -- heartbeats unfolding `Lvl 0` arithmetic instead of failing at the comparison
  delta _root_.Risch.C7b.apAdd; with_reducible rfl
example (u : AP) : _root_.Risch.C7b.apNeg u = u.map (- ·) := rfl
example (c : Lvl 0) (u : AP) : _root_.Risch.C7b.apScale c u = u.map (c * ·) := rfl

-- apMono
example (n : List ℕ) (a : List (Lvl 0)) (α : List ℕ) (c : Lvl 0) : _root_.Risch.C7b.apMono n a α c =
  (let ρ := List.zipWith (· % ·) α n
  let coef := (List.zip (List.zipWith (· / ·) α n) a).foldl (fun acc z => acc * z.2 ^ z.1) c
  (apZero n).set (idxOf n ρ) coef) := rfl

-- apMul
example (n : List ℕ) (a : List (Lvl 0)) (u v : AP) : _root_.Risch.C7b.apMul n a u v =
  (List.range u.length).foldl (fun acc j => (List.range v.length).foldl (fun acc' l =>
    apAdd acc' (apMono n a (List.zipWith (· + ·) (vecOf n j) (vecOf n l)) (apGet u j * apGet v l))) acc)
    (apZero n) := by
  -- one unfolding, then a reducible comparison (as `checkSrcM` below): a plain `rfl` on a perturbed body runs out of
  -- heartbeats unfolding `Lvl 0` arithmetic instead of failing at the comparison
  delta _root_.Risch.C7b.apMul; with_reducible rfl

-- apPow, by its equations
example (n : List ℕ) (a : List (Lvl 0)) (u : AP) : _root_.Risch.C7b.apPow n a u 0 = apMono n a [] 1 := rfl
example (n : List ℕ) (a : List (Lvl 0)) (u : AP) (k : ℕ) :
    _root_.Risch.C7b.apPow n a u (k + 1) = apMul n a (apPow n a u k) u := rfl

-- apIsZero
example (u : AP) : _root_.Risch.C7b.apIsZero u = u.all (· == 0) := rfl

-- fracGCm (C7b-D4), by its equations
section
variable (n : List ℕ) (a : List (Lvl 0))
example : _root_.Risch.C7b.fracGCm n a .x = some (apMono n a [] (Lvl.x 0), apMono n a [] 1) := rfl
example (i : ℕ) : _root_.Risch.C7b.fracGCm n a (.r i) =
  (if i < n.length then some (apMono n a ((List.range n.length).map fun j => if j = i then 1 else 0) 1,
      apMono n a [] 1) else none) := rfl
example (i : ℕ) : _root_.Risch.C7b.fracGCm n a (.gen i) = none := rfl
example (q : ℚ) : _root_.Risch.C7b.fracGCm n a (.rat q) = some (apMono n a [] (q : Lvl 0), apMono n a [] 1) := rfl
example (u v : MExpr) : _root_.Risch.C7b.fracGCm n a (.add u v) = (do
    let (nu, mu) ← fracGCm n a u
    let (nv, mv) ← fracGCm n a v
    pure (apAdd (apMul n a nu mv) (apMul n a nv mu), apMul n a mu mv)) := rfl
example (u : MExpr) : _root_.Risch.C7b.fracGCm n a (.neg u) = (do
    let (nu, mu) ← fracGCm n a u
    pure (apNeg nu, mu)) := rfl
example (u v : MExpr) : _root_.Risch.C7b.fracGCm n a (.mul u v) = (do
    let (nu, mu) ← fracGCm n a u
    let (nv, mv) ← fracGCm n a v
    pure (apMul n a nu nv, apMul n a mu mv)) := rfl
example (u : MExpr) : _root_.Risch.C7b.fracGCm n a (.inv u) = (do
    let (nu, mu) ← fracGCm n a u
    if apIsZero nu then none else pure (mu, nu)) := rfl
example (u : MExpr) (k : ℕ) : _root_.Risch.C7b.fracGCm n a (.pow u k) = (do
    let (nu, mu) ← fracGCm n a u
    pure (apPow n a nu k, apPow n a mu k)) := rfl
end

-- wA
example (p : XYMProblem) (ex : List ℕ) : _root_.Risch.C7b.wA p ex = apMono p.n p.a ex (Frac.ofP (qM p ex)) := rfl

-- checkSrcM (C7b-D4, trusted)
example (p : XYMProblem) (ex : List ℕ) (inp : AlgInput) : _root_.Risch.C7b.checkSrcM p ex inp =
  (let m := mergeM p.n ex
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
  | none => false) := by
  -- one unfolding, then `rfl` at default transparency: the body's `match` is compiled to the library's own matcher
  -- and the copy's to a new one, which a reducible comparison does not unfold (found against the built library,
  -- 2026-12-21; in a single-file check both used one matcher)
  delta _root_.Risch.C7b.checkSrcM; rfl

/-! ### C7b-D5: the producer (untrusted) and the pipeline -/

-- ProducerM; prodM: untrusted body, its type only
example : _root_.Risch.C7b.ProducerM = (XYMProblem → Option (List ℕ × AlgInput)) := rfl
example : type_of% @_root_.Risch.C7b.prodM = _root_.Risch.C7b.ProducerM := rfl

-- runC7b: the run only on an input passing `checkSrcM`
example (e : Expr) : _root_.Risch.C7b.runC7b e = (do
  let p ← toXYm e
  let (ex, inp) ← prodM p
  if checkSrcM p ex inp then pure ⟨inp, Risch.GC.C6c7.integrateMC inp⟩ else none) := rfl

end Risch.C7b.Pin

open Complex

namespace Risch.C7b.Sign.Pin

/-! ### The sign lemma (frozen v2, §28.39; SP removed, §28.43) -/

-- C7b-SG (general; degenerate zeros allowed)
theorem sign_general {J : Set ℝ} {k m : ℕ} (hm : 0 < m) (e : Fin k → ℕ) (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ)
    (W : ℝ → ℂ) (hJ : IsPreconnected {t | t ∈ J ∧ T t ≠ 0})
    (hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (hW : ∀ t ∈ J, W t ^ m = T t)
    (hc : ContinuousOn (mono e q r) J) (hWc : ContinuousOn W J) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  apply _root_.Risch.C7b.Sign.sign_general <;> assumption

example : type_of% @sign_general = type_of% @_root_.Risch.C7b.Sign.sign_general := rfl
#same_binders sign_general _root_.Risch.C7b.Sign.sign_general

-- C7b-SP2 (the lead's case)
theorem sqrt_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : proot 2 a * proot 2 b = - proot 2 (a * b) := by
  apply _root_.Risch.C7b.Sign.sqrt_neg_neg <;> assumption

example : type_of% @sqrt_neg_neg = type_of% @_root_.Risch.C7b.Sign.sqrt_neg_neg := rfl
#same_binders sqrt_neg_neg _root_.Risch.C7b.Sign.sqrt_neg_neg

-- C7b-SR′ (real roots, positive radicands, on an interval)
theorem sign_real' {J : Set ℝ} (hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, 0 < a i t) (hq : ∀ t ∈ J, q t ≠ 0) (hqc : ContinuousOn q J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i =
        (SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) ∧
      ((SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e))) ^
        mergeM (List.ofFn n) (List.ofFn e) = T t := by
  apply _root_.Risch.C7b.Sign.sign_real' <;> assumption

example : type_of% @sign_real' = type_of% @_root_.Risch.C7b.Sign.sign_real' := rfl
#same_binders sign_real' _root_.Risch.C7b.Sign.sign_real'

-- C7b-SR (real roots, pointwise; mixed indices)
theorem sign_real {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (t : ℝ) (heven : ∀ i, n i % 2 = 0 → 0 < a i t) :
    q t * ∏ i, (if n i % 2 = 1 then oroot (n i) (a i t) else a i t ^ ((1 : ℝ) / n i)) ^ e i =
      ((zetaR (List.ofFn e) (List.ofFn fun i => decide (a i t < 0)) (decide (q t < 0))).toC).re *
        |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
  apply _root_.Risch.C7b.Sign.sign_real <;> assumption

example : type_of% @sign_real = type_of% @_root_.Risch.C7b.Sign.sign_real := rfl
#same_binders sign_real _root_.Risch.C7b.Sign.sign_real

-- C7b-SR-odd
theorem sign_real_odd {k : ℕ} (n e : Fin k → ℕ) (hodd : ∀ i, n i % 2 = 1) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i)) (t : ℝ) :
    q t * ∏ i, oroot (n i) (a i t) ^ e i = oroot (mergeM (List.ofFn n) (List.ofFn e)) (T t) := by
  apply _root_.Risch.C7b.Sign.sign_real_odd <;> assumption

example : type_of% @sign_real_odd = type_of% @_root_.Risch.C7b.Sign.sign_real_odd := rfl
#same_binders sign_real_odd _root_.Risch.C7b.Sign.sign_real_odd

/-! ### The sign lemma's definitions: body pins -/

-- mergeM (the sign lemma's own copy)
example (n e : List ℕ) : _root_.Risch.C7b.Sign.mergeM n e =
  (List.zipWith (fun ni ei => ni / Nat.gcd ni ei) n e).foldl Nat.lcm 1 := rfl

-- Zeta, by its constructor's type
example : type_of% @_root_.Risch.C7b.Sign.Zeta.mk = (ℚ → _root_.Risch.C7b.Sign.Zeta) := rfl

-- Zeta.mk'
example (a : ℚ) : _root_.Risch.C7b.Sign.Zeta.mk' a = ⟨a - 2 * ⌊a / 2⌋⟩ := rfl

-- Zeta.toC
example (z : Zeta) : _root_.Risch.C7b.Sign.Zeta.toC z = Complex.exp (Real.pi * I * (z.ang : ℂ)) := rfl

-- zetaR
example (e : List ℕ) (aneg : List Bool) (qneg : Bool) : _root_.Risch.C7b.Sign.zetaR e aneg qneg =
  Zeta.mk' ((if qneg then 1 else 0) + ((List.zipWith (fun ei b => if b && ei % 2 == 1 then (1 : ℚ) else 0) e aneg).sum)) := rfl

-- proot
example (n : ℕ) (z : ℂ) : _root_.Risch.C7b.Sign.proot n z = Complex.exp (Complex.log z / n) := rfl

-- oroot
example (n : ℕ) (x : ℝ) : _root_.Risch.C7b.Sign.oroot n x = SignType.sign x * |x| ^ ((1 : ℝ) / n) := rfl

-- mono
example {k : ℕ} (e : Fin k → ℕ) (q : ℝ → ℝ) (r : Fin k → ℝ → ℂ) (t : ℝ) : _root_.Risch.C7b.Sign.mono e q r t =
  (q t : ℂ) * ∏ i, r i t ^ e i := rfl

end Risch.C7b.Sign.Pin
