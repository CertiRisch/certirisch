import Risch.Display.FloorLine
import Risch.Display.NegPow

/-!
# ADR 0078's statements (one display checker, `checkA`)

Each statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; the definitions that decide what is refused are
pinned by their equations. Negative controls: `scripts/test_adr78_statements.py`. Docstrings are not compared.
-/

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

/-! ## ADR 0078 -/

namespace Adr78Check

set_option linter.unusedVariables false

open Risch Risch.Printed Risch.Display Risch.Display.Atoms CPoly

-- A-D1 `same`
example (a b c d : DExpr) : same (.add a b) (.add c d) = (same a c && same b d) := rfl
example (a b : DExpr) (k l : ℤ) : same (.zpow a k) (.zpow b l) = (same a b && k == l) := rfl
example (a b : DExpr) (p q : ℚ) : same (.rpow a p) (.rpow b q) = (same a b && p == q) := rfl
example (a : DExpr) (k : ℤ) (q : ℚ) : same (.zpow a k) (.rpow a q) = false := rfl
example : same .y .y = false := rfl

-- A-D7 what "defined" means, as conditions
example (a : DExpr) : domC (.abs a) = domC a := rfl
example (a : DExpr) : domC (.floor a) = domC a := rfl
example (a : DExpr) : domC (.inv a) = .ne0 a :: domC a := rfl
example (a : DExpr) (q : ℚ) : domC (.rpow a q) = .pos a :: domC a := rfl
example (a : DExpr) : domC (.log a) = .pos a :: domC a := rfl
example (a : DExpr) : domC (.arcsin a) = .absLt1 a :: domC a := rfl
example : domC .y = [.ne0 (.rat 0)] := rfl
example (d f : DExpr) : condsA d f = defCond d ++ defCond f ++ defCond (derivD d) := rfl

-- A-D7 which conditions follow
example (a : DExpr) : constV (.pos a) = (ratV a).map fun q => decide (0 < q) := rfl
example (a : DExpr) : constV (.ne0 a) = (ratV a).map fun q => decide (q ≠ 0) := rfl
example (a : DExpr) : constV (.absLt1 a) = (ratV a).map fun q => decide (|q| < 1) := rfl
example (a : DExpr) : constV (.nonInt a) = none := rfl
example (a e : DExpr) (k : ℤ) : gives a (.ne0 (.zpow e k)) = (same (.zpow e k) a || (k != 0 && same e a)) := rfl
example (a e : DExpr) : gives a (.pos (.abs e)) = (same (.abs e) a || same e a) := rfl
example (a b : DExpr) : gives a (.absLt1 b) = false := rfl
example (dom : List Cond) (a : DExpr) : known dom (.ne0 a) =
    (constV (.ne0 a) == some true || dom.any (sameC (.ne0 a)) || dom.any (gives a)) := rfl
example (dom : List Cond) (a : DExpr) : known dom (.nonInt a) =
    (constV (.nonInt a) == some true || dom.any (sameC (.nonInt a)) || false) := rfl
example (cs : List Cond) (a : DExpr) :
    okE cs a = (defCond a).all fun c => constV c == some true || cs.any (sameC c) := rfl

-- A-D9 the certificate's steps
example (A : List DExpr) (B : List (Pol A.length)) (cs : List Cond) (g : DExpr) (Rs : List (Rule A.length)) :
    run A B cs g Rs .done = zeroE A B Rs g := rfl
example (A : List DExpr) (B : List (Pol A.length)) (cs : List Cond) (g : DExpr) (Rs : List (Rule A.length))
    (i : Fin A.length) (w : DExpr) (kp kq : Cert A.length) : run A B cs g Rs (.split i w kp kq) = (do
      demand (okE cs w); eqE A B Rs (.zpow (A.get i) 2) (.zpow w 2)
      let v ← enc A B Rs false w
      run A B cs g (⟨i, 1, v⟩ :: Rs) kp; run A B cs g (⟨i, 1, v.neg⟩ :: Rs) kq) := rfl
example (A : List DExpr) (B : List (Pol A.length)) (cs : List Cond) (g : DExpr) (Rs : List (Rule A.length))
    (i : Fin A.length) (k : Cert A.length) :
    run A B cs g Rs (.root i k) = (do run A B cs g ((← stepR A B cs Rs (.root i k)) :: Rs) k) := rfl

-- A-D11 the point
example (n i : ℕ) : parLt n (.param i) = decide (i < n) := rfl
example (n : ℕ) (a b : DExpr) : parLt n (.mul a b) = (parLt n a && parLt n b) := rfl
example (x₀ : ℚ) (pv : List ℚ) (d f : DExpr) : pointAt x₀ pv d f =
    (parLt pv.length d && parLt pv.length f && (defCond d ++ defCond f).all (condAt x₀ pv)) := rfl

-- A-D10 the check
example (a : DExpr) (q : ℚ) : fracPow (.rpow a q) = (q.den != 1 && fracPow a) := rfl
example (a : DExpr) (k : ℤ) : fracPow (.zpow a k) = fracPow a := rfl
example (a b : DExpr) : fracPow (.add a b) = (fracPow a && fracPow b) := rfl
example (a b : DExpr) : fracPow (.mul a b) = (fracPow a && fracPow b) := rfl
example : W = 200000 := rfl
example (A : List DExpr) (B : List (Pol A.length)) (d : DForm) (f : DExpr) (c : Cert A.length) (x₀ : ℚ) (pv : List ℚ) :
    checkA A B d f c x₀ pv = (
      let cs := condsA d.main f
      d.sums.isEmpty && !d.main.hasY && !f.hasY && fracPow d.main && fracPow f &&
        (defCond d.main ++ defCond f).all (known (domC d.main ++ domC f)) && pointAt x₀ pv d.main f && A.all (okE cs) &&
        (run A B cs (.add (derivD d.main) (.neg f)) [] c W).isSome) := rfl

-- run_sound
theorem run_sound :
    ∀ {A : List DExpr} {B : List (Pol A.length)} {env : ℕ → ℝ} {t : ℝ} (hA : AOk A env t) {cs : List Cond}
    (hcs : CondsAt env t cs) {g : DExpr} (hg : CondsAt env t (defCond g)) (c : Cert A.length)
    (Rs : List (Rule A.length)), ROk (pt A env t) B Rs → Yields (run A B cs g Rs c) fun _ => g.val env t = 0 :=
  @_root_.Risch.Display.Atoms.run_sound
example : type_of% @run_sound = type_of% @_root_.Risch.Display.Atoms.run_sound := rfl
#same_binders run_sound _root_.Risch.Display.Atoms.run_sound

-- checkA_sound
theorem checkA_sound :
    ∀ {A : List DExpr} {B : List (Pol A.length)} {x₀ : ℚ} {pv : List ℚ} {d : DForm} {f : DExpr} {c : Cert A.length}
    (h : checkA A B d f c x₀ pv = true),
    (∀ (env : ℕ → ℝ) (t : ℝ), d.main.DefinedAt env t → f.DefinedAt env t →
      HasDerivAt (fun s => d.main.val env s) (f.val env t) t) ∧
    ∀ᶠ t in nhds (x₀ : ℝ), d.main.DefinedAt (penv pv) t ∧ f.DefinedAt (penv pv) t :=
  @_root_.Risch.Display.Atoms.checkA_sound
example : type_of% @checkA_sound = type_of% @_root_.Risch.Display.Atoms.checkA_sound := rfl
#same_binders checkA_sound _root_.Risch.Display.Atoms.checkA_sound

-- checkA_antiderivOn
theorem checkA_antiderivOn :
    ∀ {A : List DExpr} {B : List (Pol A.length)} {x₀ : ℚ} {pv : List ℚ} (env : ℕ → ℝ) {d : DForm} {f : DExpr}
    {c : Cert A.length} (h : checkA A B d f c x₀ pv = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, d.main.DefinedAt env t ∧ f.DefinedAt env t), d.AntiderivOn env (fun t => f.val env t) I :=
  @_root_.Risch.Display.Atoms.checkA_antiderivOn
example : type_of% @checkA_antiderivOn = type_of% @_root_.Risch.Display.Atoms.checkA_antiderivOn := rfl
#same_binders checkA_antiderivOn _root_.Risch.Display.Atoms.checkA_antiderivOn

/-! ## The looser comparison (§16; signed 2026-12-24) -/

example (q : ℚ) : facs (.rat q) = (q, []) := rfl
example (a b : DExpr) : facs (.mul a b) = ((facs a).1 * (facs b).1, (facs a).2 ++ (facs b).2) := rfl
example (a : DExpr) : facs (.inv a) = (1, [.inv a]) := rfl
example (a b : DExpr) : terms (.add a b) = terms a ++ terms b := rfl
example (e : DExpr) : mulN e =
    let l := (facs e).2.filter (fun f => !isInv f) ++ (facs e).2.filter isInv
    if l.isEmpty then .rat (facs e).1 else if (facs e).1 = 1 then prodD l else .mul (.rat (facs e).1) (prodD l) := rfl
example (q : ℚ) : invN (.rat q) = if q = 0 then .inv (.rat q) else .rat q⁻¹ := rfl
example (r q : ℚ) : invN (.rpow (.rat r) q) =
    if q = 1/2 ∧ 0 < r then mulN (.mul (.rat r⁻¹) (.rpow (.rat r) q)) else .inv (.rpow (.rat r) q) := rfl
example (q : ℚ) (u : DExpr) : expN (.mul (.rat q) (.log u)) = .rpow u q := rfl
example (u : DExpr) : expN (.log u) = .exp (.log u) := rfl
example (a b : DExpr) : nf (.add a b) = sumD (terms (.add (nf a) (nf b))) := rfl
example (a b : DExpr) : nf (.mul a b) = mulN (.mul (nf a) (nf b)) := rfl
example (a : DExpr) : nf (.neg a) = mulN (.mul (.rat (-1)) (nf a)) := rfl
example (a : DExpr) : nf (.inv a) = invN (nf a) := rfl
example (a : DExpr) : nf (.exp a) = expN (nf a) := rfl
example (a : DExpr) : nf (.log a) = .log (nf a) := rfl
example (a : DExpr) : nf (.abs a) = .abs (nf a) := rfl
example (a : DExpr) : nf (.floor a) = .floor (nf a) := rfl
example (a : DExpr) (k : ℤ) : nf (.zpow a k) = .zpow (nf a) k := rfl
example (a b : DExpr) : looseSame a b = same (nf a) (nf b) := rfl
example : sameY .y .y = true := rfl
example : sameY .y .x = false := rfl
example (a b c d : DExpr) : sameY (.mul a b) (.mul c d) = (sameY a c && sameY b d) := rfl

-- looseSame_sound
theorem looseSame_sound :
    ∀ {a b : DExpr} (h : looseSame a b = true) (env : ℕ → ℝ) (t : ℝ),
    (a.DefinedAt env t ↔ b.DefinedAt env t) ∧ (a.DefinedAt env t → a.val env t = b.val env t) :=
  @_root_.Risch.Display.Atoms.looseSame_sound
example : type_of% @looseSame_sound = type_of% @_root_.Risch.Display.Atoms.looseSame_sound := rfl
#same_binders looseSame_sound _root_.Risch.Display.Atoms.looseSame_sound

-- negPow (the lead, 2026-12-25): the rewrite's cases, and the comparison
example (a : DExpr) (k : ℤ) : negPow (.zpow a k) =
    if k = -1 then .inv (negPow a) else if k < 0 then .inv (.zpow (negPow a) (-k)) else .zpow (negPow a) k := rfl
example (a b : DExpr) : negPow (.mul a b) = .mul (negPow a) (negPow b) := rfl
example (a : DExpr) : negPow (.inv a) = .inv (negPow a) := rfl
example (a b : DExpr) : looseSameNeg a b = looseSame (negPow a) (negPow b) := rfl

-- negPow_agree
theorem negPow_agree :
    ∀ (e : DExpr) (env : ℕ → ℝ) (t : ℝ), ((negPow e).DefinedAt env t ↔ e.DefinedAt env t) ∧ (e.DefinedAt env t → (negPow e).val env t = e.val env t) :=
  @_root_.Risch.Display.Atoms.negPow_agree
example : type_of% @negPow_agree = type_of% @_root_.Risch.Display.Atoms.negPow_agree := rfl
#same_binders negPow_agree _root_.Risch.Display.Atoms.negPow_agree

-- sameY_eq
theorem sameY_eq : ∀ {a b : DExpr} (h : sameY a b = true), a = b :=
  @_root_.Risch.Display.Atoms.sameY_eq
example : type_of% @sameY_eq = type_of% @_root_.Risch.Display.Atoms.sameY_eq := rfl
#same_binders sameY_eq _root_.Risch.Display.Atoms.sameY_eq

/-! ## Limits and `⌊·⌋` (§17–18; signed 2026-12-24) -/

example (env : ℕ → ℝ) (a : DExpr) (f : ℝ → ℝ) (I : Set ℝ) : AntiderivLim env a f I =
    ∃ F : ℝ → ℝ, ∀ t ∈ I, HasDerivAt F (f t) t ∧ (a.DefinedAt env t → F t = a.val env t) ∧
      (∀ᶠ s in nhdsWithin t {t}ᶜ, a.DefinedAt env s) ∧
      Filter.Tendsto (fun s => a.val env s) (nhdsWithin t {t}ᶜ) (nhds (F t)) := rfl
example (a f S P : DExpr) (q : ℚ) (A : List DExpr) (B : List (Pol A.length)) (c : Cert A.length) (x₀ : ℚ)
    (pv : List ℚ) (A' : List DExpr) (B' : List (Pol A'.length)) (c' : Cert A'.length) (x₀' : ℚ) (pv' : List ℚ) :
    checkFloor a f S P q A B c x₀ pv A' B' c' x₀' pv' =
  (  decide (0 < q) && S.hasX && (csgn P).isSome && (defCond f).all condLine && looseSame (floorTree S P q) a &&
    checkA A B ⟨tanIn (tanT q) S, []⟩ f c x₀ pv &&
    match endL true S, endL false S with
    | some (.inl u), some (.inl v) => checkA A' B' ⟨.mul .x (.add u (.neg v)), []⟩ P c' x₀' pv'
    | _, _ => false) := rfl
example (q : ℚ) : tanT q = .tan (.mul (.rat (q / 2)) .x) := rfl
example (S P : DExpr) (q : ℚ) : floorTree S P q = .add (tanIn (tanT q) S)
    (.mul P (.floor (.mul (.add (.mul (.rat q) .x) .pi) (.inv (.mul (.rat 2) .pi))))) := rfl
example (T a b : DExpr) : tanIn T (.add a b) = .add (tanIn T a) (tanIn T b) := rfl
example (T : DExpr) : tanIn T .x = T := rfl
example (s : Bool) : endL s .x = some (.inr s) := rfl
example (s : Bool) (a : DExpr) : endL s (.arctan a) = match endL s a with
    | some (.inr p) => some (.inl (.mul (.rat (if p then 1/2 else -1/2)) .pi))
    | _ => none := rfl
example (a : DExpr) : condLine (.ne0 a) = (Risch.Analytic.ArcG0.condEverywhere (.ne0 a) || (posL true a || (csgn a).isSome ||
    (match rng a with | some (l, h) => 0 < l || h < 0 | none => false) || ratLine false a)) := rfl
example (a : DExpr) : condLine (.pos a) = (Risch.Analytic.ArcG0.condEverywhere (.pos a) ||
    (posL true a || csgn a == some true || ratLine true a)) := rfl
example (a : DExpr) : condLine (.cosNe0 a) = false := rfl
example (p : Poly ℚ) : noZero p = (p != 0 && (Risch.Sturm.isolate p).isEmpty) := rfl
example (pos : Bool) (a : DExpr) : ratLine pos a = (Risch.Analytic.ArcG0.Plain a &&
    match Risch.Analytic.ArcG0.evalR Risch.Analytic.ArcG0.sVar 0 a with
    | some v => noZero v.num && (!pos || decide (0 < v.num.eval 0 * v.den.eval 0))
    | none => false) := rfl
example (a : DExpr) : rng (.sin a) = some (-1, 1) := rfl
example (s : Bool) (a : DExpr) (k : ℤ) : posL s (.zpow a k) = (!s && k % 2 == 0) := rfl

-- looseSame_limit
theorem looseSame_limit :
    ∀ {a b : DExpr} (h : looseSame a b = true) (env : ℕ → ℝ) (t L : ℝ),
    Filter.Tendsto (fun s => a.val env s) (nhdsWithin t {s | a.DefinedAt env s}) (nhds L) ↔
    Filter.Tendsto (fun s => b.val env s) (nhdsWithin t {s | b.DefinedAt env s}) (nhds L) :=
  @_root_.Risch.Display.Atoms.looseSame_limit
example : type_of% @looseSame_limit = type_of% @_root_.Risch.Display.Atoms.looseSame_limit := rfl
#same_binders looseSame_limit _root_.Risch.Display.Atoms.looseSame_limit

-- looseSame_antiderivLim
theorem looseSame_antiderivLim :
    ∀ {a b : DExpr} (h : looseSame a b = true) {env : ℕ → ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (ha : AntiderivLim env a f I), AntiderivLim env b f I :=
  @_root_.Risch.Display.Atoms.looseSame_antiderivLim
example : type_of% @looseSame_antiderivLim = type_of% @_root_.Risch.Display.Atoms.looseSame_antiderivLim := rfl
#same_binders looseSame_antiderivLim _root_.Risch.Display.Atoms.looseSame_antiderivLim

-- checkFloor_sound
theorem checkFloor_sound :
    ∀ {a f S P : DExpr} {q : ℚ} {A : List DExpr} {B : List (Pol A.length)} {c : Cert A.length} {x₀ : ℚ}
    {pv : List ℚ} {A' : List DExpr} {B' : List (Pol A'.length)} {c' : Cert A'.length} {x₀' : ℚ} {pv' : List ℚ}
    (h : checkFloor a f S P q A B c x₀ pv A' B' c' x₀' pv' = true) (env : ℕ → ℝ),
    (∀ t, f.DefinedAt env t) ∧ AntiderivLim env a (fun t => f.val env t) Set.univ :=
  @_root_.Risch.Display.Atoms.checkFloor_sound
example : type_of% @checkFloor_sound = type_of% @_root_.Risch.Display.Atoms.checkFloor_sound := rfl
#same_binders checkFloor_sound _root_.Risch.Display.Atoms.checkFloor_sound

end Adr78Check
