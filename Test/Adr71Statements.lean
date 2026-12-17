import Risch.Sturm.Isolate

/-!
# ADR 0071's signed-off statements (F3: Sturm's theorem and verified real root isolation)

Each signed statement is copied in `∀`-form and proved by the repository theorem of the same name, with
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`; definitions are pinned by their bodies. F3-S′ is
in its amended form (§13.1). Negative controls and the path-test statement check: `scripts/test_adr71_statements.py`.
Docstrings are not compared.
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

/-! ## ADR 0071 (signed off §12; F3-S′ amended §13.1) -/

namespace Adr71Check

open Polynomial CompPoly Risch.Sturm

-- D-SV, D-SVinf (pinned by their bodies)
example (l : List ℝ[X]) (x : ℝ) : sturmVar l x = (l.map fun q => q.eval x).signVariations := rfl
example (l : List ℝ[X]) : sturmVarTop l = (l.map leadingCoeff).signVariations := rfl
example (l : List ℝ[X]) : sturmVarBot l = (l.map fun q => (-1) ^ q.natDegree * q.leadingCoeff).signVariations := rfl

-- D-SC (its unfolding equation)
example (p q : QP) :
    sturmSeqC p q = if p = 0 then [] else p :: sturmSeqC q (-(CPolynomial.C q.leadingCoeff * p.mod q)) := by
  rw [sturmSeqC]

-- D-CELL (constructors through the recursor's type; the set of a cell)
universe u in
example : type_of% @Cell.rec.{u} = ∀ {motive : Cell → Sort u}, (∀ r, motive (.pt r)) → (∀ l u, motive (.ivl l u)) →
    ∀ t, motive t := rfl
example (r : ℚ) : (Cell.pt r).set = {(r : ℝ)} := rfl
example (l u : ℚ) : (Cell.ivl l u).set = Set.Ioo (l : ℝ) u := rfl

-- D-ISOI's helpers and D-ISO (pinned by their bodies)
example (l : List QP) (x : ℚ) : varC l x = (l.map fun q => q.eval x).signVariations := rfl
example (p : QP) : sqfr p = p / ((sturmSeqC p (CPolynomial.derivative p)).getLast?.getD 1) := rfl
example (r : QP) (l u : ℚ) : cntC r l u = (let s := sturmSeqC r (CPolynomial.derivative r)
    (varC s l : ℤ) - varC s u - (if r.eval u = 0 then 1 else 0)) := rfl
example (r : QP) (n : ℕ) (l u : ℚ) : bisectF r n l u =
    (let k := cntC r l u
    if k = 0 then some []
    else if k = 1 ∧ r.eval l ≠ 0 ∧ r.eval u ≠ 0 then some [.ivl l u]
    else match n with
      | 0 => none
      | n + 1 =>
        let m := (l + u) / 2
        match bisectF r n l m, bisectF r n m u with
        | some A, some B => some (A ++ (if r.eval m = 0 then [.pt m] else []) ++ B)
        | _, _ => none) := by
  rw [bisectF.eq_def]
  rfl
example (p : QP) (a b : ℚ) : isolateIcc p a b =
    (if h : p = 0 ∨ b < a then []
    else
      (if p.eval a = 0 then [.pt a] else []) ++
        (if hab : a = b then []
         else ((bisectF (sqfr p) (Nat.find (exists_fuel (not_or.1 h).1
            (lt_of_le_of_ne (not_lt.1 (not_or.1 h).2) hab))) a b).getD [])) ++
        (if a ≠ b ∧ p.eval b = 0 then [.pt b] else [])) := rfl
example (p : QP) : rootBound p =
    1 + ((List.range p.natDegree).map fun i => |p.coeff i / p.leadingCoeff|).foldr max 0 := rfl
example (p : QP) : isolate p = isolateIcc p (-rootBound p) (rootBound p) := rfl

-- card_roots_Ioo_eq_sturmVar (F3-S)
theorem card_roots_Ioo_eq_sturmVar :
    ∀ {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0),
      ((p.roots.toFinset.filter fun x => a < x ∧ x < b).card : ℤ) =
        sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b :=
  @_root_.Risch.Sturm.card_roots_Ioo_eq_sturmVar
example : type_of% @card_roots_Ioo_eq_sturmVar = type_of% @_root_.Polynomial.card_roots_Ioo_eq_sturmVar := rfl
#same_binders card_roots_Ioo_eq_sturmVar _root_.Polynomial.card_roots_Ioo_eq_sturmVar
example : type_of% @card_roots_Ioo_eq_sturmVar = type_of% @_root_.Risch.Sturm.card_roots_Ioo_eq_sturmVar := rfl
#same_binders card_roots_Ioo_eq_sturmVar _root_.Risch.Sturm.card_roots_Ioo_eq_sturmVar

-- card_roots_Ioc_eq_sturmVar (F3-S′, amended §13.1)
theorem card_roots_Ioc_eq_sturmVar :
    ∀ {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) (ha : p.eval a ≠ 0)
      (hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0),
      ((p.roots.toFinset.filter fun x => a < x ∧ x ≤ b).card : ℤ) =
        sturmVar (sturmSeq p (derivative p)) a - sturmVar (sturmSeq p (derivative p)) b :=
  @_root_.Risch.Sturm.card_roots_Ioc_eq_sturmVar
example : type_of% @card_roots_Ioc_eq_sturmVar = type_of% @_root_.Polynomial.card_roots_Ioc_eq_sturmVar := rfl
#same_binders card_roots_Ioc_eq_sturmVar _root_.Polynomial.card_roots_Ioc_eq_sturmVar
example : type_of% @card_roots_Ioc_eq_sturmVar = type_of% @_root_.Risch.Sturm.card_roots_Ioc_eq_sturmVar := rfl
#same_binders card_roots_Ioc_eq_sturmVar _root_.Risch.Sturm.card_roots_Ioc_eq_sturmVar

-- card_roots_eq_sturmVarBot_sub_sturmVarTop (F3-S∞)
theorem card_roots_eq_sturmVarBot_sub_sturmVarTop :
    ∀ {p : ℝ[X]} (hp : p ≠ 0),
      (p.roots.toFinset.card : ℤ) =
        sturmVarBot (sturmSeq p (derivative p)) - sturmVarTop (sturmSeq p (derivative p)) :=
  @_root_.Risch.Sturm.card_roots_eq_sturmVarBot_sub_sturmVarTop
example : type_of% @card_roots_eq_sturmVarBot_sub_sturmVarTop =
    type_of% @_root_.Polynomial.card_roots_eq_sturmVarBot_sub_sturmVarTop := rfl
#same_binders card_roots_eq_sturmVarBot_sub_sturmVarTop _root_.Polynomial.card_roots_eq_sturmVarBot_sub_sturmVarTop
example : type_of% @card_roots_eq_sturmVarBot_sub_sturmVarTop = type_of% @_root_.Risch.Sturm.card_roots_eq_sturmVarBot_sub_sturmVarTop := rfl
#same_binders card_roots_eq_sturmVarBot_sub_sturmVarTop _root_.Risch.Sturm.card_roots_eq_sturmVarBot_sub_sturmVarTop

-- sturmSeqC_toPoly (F3-C)
theorem sturmSeqC_toPoly :
    ∀ (p q : QP), (sturmSeqC p q).map CPolynomial.toPoly = Polynomial.sturmSeq p.toPoly q.toPoly :=
  @_root_.Risch.Sturm.sturmSeqC_toPoly
example : type_of% @sturmSeqC_toPoly = type_of% @_root_.Risch.Sturm.sturmSeqC_toPoly := rfl
#same_binders sturmSeqC_toPoly _root_.Risch.Sturm.sturmSeqC_toPoly

-- isolateIcc_spec (F3-II)
theorem isolateIcc_spec :
    ∀ {p : QP} (hp : p ≠ 0) (a b : ℚ),
      (∀ c ∈ isolateIcc p a b, c.set ⊆ Set.Icc (a : ℝ) b) ∧
      (∀ c ∈ isolateIcc p a b, ∃! x, x ∈ c.set ∧ (toR p).eval x = 0) ∧
      (∀ x : ℝ, x ∈ Set.Icc (a : ℝ) b → (toR p).eval x = 0 → ∃ c ∈ isolateIcc p a b, x ∈ c.set) ∧
      (isolateIcc p a b).Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∧
      (∀ l u, Cell.ivl l u ∈ isolateIcc p a b → l < u ∧ (toR p).eval (l : ℝ) ≠ 0 ∧ (toR p).eval (u : ℝ) ≠ 0) :=
  @_root_.Risch.Sturm.isolateIcc_spec
example : type_of% @isolateIcc_spec = type_of% @_root_.Risch.Sturm.isolateIcc_spec := rfl
#same_binders isolateIcc_spec _root_.Risch.Sturm.isolateIcc_spec

-- isolate_spec (F3-I)
theorem isolate_spec :
    ∀ {p : QP} (hp : p ≠ 0),
      (∀ c ∈ isolate p, ∃! x, x ∈ c.set ∧ (toR p).eval x = 0) ∧
      (∀ x : ℝ, (toR p).eval x = 0 → ∃ c ∈ isolate p, x ∈ c.set) ∧
      (isolate p).Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∧
      (∀ l u, Cell.ivl l u ∈ isolate p → l < u ∧ (toR p).eval (l : ℝ) ≠ 0 ∧ (toR p).eval (u : ℝ) ≠ 0) :=
  @_root_.Risch.Sturm.isolate_spec
example : type_of% @isolate_spec = type_of% @_root_.Risch.Sturm.isolate_spec := rfl
#same_binders isolate_spec _root_.Risch.Sturm.isolate_spec

-- isolate_length (F3-I′)
theorem isolate_length :
    ∀ {p : QP} (hp : p ≠ 0), (isolate p).length = (toR p).roots.toFinset.card :=
  @_root_.Risch.Sturm.isolate_length
example : type_of% @isolate_length = type_of% @_root_.Risch.Sturm.isolate_length := rfl
#same_binders isolate_length _root_.Risch.Sturm.isolate_length

end Adr71Check
