import Risch

/-!
# ADR 0007's signed-off statements, machine-checked against the repository (stage P1)

The statements of ADR 0007 (signed off 2026-11-07, draft v3) that stage P1 ports into `Risch/B1/`:
S1–S5, whose texts are unchanged since draft v1 and are copied from v1, and S6, S7,
`combFam_undecided` and R2 (`noRoot_no`), copied from v3. Each copy is proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(binder count, kinds and names, instance binders' generated names excepted: `rfl` ignores binder
kinds, ADR 0007 re-review L-2). If a repository statement drifts from its signed-off text, this file
stops compiling. Negative control: `scripts/test_adr7_statements.py`. Docstrings are not compared.
The headline statements (H-B1–H-B13 and the helpers on `rischN`) join in stage P2.

**Stage P4** (the section at the end): P4's stage statements R1a–R1g and R1 (`nthRootC_complete`,
whose statement is the signed-off `NthRootComplete`), copied from ADR 0007 Appendix G (signed off
2026-11-07, `9640d44`), each proved by the repository lemma of the same name in
`Risch/B1/RootComplete.lean`, with the same `rfl` and `#same_binders` comparisons.
-/

universe u

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1
open scoped Differential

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

namespace Risch.Test.Adr7Statements

-- notElem_exit: text of draft v1 (unchanged in v2, v3)
theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)
    (hη : integrateWith orc T η = .int cη) (hα : integrateWith orc T α = .no) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.notElem_exit orc hc T hreg η α cη hη hα)

example : type_of% @notElem_exit = type_of% @_root_.Risch.B1.notElem_exit := rfl
#same_binders notElem_exit _root_.Risch.B1.notElem_exit

-- b1Target_none: text of draft v1 (unchanged in v2, v3)
theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1Target T cη cα = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.b1Target_none T hreg η α hηr cη cα hcη hcα hrη hrα h)

example : type_of% @b1Target_none = type_of% @_root_.Risch.B1.b1Target_none := rfl
#same_binders b1Target_none _root_.Risch.B1.b1Target_none

-- b1Core_correct: text of draft v1 (unchanged in v2, v3)
theorem b1Core_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    match b1Core T η α (integrateWith orc T η) (integrateWith orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True :=
  (_root_.Risch.B1.b1Core_correct orc hc T hreg η α hηr)

example : type_of% @b1Core_correct = type_of% @_root_.Risch.B1.b1Core_correct := rfl
#same_binders b1Core_correct _root_.Risch.B1.b1Core_correct

-- b1Fam_correct: text of draft v1 (unchanged in v2, v3)
theorem b1Fam_correct : OracleCorrectAll b1Fam :=
  (_root_.Risch.B1.b1Fam_correct )

example : type_of% @b1Fam_correct = type_of% @_root_.Risch.B1.b1Fam_correct := rfl
#same_binders b1Fam_correct _root_.Risch.B1.b1Fam_correct

-- b1At_undecided: text of draft v1 (unchanged in v2, v3)
theorem b1At_undecided {j : ℕ} (T : Tower j) (η α : Lvl j) (h : b1At j T η α = .undecided) :
    α ≠ 0 ∧
    ((∀ c, integrateWith (b1Below j) T η ≠ .int c) ∨
     (∃ c, integrateWith (b1Below j) T η = .int c ∧ c.roots ≠ []) ∨
     integrateWith (b1Below j) T α = .other ∨
     (∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots ≠ []) ∨
     (∃ cη cα m N u, integrateWith (b1Below j) T η = .int cη ∧
        integrateWith (b1Below j) T α = .int cα ∧ b1Target T cη cα = some (m, N, u) ∧
        ∀ z, nthRootC j N u = some z →
          ¬ (z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z))) :=
  (_root_.Risch.B1.b1At_undecided T η α h)

example : type_of% @b1At_undecided = type_of% @_root_.Risch.B1.b1At_undecided := rfl
#same_binders b1At_undecided _root_.Risch.B1.b1At_undecided

-- combFam_correct: text of draft v3
theorem combFam_correct : OracleCorrectAll combFam :=
  (_root_.Risch.B1.combFam_correct )

example : type_of% @combFam_correct = type_of% @_root_.Risch.B1.combFam_correct := rfl
#same_binders combFam_correct _root_.Risch.B1.combFam_correct

-- combFam_decides: text of draft v3
theorem combFam_decides {j : ℕ} (T : Tower j) (η α : Lvl j) :
    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧
    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) :=
  (_root_.Risch.B1.combFam_decides T η α)

example : type_of% @combFam_decides = type_of% @_root_.Risch.B1.combFam_decides := rfl
#same_binders combFam_decides _root_.Risch.B1.combFam_decides

-- combFam_undecided: text of draft v3
theorem combFam_undecided {j : ℕ} {T : Tower j} {η α : Lvl j} (h : combFam T η α = .undecided) :
    expFam T η α = .undecided ∧ b1Fam T η α = .undecided :=
  (_root_.Risch.B1.combFam_undecided h)

example : type_of% @combFam_undecided = type_of% @_root_.Risch.B1.combFam_undecided := rfl
#same_binders combFam_undecided _root_.Risch.B1.combFam_undecided

-- noRoot_no: text of draft v3
theorem noRoot_no (hR : NthRootComplete) {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.noRoot_no hR T hreg η α hηr cη cα hcη hcα hrη hrα m N u ht hn)

example : type_of% @noRoot_no = type_of% @_root_.Risch.B1.noRoot_no := rfl
#same_binders noRoot_no _root_.Risch.B1.noRoot_no

/-! ## Stage P4: R1's stage statements (ADR 0007 Appendix G, signed off 2026-11-07) -/

section P4

open CompPoly.CPolynomial

variable {K : Type} [Field K] [DecidableEq K]

-- R1a monicRoot_spec: text of Appendix G
theorem monicRoot_spec {N : ℕ} {p r : Poly K} (h : monicRoot N p = some r) : r ^ N = p :=
  (_root_.Risch.B1.monicRoot_spec h)

example : type_of% @monicRoot_spec = type_of% @_root_.Risch.B1.monicRoot_spec := rfl
#same_binders monicRoot_spec _root_.Risch.B1.monicRoot_spec

-- R1b monicRoot_complete: text of Appendix G
theorem monicRoot_complete [CharZero K] (N : ℕ) (hN : 0 < N) (r : Poly K) (hr : r.monic = true) :
    monicRoot N (r ^ N) = some r :=
  (_root_.Risch.B1.monicRoot_complete N hN r hr)

example : type_of% @monicRoot_complete = type_of% @_root_.Risch.B1.monicRoot_complete := rfl
#same_binders monicRoot_complete _root_.Risch.B1.monicRoot_complete

-- R1c Frac.pow_num_den: text of Appendix G
theorem Frac.pow_num_den (z : Frac K) (N : ℕ) :
    (z ^ N).1.num = z.1.num ^ N ∧ (z ^ N).1.den = z.1.den ^ N :=
  (_root_.Risch.B1.Frac.pow_num_den z N)

example : type_of% @Frac.pow_num_den = type_of% @_root_.Risch.B1.Frac.pow_num_den := rfl
#same_binders Frac.pow_num_den _root_.Risch.B1.Frac.pow_num_den

-- R1d Frac.cst_mul_num_den: text of Appendix G
theorem Frac.cst_mul_num_den {c : K} (hc : c ≠ 0) (u : Frac K) :
    (Frac.cst c * u).1.num = C c * u.1.num ∧ (Frac.cst c * u).1.den = u.1.den :=
  (_root_.Risch.B1.Frac.cst_mul_num_den hc u)

example : type_of% @Frac.cst_mul_num_den = type_of% @_root_.Risch.B1.Frac.cst_mul_num_den := rfl
#same_binders Frac.cst_mul_num_den _root_.Risch.B1.Frac.cst_mul_num_den

-- R1e rootFrac_complete: text of Appendix G
theorem rootFrac_complete [CharZero K] (N : ℕ) (hN : 0 < N) (base : K → Option K) (A : K → Prop)
    (hbase : ∀ a : K, a ≠ 0 → (∃ y c, A c ∧ c ≠ 0 ∧ y ^ N = c * a) →
      ∃ y, base a = some y ∧ ∃ c, A c ∧ c ≠ 0 ∧ y ^ N = c * a)
    (u : Frac K) (hu : u ≠ 0)
    (h : ∃ (z : Frac K) (c : K), A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u) :
    ∃ z, rootFrac N base u = some z ∧ ∃ c, A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u :=
  (_root_.Risch.B1.rootFrac_complete N hN base A hbase u hu h)

example : type_of% @rootFrac_complete = type_of% @_root_.Risch.B1.rootFrac_complete := rfl
#same_binders rootFrac_complete _root_.Risch.B1.rootFrac_complete

end P4

-- R1f the level step: texts of Appendix G
theorem ofL_mul' {k : ℕ} (a b : Lvl (k + 1)) : ofL (a * b) = ofL a * ofL b :=
  (_root_.Risch.B1.ofL_mul' a b)
theorem ofL_pow' {k : ℕ} (a : Lvl (k + 1)) (N : ℕ) : ofL (a ^ N) = ofL a ^ N :=
  (_root_.Risch.B1.ofL_pow' a N)
theorem ofL_ratCast' {k : ℕ} (q : ℚ) : ofL ((q : Lvl (k + 1))) = Frac.cst (q : Lvl k) :=
  (_root_.Risch.B1.ofL_ratCast' q)
theorem ofL0_mul' (a b : Lvl 0) : ofL0 (a * b) = ofL0 a * ofL0 b :=
  (_root_.Risch.B1.ofL0_mul' a b)
theorem ofL0_pow' (a : Lvl 0) (N : ℕ) : ofL0 (a ^ N) = ofL0 a ^ N :=
  (_root_.Risch.B1.ofL0_pow' a N)
theorem ofL0_ratCast' (q : ℚ) : ofL0 ((q : Lvl 0)) = Frac.cst q :=
  (_root_.Risch.B1.ofL0_ratCast' q)

example : type_of% @ofL_mul' = type_of% @_root_.Risch.B1.ofL_mul' := rfl
#same_binders ofL_mul' _root_.Risch.B1.ofL_mul'
example : type_of% @ofL_pow' = type_of% @_root_.Risch.B1.ofL_pow' := rfl
#same_binders ofL_pow' _root_.Risch.B1.ofL_pow'
example : type_of% @ofL_ratCast' = type_of% @_root_.Risch.B1.ofL_ratCast' := rfl
#same_binders ofL_ratCast' _root_.Risch.B1.ofL_ratCast'
example : type_of% @ofL0_mul' = type_of% @_root_.Risch.B1.ofL0_mul' := rfl
#same_binders ofL0_mul' _root_.Risch.B1.ofL0_mul'
example : type_of% @ofL0_pow' = type_of% @_root_.Risch.B1.ofL0_pow' := rfl
#same_binders ofL0_pow' _root_.Risch.B1.ofL0_pow'
example : type_of% @ofL0_ratCast' = type_of% @_root_.Risch.B1.ofL0_ratCast' := rfl
#same_binders ofL0_ratCast' _root_.Risch.B1.ofL0_ratCast'

-- R1g base0_hbase: text of Appendix G
theorem base0_hbase (N : ℕ) : ∀ a : ℚ, a ≠ 0 →
    (∃ (y c : ℚ), (fun _ => True) c ∧ c ≠ 0 ∧ y ^ N = c * a) →
    ∃ y, (fun _ => some 1 : ℚ → Option ℚ) a = some y ∧
      ∃ c : ℚ, (fun _ => True) c ∧ c ≠ 0 ∧ y ^ N = c * a :=
  (_root_.Risch.B1.base0_hbase N)

example : type_of% @base0_hbase = type_of% @_root_.Risch.B1.base0_hbase := rfl
#same_binders base0_hbase _root_.Risch.B1.base0_hbase

-- R1 nthRootC_complete: text of Appendix G (the statement is the signed-off `NthRootComplete`)
theorem nthRootC_complete : NthRootComplete :=
  (_root_.Risch.B1.nthRootC_complete )

example : type_of% @nthRootC_complete = type_of% @_root_.Risch.B1.nthRootC_complete := rfl
#same_binders nthRootC_complete _root_.Risch.B1.nthRootC_complete

-- R1's definition itself: `NthRootComplete` unfolds to its signed-off text (ADR 0007 Appendix A, R1)
example : NthRootComplete ↔
    ∀ (k N : ℕ) (u : Lvl k), 0 < N → u ≠ 0 →
      (∃ (z : Lvl k) (c : ℚ), c ≠ 0 ∧ z ^ N = (c : Lvl k) * u) →
      ∃ z, nthRootC k N u = some z ∧ ∃ c : ℚ, c ≠ 0 ∧ z ^ N = (c : Lvl k) * u := Iff.rfl

end Risch.Test.Adr7Statements
