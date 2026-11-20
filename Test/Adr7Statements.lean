import Risch.QLog.Headline
import Risch.Structure.CC.Tower

/-!
# ADR 0007's signed-off statements, machine-checked against the repository (stages P1–P4)

The statements of ADR 0007 (signed off 2026-11-07, draft v3) that stage P1 ports into `Risch/B1/`:
S1–S5, whose texts are unchanged since draft v1 and are copied from v1, and S6, S7,
`combFam_undecided` and R2 (`noRoot_no`), copied from v3. Each copy is proved by the repository
lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(binder count, kinds and names, instance binders' generated names excepted: `rfl` ignores binder
kinds, ADR 0007 re-review L-2). If a repository statement drifts from its signed-off text, this file
stops compiling. Negative control: `scripts/test_adr7_statements.py`. Docstrings are not compared.
Stages P2 and P3 add the headline statements (H-B1–H-B13) and the helpers, below.

**Stage P4** (the section before the headlines' (P2, P3), which opens variables `C`, `L` that would shadow
`CompPoly.CPolynomial.C`): P4's stage statements R1a–R1g and R1 (`nthRootC_complete`,
whose statement is the signed-off `NthRootComplete`), copied from ADR 0007 Appendix G (signed off
2026-11-07, `9640d44`), each proved by the repository lemma of the same name in
`Risch/B1/RootComplete.lean`, with the same `rfl` and `#same_binders` comparisons.

**Option 2** (section `O2`): the complete rational-root finder's statements (signed off
2026-11-08, with its three amendments), each proved by the repository lemma of the same name in
`Risch/Rational/FastRoots.lean`, `Risch/Rational/HenselRoots.lean` or (`fastRationalRoots_one`)
`Risch/Exp/Spec/BaseLevelSpec.lean`, with the same comparisons.

**Conjecture K1** (section `K1`): K1-D1, K1-D2 (by `Iff.rfl` against their signed-off bodies), K1's
sanity tests, K1-L1–L7, K1-S1–S6 and K1-S (Appendix H, provenance part signed off 2026-11-08; K1-L5
as amended 2026-11-09), `qlog_log_descent` (signed off 2026-11-09, text of
`drafts/k3/K3descent.lean`) the helper `isRegularTower_prefix`, K1-B0, K1-B1, K1-B2, K1-B3 and K1-H (`risch_ne_unknown`)
restated on option 2 (Appendix I, signed off 2026-11-10), and K1-B2's stage statements B2-R1–R3,
B2-C and B2-D (Appendix J, signed off 2026-11-10; four unused hypotheses dropped, signed off
2026-11-10: K1-B1's `hreg`, B2-R3's `hnc`, B2-D's `hs`, `qlog_ippNextX`'s `[ToRat K] [FastResultant K]`), each proved by the repository lemma of the same name in `Risch/QLog/`,
with the same comparisons. `CC_9_3_1` (CC-1 (log, exp) without `hγc`, CC-B, CC, and `below`'s body;
signed off 2026-11-10) is at the end, in its own namespace (the file's `variable {C L …}` would
shadow `Polynomial.C`), proved by `Risch/Structure/CC/`.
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

/-! ## Option 2: the complete rational-root finder (ADR 0007, signed off 2026-11-08)

Texts as signed off, with the three sign-off amendments: `newton_step` takes `m` a positive power
of `p` (the draft's `p ∣ m` was false), `monicT_root` drops `h0'`, and `bezoutZ_spec` drops the
unused `hp`. O2-S1, O2-S2 and O2-K are the existing texts of `mem_fastRationalRoots`,
`nodup_fastRationalRoots` and `fastRationalRoots_one`, unchanged by the new body. -/

section O2

open CompPoly CPolynomial Risch.Poly Risch.Poly.O2

-- O2-S1 mem_fastRationalRoots: text unchanged
theorem mem_fastRationalRoots {R : Poly ℚ} {r : ℚ} (h : r ∈ fastRationalRoots R) :
    (toPoly R).eval r = 0 :=
  (_root_.Risch.Poly.mem_fastRationalRoots h)

example : type_of% @mem_fastRationalRoots = type_of% @_root_.Risch.Poly.mem_fastRationalRoots := rfl
#same_binders mem_fastRationalRoots _root_.Risch.Poly.mem_fastRationalRoots

-- O2-S2 nodup_fastRationalRoots: text unchanged
theorem nodup_fastRationalRoots (R : Poly ℚ) : (fastRationalRoots R).Nodup :=
  (_root_.Risch.Poly.nodup_fastRationalRoots R)

example : type_of% @nodup_fastRationalRoots = type_of% @_root_.Risch.Poly.nodup_fastRationalRoots := rfl
#same_binders nodup_fastRationalRoots _root_.Risch.Poly.nodup_fastRationalRoots

-- O2-K fastRationalRoots_one: text unchanged
theorem fastRationalRoots_one : Poly.fastRationalRoots (1 : Poly ℚ) = [] :=
  (_root_.Risch.Exp.fastRationalRoots_one)

example : type_of% @fastRationalRoots_one = type_of% @_root_.Risch.Exp.fastRationalRoots_one := rfl

-- O2-C mem_roots_of_eval_eq_zero: signed-off text
theorem mem_roots_of_eval_eq_zero {R : Poly ℚ} (hR : toPoly R ≠ 0) {r : ℚ}
    (hr : (toPoly R).eval r = 0) : r ∈ roots R :=
  (_root_.Risch.Poly.O2.mem_roots_of_eval_eq_zero hR hr)

example : type_of% @mem_roots_of_eval_eq_zero = type_of% @_root_.Risch.Poly.O2.mem_roots_of_eval_eq_zero := rfl
#same_binders mem_roots_of_eval_eq_zero _root_.Risch.Poly.O2.mem_roots_of_eval_eq_zero

-- O2-C for `fastRationalRoots` (its body is `O2.roots`)
theorem mem_fastRationalRoots_of_eval_eq_zero {R : Poly ℚ} (hR : toPoly R ≠ 0) {r : ℚ}
    (hr : (toPoly R).eval r = 0) : r ∈ fastRationalRoots R :=
  (_root_.Risch.Poly.mem_fastRationalRoots_of_eval_eq_zero hR hr)

example : type_of% @mem_fastRationalRoots_of_eval_eq_zero = type_of% @_root_.Risch.Poly.mem_fastRationalRoots_of_eval_eq_zero := rfl
#same_binders mem_fastRationalRoots_of_eval_eq_zero _root_.Risch.Poly.mem_fastRationalRoots_of_eval_eq_zero

-- O2-1 bezoutZ_spec: signed-off text, `hp` dropped
theorem bezoutZ_spec {G u v : List ℤ} {D : ℕ} (h : bezoutZ G = some (u, v, D)) {p : ℕ}
    (hpD : ¬ p ∣ D) (y : ℤ) :
    ¬ ((p : ℤ) ∣ evalZ G y ∧ (p : ℤ) ∣ evalZ (derivZ G) y) :=
  (_root_.Risch.Poly.O2.bezoutZ_spec h hpD y)

example : type_of% @bezoutZ_spec = type_of% @_root_.Risch.Poly.O2.bezoutZ_spec := rfl
#same_binders bezoutZ_spec _root_.Risch.Poly.O2.bezoutZ_spec

-- O2-1' goodPrime_spec: signed-off text
theorem goodPrime_spec (D : ℕ) (hD : 1 ≤ D) (fuel k : ℕ) (hk : 2 ≤ k) :
    (goodPrime D fuel k).Prime ∧ ¬ goodPrime D fuel k ∣ D :=
  (_root_.Risch.Poly.O2.goodPrime_spec D hD fuel k hk)

example : type_of% @goodPrime_spec = type_of% @_root_.Risch.Poly.O2.goodPrime_spec := rfl
#same_binders goodPrime_spec _root_.Risch.Poly.O2.goodPrime_spec

-- O2-2 newton_step: signed-off text, with `m` a positive power of `p`
theorem newton_step {G : List ℤ} {y r m : ℤ} {p : ℕ} (hp : p.Prime)
    (hm : ∃ k, 0 < k ∧ m = (p : ℤ) ^ k)
    (hy : evalZ G y = 0) (hry : r ≡ y [ZMOD m]) (hG' : ¬ (p : ℤ) ∣ evalZ (derivZ G) r) :
    (r - evalModZ G r (m * m) * invModZ (evalModZ (derivZ G) r (m * m)) (m * m)) % (m * m)
      ≡ y [ZMOD m * m] :=
  (_root_.Risch.Poly.O2.newton_step hp hm hy hry hG')

example : type_of% @newton_step = type_of% @_root_.Risch.Poly.O2.newton_step := rfl
#same_binders newton_step _root_.Risch.Poly.O2.newton_step

-- O2-2' henselLift_spec: signed-off text
theorem henselLift_spec {G : List ℤ} {y : ℤ} {p : ℕ} (hp : p.Prime)
    (hy : evalZ G y = 0) (hsimple : ¬ (p : ℤ) ∣ evalZ (derivZ G) y) (x : ℕ) (hx : (x : ℤ) ≡ y [ZMOD p])
    (bound : ℤ) :
    let rm := henselLift G (derivZ G) bound (Nat.log 2 bound.toNat + 2) x p
    bound < rm.2 ∧ rm.1 ≡ y [ZMOD rm.2] :=
  (_root_.Risch.Poly.O2.henselLift_spec hp hy hsimple x hx bound)

example : type_of% @henselLift_spec = type_of% @_root_.Risch.Poly.O2.henselLift_spec := rfl
#same_binders henselLift_spec _root_.Risch.Poly.O2.henselLift_spec

-- O2-4 monicT_root: signed-off text, `h0'` dropped
theorem monicT_root {F₁ : List ℤ} (h0 : F₁.head? ≠ some 0) (hd : 2 ≤ F₁.length)
    (hl : F₁.getLastD 0 ≠ 0) {c : ℚ} (hc : (toPoly (ofIntList F₁)).eval c = 0) :
    ∃ y : ℤ, (y : ℚ) = F₁.getLastD 0 * c ∧ evalZ (monicT F₁) y = 0 ∧
      y.natAbs ≤ (evalZ (monicT F₁) 0).natAbs ∧ evalZ (monicT F₁) 0 ≠ 0 :=
  (_root_.Risch.Poly.O2.monicT_root h0 hd hl hc)

example : type_of% @monicT_root = type_of% @_root_.Risch.Poly.O2.monicT_root := rfl
#same_binders monicT_root _root_.Risch.Poly.O2.monicT_root

-- O2-5 symRes_eq: signed-off text
theorem symRes_eq {y r m B : ℤ} (hm : 2 * B < m) (hy : y.natAbs ≤ B.natAbs) (hB : 0 ≤ B)
    (hr : r ≡ y [ZMOD m]) : symRes r m = y :=
  (_root_.Risch.Poly.O2.symRes_eq hm hy hB hr)

example : type_of% @symRes_eq = type_of% @_root_.Risch.Poly.O2.symRes_eq := rfl
#same_binders symRes_eq _root_.Risch.Poly.O2.symRes_eq

end O2

/-! ## Conjecture K1: ℚ-log form (ADR 0007 Appendix H, provenance part signed off 2026-11-08)

K1-D1 and K1-D2 (unfolded to their signed-off bodies by `Iff.rfl`), K1's sanity tests, K1-L1–L3
and K1-S1–S3, copied from Appendix H (the K3 subsection records their proofs), each proved by the
repository lemma of the same name in `Risch/QLog/`, with the same comparisons. -/

section K1

open Risch.QLog
open CompPoly (CPolynomial)

-- K1-D1 `IsQLogForm`: unfolds to the signed-off body
example {k : Type*} [Field k] [Differential k] (α : k) : IsQLogForm α ↔
    ∃ (c : k) (hs : List (ℚ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧
      α = c′ + (hs.map fun p => (p.1 : k) * (p.2′ / p.2)).sum := Iff.rfl

-- K1-D2 `PLDQ.QLog`: unfolds to the signed-off body
example {n : ℕ} {T : Tower n} (q : PLDQ T) : q.QLog ↔
    (letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
     IsQLogForm q.α) := Iff.rfl

-- sanity: qlog_deriv, text of Appendix H
theorem qlog_deriv {k : Type*} [Field k] [Differential k] (c : k) : IsQLogForm c′ :=
  (_root_.Risch.QLog.qlog_deriv c)

example : type_of% @qlog_deriv.{u} = type_of% @_root_.Risch.QLog.qlog_deriv.{u} := rfl
#same_binders qlog_deriv _root_.Risch.QLog.qlog_deriv

-- sanity: qlog_logDeriv, text of Appendix H
theorem qlog_logDeriv {k : Type*} [Field k] [Differential k] (q : ℚ) (h : k) (hh : h ≠ 0) :
    IsQLogForm ((q : k) * (h′ / h)) :=
  (_root_.Risch.QLog.qlog_logDeriv q h hh)

example : type_of% @qlog_logDeriv.{u} = type_of% @_root_.Risch.QLog.qlog_logDeriv.{u} := rfl
#same_binders qlog_logDeriv _root_.Risch.QLog.qlog_logDeriv

-- sanity: qlog_zero_derivation, text of Appendix H
theorem qlog_zero_derivation (a : ℚ) (ha : a ≠ 0) :
    letI : Differential ℚ := ⟨0⟩
    ¬ IsQLogForm a :=
  (_root_.Risch.QLog.qlog_zero_derivation a ha)

example : type_of% @qlog_zero_derivation = type_of% @_root_.Risch.QLog.qlog_zero_derivation := rfl
#same_binders qlog_zero_derivation _root_.Risch.QLog.qlog_zero_derivation

-- sanity: qlog_inv_x, text of Appendix H
theorem qlog_inv_x :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    IsQLogForm (1 / Lvl.x 0) :=
  (_root_.Risch.QLog.qlog_inv_x)

example : type_of% @qlog_inv_x = type_of% @_root_.Risch.QLog.qlog_inv_x := rfl
#same_binders qlog_inv_x _root_.Risch.QLog.qlog_inv_x

-- sanity: not_qlog_irrational, text of Appendix H
theorem not_qlog_irrational :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsQLogForm (1 / (Lvl.x 0 ^ 2 - 2)) :=
  (_root_.Risch.QLog.not_qlog_irrational)

example : type_of% @not_qlog_irrational = type_of% @_root_.Risch.QLog.not_qlog_irrational := rfl
#same_binders not_qlog_irrational _root_.Risch.QLog.not_qlog_irrational

section Local

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

-- K1-L1 rdeExp_qlog_specialDenom: text of Appendix H
theorem rdeExp_qlog_specialDenom (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .specialDenom → q.QLog :=
  (_root_.Risch.QLog.rdeExp_qlog_specialDenom T' b0 hreg orc rdeBelow derivBelow f g hf qs h)

example : type_of% @rdeExp_qlog_specialDenom = type_of% @_root_.Risch.QLog.rdeExp_qlog_specialDenom := rfl
#same_binders rdeExp_qlog_specialDenom _root_.Risch.QLog.rdeExp_qlog_specialDenom

-- K1-L2 rdeExp_qlog_degreeBound: text of Appendix H
theorem rdeExp_qlog_degreeBound (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .degreeBound → q.QLog :=
  (_root_.Risch.QLog.rdeExp_qlog_degreeBound T' b0 hreg orc rdeBelow derivBelow f g hf qs h)

example : type_of% @rdeExp_qlog_degreeBound = type_of% @_root_.Risch.QLog.rdeExp_qlog_degreeBound := rfl
#same_binders rdeExp_qlog_degreeBound _root_.Risch.QLog.rdeExp_qlog_degreeBound

-- K1-L3 rdeExp_qlog_cancel: text of Appendix H
theorem rdeExp_qlog_cancel (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .cancel → q.QLog :=
  (_root_.Risch.QLog.rdeExp_qlog_cancel T' b0 hreg orc rdeBelow derivBelow f g hf qs h)

example : type_of% @rdeExp_qlog_cancel = type_of% @_root_.Risch.QLog.rdeExp_qlog_cancel := rfl
#same_binders rdeExp_qlog_cancel _root_.Risch.QLog.rdeExp_qlog_cancel

-- K1-L4 alphaSD_qlog: text of Appendix H
theorem alphaSD_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (α : Lvl n) (hα : F.alphaSD = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α :=
  (_root_.Risch.QLog.alphaSD_qlog T' b0 hreg f g F hF hf α hα)

example : type_of% @alphaSD_qlog = type_of% @_root_.Risch.QLog.alphaSD_qlog := rfl
#same_binders alphaSD_qlog _root_.Risch.QLog.alphaSD_qlog

-- K1-L5 alphaDB_qlog: text of Appendix H
theorem alphaDB_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ}
    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (nS : ℤ) (α : Lvl n) (hα : (expBD T' b0 F nS).alphaDB = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α :=
  (_root_.Risch.QLog.alphaDB_qlog T' b0 hreg f g F hF hf nS α hα)

example : type_of% @alphaDB_qlog = type_of% @_root_.Risch.QLog.alphaDB_qlog := rfl
#same_binders alphaDB_qlog _root_.Risch.QLog.alphaDB_qlog

-- K1-L6 ldAlpha0_qlog: text of Appendix H
theorem ldAlpha0_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) (α : Lvl (n + 1))
    (hα : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm α)
    (α₀ : Lvl n) (h : ldAlpha0 T' b0 α = some α₀) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α₀ :=
  (_root_.Risch.QLog.ldAlpha0_qlog T' b0 hreg α hα α₀ h)

example : type_of% @ldAlpha0_qlog = type_of% @_root_.Risch.QLog.ldAlpha0_qlog := rfl
#same_binders ldAlpha0_qlog _root_.Risch.QLog.ldAlpha0_qlog

end Local

-- K1-L7 ppR1_qlog: text of Appendix H
theorem ppR1_qlog {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] (η₀ : K)
    (hη : IsQLogForm η₀) {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)
    (hb : ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree) :
    IsQLogForm (ppR1 η₀ f g) :=
  (_root_.Risch.QLog.ppR1_qlog η₀ hη f g hreg hf hb)

example : type_of% @ppR1_qlog = type_of% @_root_.Risch.QLog.ppR1_qlog := rfl
#same_binders ppR1_qlog _root_.Risch.QLog.ppR1_qlog

-- K3-LD qlog_log_descent: text of drafts/k3/K3descent.lean (branch k3-exp-sites, b750c9f; signed off
-- 2026-11-09, ADR 0007 K3)
theorem qlog_log_descent {n : ℕ} (T : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (β : Lvl n)
    (h : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.log u0 hu0)).D⟩
      IsQLogForm (Lvl.up β)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    IsQLogForm β :=
  (_root_.Risch.QLog.qlog_log_descent T u0 hu0 hreg β h)

example : type_of% @qlog_log_descent = type_of% @_root_.Risch.QLog.qlog_log_descent := rfl
#same_binders qlog_log_descent _root_.Risch.QLog.qlog_log_descent

section Run

variable (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
  (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs)

include hreg h

-- K1-S1 runUW_qlog_specialDenom: text of Appendix H
theorem runUW_qlog_specialDenom : ∀ q ∈ qs, q.site = .specialDenom → q.QLog :=
  (_root_.Risch.QLog.runUW_qlog_specialDenom orc T hreg f qs h)

example : type_of% @runUW_qlog_specialDenom = type_of% @_root_.Risch.QLog.runUW_qlog_specialDenom := rfl
#same_binders runUW_qlog_specialDenom _root_.Risch.QLog.runUW_qlog_specialDenom

-- K1-S2 runUW_qlog_degreeBound: text of Appendix H
theorem runUW_qlog_degreeBound : ∀ q ∈ qs, q.site = .degreeBound → q.QLog :=
  (_root_.Risch.QLog.runUW_qlog_degreeBound orc T hreg f qs h)

example : type_of% @runUW_qlog_degreeBound = type_of% @_root_.Risch.QLog.runUW_qlog_degreeBound := rfl
#same_binders runUW_qlog_degreeBound _root_.Risch.QLog.runUW_qlog_degreeBound

-- K1-S3 runUW_qlog_cancel: text of Appendix H
theorem runUW_qlog_cancel : ∀ q ∈ qs, q.site = .cancel → q.QLog :=
  (_root_.Risch.QLog.runUW_qlog_cancel orc T hreg f qs h)

example : type_of% @runUW_qlog_cancel = type_of% @_root_.Risch.QLog.runUW_qlog_cancel := rfl
#same_binders runUW_qlog_cancel _root_.Risch.QLog.runUW_qlog_cancel

-- K1-S4 runUW_qlog_pSpecialDenom: text of Appendix H
theorem runUW_qlog_pSpecialDenom : ∀ q ∈ qs, q.site = .pSpecialDenom → q.QLog :=
  (_root_.Risch.QLog.runUW_qlog_pSpecialDenom orc T hreg f qs h)

example : type_of% @runUW_qlog_pSpecialDenom = type_of% @_root_.Risch.QLog.runUW_qlog_pSpecialDenom := rfl
#same_binders runUW_qlog_pSpecialDenom _root_.Risch.QLog.runUW_qlog_pSpecialDenom

-- K1-S5 runUW_qlog_pDegreeBound: text of Appendix H
theorem runUW_qlog_pDegreeBound : ∀ q ∈ qs, q.site = .pDegreeBound → q.QLog :=
  (_root_.Risch.QLog.runUW_qlog_pDegreeBound orc T hreg f qs h)

example : type_of% @runUW_qlog_pDegreeBound = type_of% @_root_.Risch.QLog.runUW_qlog_pDegreeBound := rfl
#same_binders runUW_qlog_pDegreeBound _root_.Risch.QLog.runUW_qlog_pDegreeBound

-- K1-S6 runUW_qlog_logDeriv: text of Appendix H
theorem runUW_qlog_logDeriv : ∀ q ∈ qs, q.site = .logDeriv → q.QLog :=
  (_root_.Risch.QLog.runUW_qlog_logDeriv orc T hreg f qs h)

example : type_of% @runUW_qlog_logDeriv = type_of% @_root_.Risch.QLog.runUW_qlog_logDeriv := rfl
#same_binders runUW_qlog_logDeriv _root_.Risch.QLog.runUW_qlog_logDeriv

-- K1-S runUW_qlog: text of Appendix H
theorem runUW_qlog : ∀ q ∈ qs, q.QLog :=
  (_root_.Risch.QLog.runUW_qlog orc T hreg f qs h)

example : type_of% @runUW_qlog = type_of% @_root_.Risch.QLog.runUW_qlog := rfl
#same_binders runUW_qlog _root_.Risch.QLog.runUW_qlog

end Run

-- K1 helper isRegularTower_prefix: text of Appendix I (= Appendix H; signed off 2026-11-10)
theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (j : ℕ)
    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) :=
  (_root_.Risch.QLog.isRegularTower_prefix T hreg j hj)

example : type_of% @isRegularTower_prefix = type_of% @_root_.Risch.QLog.isRegularTower_prefix := rfl
#same_binders isRegularTower_prefix _root_.Risch.QLog.isRegularTower_prefix

-- K1-B, K1-H (restated on option 2; texts of Appendix I, signed off 2026-11-10) and K1-B2's stage
-- statements (Appendix J, signed off 2026-11-10)
section K1B

open Polynomial
open IsDedekindDomain WithZero

-- K1 restQ_sqfreeQ_of_rational_roots: text of Appendix I
theorem restQ_sqfreeQ_of_rational_roots (R : Poly ℚ) (hR : CPolynomial.toPoly R ≠ 0)
    (hrat : ∀ c ∈ ((CPolynomial.toPoly R).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots,
      ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = c) :
    (restQ (sqfreeQ R)).natDegree = 0 :=
  (_root_.Risch.QLog.restQ_sqfreeQ_of_rational_roots R hR hrat)

example : type_of% @restQ_sqfreeQ_of_rational_roots = type_of% @_root_.Risch.QLog.restQ_sqfreeQ_of_rational_roots := rfl
#same_binders restQ_sqfreeQ_of_rational_roots _root_.Risch.QLog.restQ_sqfreeQ_of_rational_roots

-- K1 b1Core_ne_undecided: text of Appendix I
theorem b1Core_ne_undecided {j : ℕ} (T : Tower j) (η α : Lvl j)
    (cη : TowerIntegralCert T η) (hcη : checkTowerIntegral T η cη = true) (hrη : cη.roots = [])
    (iα : IntOut T α)
    (hα : iα = .no ∨ ∃ cα, iα = .int cα ∧ checkTowerIntegral T α cα = true ∧ cα.roots = []) :
    b1Core T η α (.int cη) iα ≠ .undecided :=
  (_root_.Risch.QLog.b1Core_ne_undecided T η α cη hcη hrη iα hα)

example : type_of% @b1Core_ne_undecided = type_of% @_root_.Risch.QLog.b1Core_ne_undecided := rfl
#same_binders b1Core_ne_undecided _root_.Risch.QLog.b1Core_ne_undecided

-- K1 integrateWith_qlog: text of Appendix I
theorem integrateWith_qlog (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ}
    (T : Tower j) (hreg : IsRegularTower T)
    (hdec : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b α' : Lvl i),
      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') → orc T' (T'.D b) α' ≠ .undecided)
    (α : Lvl j) (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    ∃ c, integrateWith orc T α = .int c ∧ c.roots = [] :=
  (_root_.Risch.QLog.integrateWith_qlog orc hc T hreg hdec α hα)

example : type_of% @integrateWith_qlog = type_of% @_root_.Risch.QLog.integrateWith_qlog := rfl
#same_binders integrateWith_qlog _root_.Risch.QLog.integrateWith_qlog

-- K1 b1At_qlog: text of Appendix I
theorem b1At_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)
    (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    b1At j T (T.D b) α ≠ .undecided :=
  (_root_.Risch.QLog.b1At_qlog T hreg b α hα)

example : type_of% @b1At_qlog = type_of% @_root_.Risch.QLog.b1At_qlog := rfl
#same_binders b1At_qlog _root_.Risch.QLog.b1At_qlog

-- K1 risch_ne_unknown: text of Appendix I
theorem risch_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r :=
  (_root_.Risch.QLog.risch_ne_unknown T f r)

example : type_of% @risch_ne_unknown = type_of% @_root_.Risch.QLog.risch_ne_unknown := rfl
#same_binders risch_ne_unknown _root_.Risch.QLog.risch_ne_unknown

section Residue
variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

-- B2 exists_rat_residue: text of Appendix J
theorem exists_rat_residue [CharZero k] {p : k[X]} (hp : Irreducible p) (η a d p₀ : k[X])
    (h : RatFunc k)
    (hf : letI : Differential (RatFunc k) := ⟨Δ η⟩; IsQLogForm (ι p₀ + ι a / ι d + h))
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : valuationAt hp h ≤ 1) :
    ∃ q : ℚ, p ∣ a - C (q : k) * (𝒟 η) d :=
  (_root_.Risch.QLog.exists_rat_residue hp η a d p₀ h hf hn hpd hsq hh)

example : type_of% @exists_rat_residue.{u} = type_of% @_root_.Risch.QLog.exists_rat_residue.{u} := rfl
#same_binders exists_rat_residue _root_.Risch.QLog.exists_rat_residue

-- B2 monoRTResultant_monic_rat: text of Appendix J
theorem monoRTResultant_monic_rat [CharZero k] {K' : Type*} [Field K'] [Algebra k K']
    {η a d : k[X]} (hd : IsNormalPoly η d) (hs : (d.map (algebraMap k K')).Splits)
    (hc : ∀ β ∈ (d.map (algebraMap k K')).roots, ∃ q : ℚ,
      aeval β a = (q : K') * aeval β ((𝒟 η) d)) :
    ∃ rs : List ℚ, C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      (rs.map fun q : ℚ => (X - C ((q : ℚ) : k) : k[X])).prod :=
  (_root_.Risch.QLog.monoRTResultant_monic_rat hd hs hc)

example : type_of% @monoRTResultant_monic_rat.{u, v} = type_of% @_root_.Risch.QLog.monoRTResultant_monic_rat.{u, v} := rfl
#same_binders monoRTResultant_monic_rat _root_.Risch.QLog.monoRTResultant_monic_rat

end Residue

section Stages
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

-- B2 logStage_ok_roots_nil: text of Appendix J
theorem logStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs roots p) : roots = [] :=
  (_root_.Risch.QLog.logStage_ok_roots_nil hL η₀ f hf h)

example : type_of% @logStage_ok_roots_nil = type_of% @_root_.Risch.QLog.logStage_ok_roots_nil := rfl
#same_binders logStage_ok_roots_nil _root_.Risch.QLog.logStage_ok_roots_nil

-- B2 expLogStage_ok_roots_nil: text of Appendix J
theorem expLogStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {s : Finset ℤ}
    {a : ℤ → K} (h : expLogStage η₀ (fun R => [R]) f = .ok v₀ logs roots s a) : roots = [] :=
  (_root_.Risch.QLog.expLogStage_ok_roots_nil hL η₀ f hf h)

example : type_of% @expLogStage_ok_roots_nil = type_of% @_root_.Risch.QLog.expLogStage_ok_roots_nil := rfl
#same_binders expLogStage_ok_roots_nil _root_.Risch.QLog.expLogStage_ok_roots_nil

-- B2 logStage_ok_qlog: text of Appendix J
theorem logStage_ok_qlog (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs [] p) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    IsQLogForm (Frac.mk (RatFn.ofPoly p)) :=
  (_root_.Risch.QLog.logStage_ok_qlog η₀ f hf h)

example : type_of% @logStage_ok_qlog = type_of% @_root_.Risch.QLog.logStage_ok_qlog := rfl
#same_binders logStage_ok_qlog _root_.Risch.QLog.logStage_ok_qlog

-- B2 expLogStage_ok_qlog: text of Appendix J
theorem expLogStage_ok_qlog (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ (fun R => [R]) f = .ok v₀ logs [] s a) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i) :=
  (_root_.Risch.QLog.expLogStage_ok_qlog η₀ f hf h)

example : type_of% @expLogStage_ok_qlog = type_of% @_root_.Risch.QLog.expLogStage_ok_qlog := rfl
#same_binders expLogStage_ok_qlog _root_.Risch.QLog.expLogStage_ok_qlog

-- B2 qlog_ippNextX: text of Appendix J
omit [ToRat K] [FastResultant K] in
theorem qlog_ippNextX (η₀ : K) (p : Poly K) (b c : K)
    (hp : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm (Frac.mk (RatFn.ofPoly p))) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    IsQLogForm (Frac.mk (RatFn.ofPoly (ippNextX η₀ p b c))) :=
  (_root_.Risch.QLog.qlog_ippNextX η₀ p b c hp)

example : type_of% @qlog_ippNextX = type_of% @_root_.Risch.QLog.qlog_ippNextX := rfl
#same_binders qlog_ippNextX _root_.Risch.QLog.qlog_ippNextX

end Stages

-- B2-D qlog_laurent_coeff0: text of Appendix J
theorem qlog_laurent_coeff0 {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (η₀ : K) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → K)
    (h : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i)) :
    IsQLogForm (a 0) :=
  (_root_.Risch.QLog.qlog_laurent_coeff0 η₀ hη s a h)

example : type_of% @qlog_laurent_coeff0 = type_of% @_root_.Risch.QLog.qlog_laurent_coeff0 := rfl
#same_binders qlog_laurent_coeff0 _root_.Risch.QLog.qlog_laurent_coeff0

end K1B


end K1

/-! ## The headlines (H-B1–H-B13) and the helpers, on `risch` (stages P2, P3)

The signed-off texts name `rischN`, the switch (D7). Since the switch (stage P3) the library's
`risch` is that definition (`def risch … := rischW T f`, `Risch/Structure/Switch.lean`), so the
copies read `risch` for `rischN` and are proved by the library's `risch_*` lemmas. (In stage P2,
before the switch, they went through a test-local copy of D7 and the `rischW_*` lemmas; the local
copy was removed at the switch, as the lead required.) H-B1–H-B8 and H-B10–H-B13 are copied from
draft v1 (unchanged in v2, v3); H-B9 and the two helpers from v3. -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- risch_sound (library: `Risch.risch_sound`): text of draft v1 (unchanged in v2, v3)
theorem risch_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (risch T f).Holds ρ :=
  (_root_.Risch.risch_sound T f ρ)

example : type_of% @risch_sound.{u} = type_of% @_root_.Risch.risch_sound.{u} := rfl
#same_binders risch_sound _root_.Risch.risch_sound

-- risch_ne_internal (library: `Risch.risch_ne_internal`): text of draft v1 (unchanged in v2, v3)
theorem risch_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    risch T f ≠ .unknown .notYetImplemented ∧ risch T f ≠ .unknown .internalError :=
  (_root_.Risch.risch_ne_internal T f)

example : type_of% @risch_ne_internal = type_of% @_root_.Risch.risch_ne_internal := rfl
#same_binders risch_ne_internal _root_.Risch.risch_ne_internal

-- risch_unknown_sound (library: `Risch.risch_unknown_sound`): text of draft v1 (unchanged in v2, v3)
theorem risch_unknown_sound {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  (_root_.Risch.risch_unknown_sound T f qs hne h hno ρ)

example : type_of% @risch_unknown_sound.{u} = type_of% @_root_.Risch.risch_unknown_sound.{u} := rfl
#same_binders risch_unknown_sound _root_.Risch.risch_unknown_sound

-- risch_ne_unknown_of_logTower (library: `Risch.risch_ne_unknown_of_logTower`): text of draft v1 (unchanged in v2, v3)
theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r :=
  (_root_.Risch.risch_ne_unknown_of_logTower T hT f r)

example : type_of% @risch_ne_unknown_of_logTower = type_of% @_root_.Risch.risch_ne_unknown_of_logTower := rfl
#same_binders risch_ne_unknown_of_logTower _root_.Risch.risch_ne_unknown_of_logTower

-- risch_correct_logTower (library: `Risch.risch_correct_logTower`): text of draft v1 (unchanged in v2, v3)
theorem risch_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  (_root_.Risch.risch_correct_logTower T hT hreg f C)

example : type_of% @risch_correct_logTower.{u} = type_of% @_root_.Risch.risch_correct_logTower.{u} := rfl
#same_binders risch_correct_logTower _root_.Risch.risch_correct_logTower

-- risch_correct (library: `Risch.risch_correct`): text of draft v1 (unchanged in v2, v3)
theorem risch_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  (_root_.Risch.risch_correct T hreg f C)

example : type_of% @risch_correct.{u} = type_of% @_root_.Risch.risch_correct.{u} := rfl
#same_binders risch_correct _root_.Risch.risch_correct

-- risch_correct_of_check (library: `Risch.risch_correct_of_check`): text of draft v1 (unchanged in v2, v3)
theorem risch_correct_of_check {n : ℕ} (T : Tower n) (hc : checkTower T = .regular) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  (_root_.Risch.risch_correct_of_check T hc f C)

example : type_of% @risch_correct_of_check.{u} = type_of% @_root_.Risch.risch_correct_of_check.{u} := rfl
#same_binders risch_correct_of_check _root_.Risch.risch_correct_of_check

-- risch_correct_logTower_of_check (library: `Risch.risch_correct_logTower_of_check`): text of draft v1 (unchanged in v2, v3)
theorem risch_correct_logTower_of_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hc : checkTower T = .regular) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  (_root_.Risch.risch_correct_logTower_of_check T hT hc f C)

example : type_of% @risch_correct_logTower_of_check.{u} = type_of% @_root_.Risch.risch_correct_logTower_of_check.{u} := rfl
#same_binders risch_correct_logTower_of_check _root_.Risch.risch_correct_logTower_of_check

-- risch_unknown_iff (library: `Risch.Exp.risch_unknown_iff`): text of draft v1 (unchanged in v2, v3)
theorem risch_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : risch T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  (_root_.Risch.Exp.risch_unknown_iff T f qs hne _h ρ)

example : type_of% @risch_unknown_iff.{u} = type_of% @_root_.Risch.Exp.risch_unknown_iff.{u} := rfl
#same_binders risch_unknown_iff _root_.Risch.Exp.risch_unknown_iff

-- risch_unknown_local_imp (library: `Risch.Exp.risch_unknown_local_imp`): text of draft v1 (unchanged in v2, v3)
theorem risch_unknown_local_imp {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good :=
  (_root_.Risch.Exp.risch_unknown_local_imp T hT f qs hne h ρ)

example : type_of% @risch_unknown_local_imp.{u} = type_of% @_root_.Risch.Exp.risch_unknown_local_imp.{u} := rfl
#same_binders risch_unknown_local_imp _root_.Risch.Exp.risch_unknown_local_imp

-- risch_unknown_local_iff (library: `Risch.Exp.risch_unknown_local_iff`): text of draft v1 (unchanged in v2, v3)
theorem risch_unknown_local_iff {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  (_root_.Risch.Exp.risch_unknown_local_iff T hT f q hne h hs htop ρ)

example : type_of% @risch_unknown_local_iff.{u} = type_of% @_root_.Risch.Exp.risch_unknown_local_iff.{u} := rfl
#same_binders risch_unknown_local_iff _root_.Risch.Exp.risch_unknown_local_iff

-- risch_eq_rischB (library: `Risch.risch_eq_rischB`): text of draft v1 (unchanged in v2, v3)
theorem risch_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch T f = rischB T f :=
  (_root_.Risch.risch_eq_rischB T hreg f)

example : type_of% @risch_eq_rischB = type_of% @_root_.Risch.risch_eq_rischB := rfl
#same_binders risch_eq_rischB _root_.Risch.risch_eq_rischB

-- risch_unknown_runUW (library: `Risch.Exp.risch_unknown_runUW`): text of draft v3
theorem risch_unknown_runUW {n : ℕ} {T : Tower n} {f : Lvl n} {qs : List (PLDQ T)} {hne : qs ≠ []}
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    IsRegularTower T ∧ runUW combFam T f = .undecided qs :=
  (_root_.Risch.Exp.risch_unknown_runUW h)

example : type_of% @risch_unknown_runUW = type_of% @_root_.Risch.Exp.risch_unknown_runUW := rfl
#same_binders risch_unknown_runUW _root_.Risch.Exp.risch_unknown_runUW

-- isRegularTower_of_risch_unknown (library: `Risch.Exp.isRegularTower_of_risch_unknown`): text of draft v3
theorem isRegularTower_of_risch_unknown {n : ℕ} {T : Tower n} {f : Lvl n} {r : UnknownReason T}
    (h : risch T f = .unknown r) : IsRegularTower T :=
  (_root_.Risch.Exp.isRegularTower_of_risch_unknown h)

example : type_of% @isRegularTower_of_risch_unknown = type_of% @_root_.Risch.Exp.isRegularTower_of_risch_unknown := rfl
#same_binders isRegularTower_of_risch_unknown _root_.Risch.Exp.isRegularTower_of_risch_unknown

-- risch_cited_undecided (library: `Risch.Exp.risch_cited_undecided`): text of draft v3
theorem risch_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧
      b1At q.j (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=
  (_root_.Risch.Exp.risch_cited_undecided T f qs hne h)

example : type_of% @risch_cited_undecided = type_of% @_root_.Risch.Exp.risch_cited_undecided := rfl
#same_binders risch_cited_undecided _root_.Risch.Exp.risch_cited_undecided

end Risch.Test.Adr7Statements

/-! ## CC_9_3_1 (signed off 2026-11-10; CC-1's `hγc` dropped, signed off 2026-11-10)

Texts of `~/scratch/cc931/Statements.lean` as signed off (branch `cc931-spike`), each proved by the
library lemma of the same name in `Risch/Structure/CC/`. `below` (a signed-off abbreviation) is
checked by `rfl` against its signed-off body. -/

namespace Risch.Test.Adr7StatementsCC

section CC931

open Polynomial
open Risch.CC (below)

universe v

section Step

variable {K : Type*} [Field K] [Differential K] [CharZero K]

-- CC-1 (log): text of the signed-off draft, `hγc` dropped
theorem cc_step_log {a : K} (hnc : ModelNoNewConstants (C a)) {s : ℕ} (γ : Fin s → K)
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc K)
    (hU : ∀ k, U k ≠ 0) (v : RatFunc K)
    (h : monomialDerivation (algebraMap K[X] (RatFunc K) (C a)) v =
      ∑ k, algebraMap K (RatFunc K) (γ k) *
        (monomialDerivation (algebraMap K[X] (RatFunc K) (C a)) (U k) / U k)) :
    ∃ (lam : Fin s → K) (c₁ v₀ : K),
      (∀ k, lam k ≠ 0 ∧ U k = algebraMap K (RatFunc K) (lam k)) ∧ c₁′ = 0 ∧
      v = algebraMap K (RatFunc K) c₁ * RatFunc.X + algebraMap K (RatFunc K) v₀ ∧
      v₀′ + c₁ * a = ∑ k, γ k * Differential.logDeriv (lam k) :=
  (_root_.Risch.CC.cc_step_log hnc γ hγ U hU v h)

example : type_of% @cc_step_log.{u} = type_of% @_root_.Risch.CC.cc_step_log.{u} := rfl
#same_binders cc_step_log _root_.Risch.CC.cc_step_log

-- CC-1 (exp): text of the signed-off draft, `hγc` dropped
theorem cc_step_exp {β : K} (hnc : ModelNoNewConstants (C β * X)) {s : ℕ} (γ : Fin s → K)
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc K)
    (hU : ∀ k, U k ≠ 0) (v : RatFunc K)
    (h : monomialDerivation (algebraMap K[X] (RatFunc K) (C β * X)) v =
      ∑ k, algebraMap K (RatFunc K) (γ k) *
        (monomialDerivation (algebraMap K[X] (RatFunc K) (C β * X)) (U k) / U k)) :
    ∃ (lam : Fin s → K) (m : Fin s → ℤ) (v₀ : K),
      (∀ k, lam k ≠ 0 ∧ U k = algebraMap K (RatFunc K) (lam k) * RatFunc.X ^ m k) ∧
      v = algebraMap K (RatFunc K) v₀ ∧
      v₀′ = ∑ k, γ k * Differential.logDeriv (lam k) + (∑ k, γ k * (m k : K)) * β :=
  (_root_.Risch.CC.cc_step_exp hnc γ hγ U hU v h)

example : type_of% @cc_step_exp.{u} = type_of% @_root_.Risch.CC.cc_step_exp.{u} := rfl
#same_binders cc_step_exp _root_.Risch.CC.cc_step_exp

end Step

-- CC-B: text of the signed-off draft
theorem cc_base {F : Type*} [Field F] [CharZero F] {s : ℕ} (γ : Fin s → F)
    (hγ : LinearIndependent ℚ γ) (U : Fin s → RatFunc F) (hU : ∀ k, U k ≠ 0) (v : RatFunc F)
    (h : letI : Differential F := ⟨0⟩
      monomialDerivation (algebraMap F[X] (RatFunc F) (Polynomial.C 1)) v =
        ∑ k, algebraMap F (RatFunc F) (γ k) *
          (monomialDerivation (algebraMap F[X] (RatFunc F) (Polynomial.C 1)) (U k) / U k)) :
    (∀ k, ∃ c : F, c ≠ 0 ∧ U k = algebraMap F (RatFunc F) c) ∧
      ∃ c : F, v = algebraMap F (RatFunc F) c :=
  (_root_.Risch.CC.cc_base γ hγ U hU v h)

example : type_of% @cc_base.{u} = type_of% @_root_.Risch.CC.cc_base.{u} := rfl
#same_binders cc_base _root_.Risch.CC.cc_base

-- CC's `below` (library: `Risch.CC.below`): its signed-off body
example {C L : Type*} [Field C] [Field L] [Algebra C L] {n : ℕ} (x : L) (θ : Fin n → L)
    (i : Fin n) : below (C := C) x θ i = IntermediateField.adjoin C (insert x (θ '' {j | j < i})) :=
  rfl

-- CC: text of the signed-off draft
theorem cc_tower {C L : Type*} [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range)
    {n : ℕ} (x : L) (hx : x′ = 1) (hxtr : Transcendental C x)
    (θ a : Fin n → L) (exp : Fin n → Bool)
    (ha : ∀ i, a i ∈ below (C := C) x θ i)
    (hstep : ∀ i, if exp i then θ i ≠ 0 ∧ (θ i)′ = (a i)′ * θ i
      else a i ≠ 0 ∧ (θ i)′ = Differential.logDeriv (a i))
    (htr : ∀ i, Transcendental (below (C := C) x θ i) (θ i))
    (hgen : IntermediateField.adjoin C (insert x (Set.range θ)) = ⊤)
    {s : ℕ} (γ : Fin s → C) (hγ : LinearIndependent ℚ γ) (U : Fin s → L) (hU : ∀ k, U k ≠ 0)
    (v : L) (hv : v′ = ∑ k, algebraMap C L (γ k) * Differential.logDeriv (U k)) :
    ∃ (r : Fin s → Fin n → ℚ) (c : C),
      (∀ k, Differential.logDeriv (U k) =
        ∑ i, ((r k i : ℚ) : L) * (if exp i then (a i)′ else Differential.logDeriv (a i))) ∧
      v = ∑ k, algebraMap C L (γ k) *
          ∑ i, ((r k i : ℚ) : L) * (if exp i then a i else θ i) + algebraMap C L c :=
  (_root_.Risch.CC.cc_tower hconst hC x hx hxtr θ a exp ha hstep htr hgen γ hγ U hU v hv)

example : type_of% @cc_tower.{u, v} = type_of% @_root_.Risch.CC.cc_tower.{u, v} := rfl
#same_binders cc_tower _root_.Risch.CC.cc_tower

end CC931

end Risch.Test.Adr7StatementsCC
