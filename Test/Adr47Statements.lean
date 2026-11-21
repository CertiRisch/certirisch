import Risch.FF.Span

/-!
# ADR 0047's signed-off statements and definitions, machine-checked against the repository

ADR 0047 (the flat multivariate field `FQ k`; signed off by the lead 2026-11-21 as draft v2,
Appendix A). Each theorem copy is the signed-off text (P-S1–P-S7, F-S0–F-S5, with the named
obligations of review L-2: `toFrac_wd`, `widthR_resp`/`frameR_resp` as the lifts' obligations,
`frame_lin'`, `frame_inj'`), proved by the repository theorem of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0044's check). The
definitions are pinned by copies of their bodies equal to the repository's (`rfl`), the recursive
ones by their defining equations, the inductive and structure types by their constructors' types,
and the instances by their values. The untrusted simplifier's arithmetic (P-D8: `lvl`, `terms`,
`deg`, `lc`, `monoMul`, `sub`, `divExact`, `prem`, `content`, `gcd`, `prs`, `fuel`) is not signed
off and not pinned: every use of its output is checked (`accept`, `checkCandidate`, pinned here).
If a repository statement or definition drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr47_statements.py`. Docstrings are not compared.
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

universe u

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option warn.classDefReducibility false

/-! ## Theorems -/

namespace Adr47Check.SP
open Risch.FF Risch.FF.SP MvPolynomial

-- den_isZero: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_isZero {x : SP} (h : x.isZero = true) : den x = 0 := by
  first | exact _root_.Risch.FF.SP.den_isZero | (apply _root_.Risch.FF.SP.den_isZero <;> assumption)
example : type_of% @Adr47Check.SP.den_isZero = type_of% @_root_.Risch.FF.SP.den_isZero := rfl
#same_binders Adr47Check.SP.den_isZero _root_.Risch.FF.SP.den_isZero

-- denT_filter: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_filter (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (ts.filter fun t => !t.2.isZero) = den.denT v ts := by
  first | exact _root_.Risch.FF.SP.denT_filter | (apply _root_.Risch.FF.SP.denT_filter <;> assumption)
example : type_of% @Adr47Check.SP.denT_filter = type_of% @_root_.Risch.FF.SP.denT_filter := rfl
#same_binders Adr47Check.SP.denT_filter _root_.Risch.FF.SP.denT_filter

-- den_mkP: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_mkP (v : ℕ) (ts : List (ℕ × SP)) : den (mkP v ts) = den.denT v ts := by
  first | exact _root_.Risch.FF.SP.den_mkP | (apply _root_.Risch.FF.SP.den_mkP <;> assumption)
example : type_of% @Adr47Check.SP.den_mkP = type_of% @_root_.Risch.FF.SP.den_mkP := rfl
#same_binders Adr47Check.SP.den_mkP _root_.Risch.FF.SP.den_mkP

-- den_neg: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_neg : ∀ x : SP, den (neg x) = - den x := by
  first | exact _root_.Risch.FF.SP.den_neg | (apply _root_.Risch.FF.SP.den_neg <;> assumption)
example : type_of% @Adr47Check.SP.den_neg = type_of% @_root_.Risch.FF.SP.den_neg := rfl
#same_binders Adr47Check.SP.den_neg _root_.Risch.FF.SP.den_neg

-- denT_negT: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_negT (v : ℕ) : ∀ ts : List (ℕ × SP), den.denT v (negT ts) = - den.denT v ts := by
  first | exact _root_.Risch.FF.SP.denT_negT | (apply _root_.Risch.FF.SP.denT_negT <;> assumption)
example : type_of% @Adr47Check.SP.denT_negT = type_of% @_root_.Risch.FF.SP.denT_negT := rfl
#same_binders Adr47Check.SP.denT_negT _root_.Risch.FF.SP.denT_negT

-- den_scale: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_scale (k : ℤ) : ∀ x : SP, den (scale k x) = C k * den x := by
  first | exact _root_.Risch.FF.SP.den_scale | (apply _root_.Risch.FF.SP.den_scale <;> assumption)
example : type_of% @Adr47Check.SP.den_scale = type_of% @_root_.Risch.FF.SP.den_scale := rfl
#same_binders Adr47Check.SP.den_scale _root_.Risch.FF.SP.den_scale

-- denT_scaleT: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_scaleT (k : ℤ) (v : ℕ) : ∀ ts : List (ℕ × SP),
    den.denT v (scaleT k ts) = C k * den.denT v ts := by
  first | exact _root_.Risch.FF.SP.denT_scaleT | (apply _root_.Risch.FF.SP.denT_scaleT <;> assumption)
example : type_of% @Adr47Check.SP.denT_scaleT = type_of% @_root_.Risch.FF.SP.denT_scaleT := rfl
#same_binders Adr47Check.SP.denT_scaleT _root_.Risch.FF.SP.denT_scaleT

-- den_add: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_add : ∀ x y : SP, den (add x y) = den x + den y := by
  first | exact _root_.Risch.FF.SP.den_add | (apply _root_.Risch.FF.SP.den_add <;> assumption)
example : type_of% @Adr47Check.SP.den_add = type_of% @_root_.Risch.FF.SP.den_add := rfl
#same_binders Adr47Check.SP.den_add _root_.Risch.FF.SP.den_add

-- denT_add0: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_add0 (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (add0 ts y) = den.denT v ts + den y := by
  first | exact _root_.Risch.FF.SP.denT_add0 | (apply _root_.Risch.FF.SP.denT_add0 <;> assumption)
example : type_of% @Adr47Check.SP.denT_add0 = type_of% @_root_.Risch.FF.SP.denT_add0 := rfl
#same_binders Adr47Check.SP.denT_add0 _root_.Risch.FF.SP.denT_add0

-- denT_addT: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_addT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (addT ts us) = den.denT v ts + den.denT v us := by
  first | exact _root_.Risch.FF.SP.denT_addT | (apply _root_.Risch.FF.SP.denT_addT <;> assumption)
example : type_of% @Adr47Check.SP.denT_addT = type_of% @_root_.Risch.FF.SP.denT_addT := rfl
#same_binders Adr47Check.SP.denT_addT _root_.Risch.FF.SP.denT_addT

-- den_mul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_mul : ∀ x y : SP, den (mul x y) = den x * den y := by
  first | exact _root_.Risch.FF.SP.den_mul | (apply _root_.Risch.FF.SP.den_mul <;> assumption)
example : type_of% @Adr47Check.SP.den_mul = type_of% @_root_.Risch.FF.SP.den_mul := rfl
#same_binders Adr47Check.SP.den_mul _root_.Risch.FF.SP.den_mul

-- denT_mulL: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_mulL (v : ℕ) : ∀ (ts : List (ℕ × SP)) (y : SP),
    den.denT v (mulL ts y) = den.denT v ts * den y := by
  first | exact _root_.Risch.FF.SP.denT_mulL | (apply _root_.Risch.FF.SP.denT_mulL <;> assumption)
example : type_of% @Adr47Check.SP.denT_mulL = type_of% @_root_.Risch.FF.SP.denT_mulL := rfl
#same_binders Adr47Check.SP.denT_mulL _root_.Risch.FF.SP.denT_mulL

-- denT_mulTT: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_mulTT (v : ℕ) : ∀ ts us : List (ℕ × SP),
    den.denT v (mulTT ts us) = den.denT v ts * den.denT v us := by
  first | exact _root_.Risch.FF.SP.denT_mulTT | (apply _root_.Risch.FF.SP.denT_mulTT <;> assumption)
example : type_of% @Adr47Check.SP.denT_mulTT = type_of% @_root_.Risch.FF.SP.denT_mulTT := rfl
#same_binders Adr47Check.SP.denT_mulTT _root_.Risch.FF.SP.denT_mulTT

-- denT_mulTerm: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem denT_mulTerm (v d : ℕ) (a : SP) : ∀ us : List (ℕ × SP),
    den.denT v (mulTerm d a us) = X v ^ d * den a * den.denT v us := by
  first | exact _root_.Risch.FF.SP.denT_mulTerm | (apply _root_.Risch.FF.SP.denT_mulTerm <;> assumption)
example : type_of% @Adr47Check.SP.denT_mulTerm = type_of% @_root_.Risch.FF.SP.denT_mulTerm := rfl
#same_binders Adr47Check.SP.denT_mulTerm _root_.Risch.FF.SP.denT_mulTerm

-- wf_add: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem wf_add {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (add x y) ∧ varsBelow b (add x y) := by
  first | exact _root_.Risch.FF.SP.wf_add | (apply _root_.Risch.FF.SP.wf_add <;> assumption)
example : type_of% @Adr47Check.SP.wf_add = type_of% @_root_.Risch.FF.SP.wf_add := rfl
#same_binders Adr47Check.SP.wf_add _root_.Risch.FF.SP.wf_add

-- wf_mul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem wf_mul {b : ℕ} {x y : SP} (hx : WF x) (hy : WF y) (bx : varsBelow b x) (by' : varsBelow b y) :
    WF (mul x y) ∧ varsBelow b (mul x y) := by
  first | exact _root_.Risch.FF.SP.wf_mul | (apply _root_.Risch.FF.SP.wf_mul <;> assumption)
example : type_of% @Adr47Check.SP.wf_mul = type_of% @_root_.Risch.FF.SP.wf_mul := rfl
#same_binders Adr47Check.SP.wf_mul _root_.Risch.FF.SP.wf_mul

-- wf_neg: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem wf_neg {b : ℕ} {x : SP} (hx : WF x) (bx : varsBelow b x) : WF (neg x) ∧ varsBelow b (neg x) := by
  first | exact _root_.Risch.FF.SP.wf_neg | (apply _root_.Risch.FF.SP.wf_neg <;> assumption)
example : type_of% @Adr47Check.SP.wf_neg = type_of% @_root_.Risch.FF.SP.wf_neg := rfl
#same_binders Adr47Check.SP.wf_neg _root_.Risch.FF.SP.wf_neg

-- bdB_sound: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem bdB_sound {b : ℕ} {x : SP} (h : bdB b x = true) : varsBelow b x := by
  first | exact _root_.Risch.FF.SP.bdB_sound | (apply _root_.Risch.FF.SP.bdB_sound <;> assumption)
example : type_of% @Adr47Check.SP.bdB_sound = type_of% @_root_.Risch.FF.SP.bdB_sound := rfl
#same_binders Adr47Check.SP.bdB_sound _root_.Risch.FF.SP.bdB_sound

-- wfB_sound: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem wfB_sound {x : SP} (h : wfB x = true) : WF x := by
  first | exact _root_.Risch.FF.SP.wfB_sound | (apply _root_.Risch.FF.SP.wfB_sound <;> assumption)
example : type_of% @Adr47Check.SP.wfB_sound = type_of% @_root_.Risch.FF.SP.wfB_sound := rfl
#same_binders Adr47Check.SP.wfB_sound _root_.Risch.FF.SP.wfB_sound

-- den_eq_zero_iff: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem den_eq_zero_iff {x : SP} (hx : WF x) : den x = 0 ↔ x.isZero = true := by
  first | exact _root_.Risch.FF.SP.den_eq_zero_iff | (apply _root_.Risch.FF.SP.den_eq_zero_iff <;> assumption)
example : type_of% @Adr47Check.SP.den_eq_zero_iff = type_of% @_root_.Risch.FF.SP.den_eq_zero_iff := rfl
#same_binders Adr47Check.SP.den_eq_zero_iff _root_.Risch.FF.SP.den_eq_zero_iff

end Adr47Check.SP

namespace Adr47Check.Root
open Risch.FF Risch.FF.SP MvPolynomial

-- FQpair.setoid_iseqv: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem FQpair.setoid_iseqv (k : ℕ) :
    Equivalence (fun x y : FQpair k =>
      denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val) := by
  first | exact _root_.Risch.FF.FQpair.setoid_iseqv | (apply _root_.Risch.FF.FQpair.setoid_iseqv <;> assumption)
example : type_of% @Adr47Check.Root.FQpair.setoid_iseqv = type_of% @_root_.Risch.FF.FQpair.setoid_iseqv := rfl
#same_binders Adr47Check.Root.FQpair.setoid_iseqv _root_.Risch.FF.FQpair.setoid_iseqv

end Adr47Check.Root

namespace Adr47Check.FQpair
open Risch.FF Risch.FF.SP MvPolynomial Risch.FF.FQpair
variable {k : ℕ}

-- relB_iff: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem relB_iff (x y : FQpair k) : relB x y = true ↔ (FQpair.setoid k).r x y := by
  first | exact _root_.Risch.FF.FQpair.relB_iff | (apply _root_.Risch.FF.FQpair.relB_iff <;> assumption)
example : type_of% @Adr47Check.FQpair.relB_iff = type_of% @_root_.Risch.FF.FQpair.relB_iff := rfl
#same_binders Adr47Check.FQpair.relB_iff _root_.Risch.FF.FQpair.relB_iff

-- add_resp: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem add_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (add x y) (add x' y') := by
  first | exact _root_.Risch.FF.FQpair.add_resp | (apply _root_.Risch.FF.FQpair.add_resp <;> assumption)
example : type_of% @Adr47Check.FQpair.add_resp = type_of% @_root_.Risch.FF.FQpair.add_resp := rfl
#same_binders Adr47Check.FQpair.add_resp _root_.Risch.FF.FQpair.add_resp

-- mul_resp: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem mul_resp {x x' y y' : FQpair k} (hx : (FQpair.setoid k).r x x')
    (hy : (FQpair.setoid k).r y y') : (FQpair.setoid k).r (mul x y) (mul x' y') := by
  first | exact _root_.Risch.FF.FQpair.mul_resp | (apply _root_.Risch.FF.FQpair.mul_resp <;> assumption)
example : type_of% @Adr47Check.FQpair.mul_resp = type_of% @_root_.Risch.FF.FQpair.mul_resp := rfl
#same_binders Adr47Check.FQpair.mul_resp _root_.Risch.FF.FQpair.mul_resp

-- neg_resp: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem neg_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (neg x) (neg x') := by
  first | exact _root_.Risch.FF.FQpair.neg_resp | (apply _root_.Risch.FF.FQpair.neg_resp <;> assumption)
example : type_of% @Adr47Check.FQpair.neg_resp = type_of% @_root_.Risch.FF.FQpair.neg_resp := rfl
#same_binders Adr47Check.FQpair.neg_resp _root_.Risch.FF.FQpair.neg_resp

-- inv_resp: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem inv_resp {x x' : FQpair k} (hx : (FQpair.setoid k).r x x') :
    (FQpair.setoid k).r (inv x) (inv x') := by
  first | exact _root_.Risch.FF.FQpair.inv_resp | (apply _root_.Risch.FF.FQpair.inv_resp <;> assumption)
example : type_of% @Adr47Check.FQpair.inv_resp = type_of% @_root_.Risch.FF.FQpair.inv_resp := rfl
#same_binders Adr47Check.FQpair.inv_resp _root_.Risch.FF.FQpair.inv_resp

end Adr47Check.FQpair

namespace Adr47Check.FQ
open Risch.FF Risch.FF.SP MvPolynomial Risch.FF.FQ
variable {k : ℕ}

-- toFrac_wd: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_wd (x y : FQpair k) (h : (FQpair.setoid k).r x y) : toFracR x = toFracR y := by
  first | exact _root_.Risch.FF.FQ.toFrac_wd | (apply _root_.Risch.FF.FQ.toFrac_wd <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_wd = type_of% @_root_.Risch.FF.FQ.toFrac_wd := rfl
#same_binders Adr47Check.FQ.toFrac_wd _root_.Risch.FF.FQ.toFrac_wd

-- toFrac_injective: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_injective : Function.Injective (toFrac (k := k)) := by
  first | exact _root_.Risch.FF.FQ.toFrac_injective | (apply _root_.Risch.FF.FQ.toFrac_injective <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_injective = type_of% @_root_.Risch.FF.FQ.toFrac_injective := rfl
#same_binders Adr47Check.FQ.toFrac_injective _root_.Risch.FF.FQ.toFrac_injective

-- toFrac_zero: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_zero : toFrac (0 : FQ k) = 0 := by
  first | exact _root_.Risch.FF.FQ.toFrac_zero | (apply _root_.Risch.FF.FQ.toFrac_zero <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_zero = type_of% @_root_.Risch.FF.FQ.toFrac_zero := rfl
#same_binders Adr47Check.FQ.toFrac_zero _root_.Risch.FF.FQ.toFrac_zero

-- toFrac_one: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_one : toFrac (1 : FQ k) = 1 := by
  first | exact _root_.Risch.FF.FQ.toFrac_one | (apply _root_.Risch.FF.FQ.toFrac_one <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_one = type_of% @_root_.Risch.FF.FQ.toFrac_one := rfl
#same_binders Adr47Check.FQ.toFrac_one _root_.Risch.FF.FQ.toFrac_one

-- toFrac_add: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_add (x y : FQ k) : toFrac (x + y) = toFrac x + toFrac y := by
  first | exact _root_.Risch.FF.FQ.toFrac_add | (apply _root_.Risch.FF.FQ.toFrac_add <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_add = type_of% @_root_.Risch.FF.FQ.toFrac_add := rfl
#same_binders Adr47Check.FQ.toFrac_add _root_.Risch.FF.FQ.toFrac_add

-- toFrac_mul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_mul (x y : FQ k) : toFrac (x * y) = toFrac x * toFrac y := by
  first | exact _root_.Risch.FF.FQ.toFrac_mul | (apply _root_.Risch.FF.FQ.toFrac_mul <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_mul = type_of% @_root_.Risch.FF.FQ.toFrac_mul := rfl
#same_binders Adr47Check.FQ.toFrac_mul _root_.Risch.FF.FQ.toFrac_mul

-- toFrac_neg: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_neg (x : FQ k) : toFrac (-x) = -toFrac x := by
  first | exact _root_.Risch.FF.FQ.toFrac_neg | (apply _root_.Risch.FF.FQ.toFrac_neg <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_neg = type_of% @_root_.Risch.FF.FQ.toFrac_neg := rfl
#same_binders Adr47Check.FQ.toFrac_neg _root_.Risch.FF.FQ.toFrac_neg

-- toFrac_sub: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_sub (x y : FQ k) : toFrac (x - y) = toFrac x - toFrac y := by
  first | exact _root_.Risch.FF.FQ.toFrac_sub | (apply _root_.Risch.FF.FQ.toFrac_sub <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_sub = type_of% @_root_.Risch.FF.FQ.toFrac_sub := rfl
#same_binders Adr47Check.FQ.toFrac_sub _root_.Risch.FF.FQ.toFrac_sub

-- toFrac_inv: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_inv (x : FQ k) : toFrac x⁻¹ = (toFrac x)⁻¹ := by
  first | exact _root_.Risch.FF.FQ.toFrac_inv | (apply _root_.Risch.FF.FQ.toFrac_inv <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_inv = type_of% @_root_.Risch.FF.FQ.toFrac_inv := rfl
#same_binders Adr47Check.FQ.toFrac_inv _root_.Risch.FF.FQ.toFrac_inv

-- toFrac_div: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_div (x y : FQ k) : toFrac (x / y) = toFrac x / toFrac y := by
  first | exact _root_.Risch.FF.FQ.toFrac_div | (apply _root_.Risch.FF.FQ.toFrac_div <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_div = type_of% @_root_.Risch.FF.FQ.toFrac_div := rfl
#same_binders Adr47Check.FQ.toFrac_div _root_.Risch.FF.FQ.toFrac_div

-- toFrac_nsmul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_nsmul (n : ℕ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by
  first | exact _root_.Risch.FF.FQ.toFrac_nsmul | (apply _root_.Risch.FF.FQ.toFrac_nsmul <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_nsmul = type_of% @_root_.Risch.FF.FQ.toFrac_nsmul := rfl
#same_binders Adr47Check.FQ.toFrac_nsmul _root_.Risch.FF.FQ.toFrac_nsmul

-- toFrac_zsmul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_zsmul (n : ℤ) (x : FQ k) : toFrac (n • x) = n • toFrac x := by
  first | exact _root_.Risch.FF.FQ.toFrac_zsmul | (apply _root_.Risch.FF.FQ.toFrac_zsmul <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_zsmul = type_of% @_root_.Risch.FF.FQ.toFrac_zsmul := rfl
#same_binders Adr47Check.FQ.toFrac_zsmul _root_.Risch.FF.FQ.toFrac_zsmul

-- toFrac_nnqsmul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_nnqsmul (q : ℚ≥0) (x : FQ k) : toFrac (q • x) = q • toFrac x := by
  first | exact _root_.Risch.FF.FQ.toFrac_nnqsmul | (apply _root_.Risch.FF.FQ.toFrac_nnqsmul <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_nnqsmul = type_of% @_root_.Risch.FF.FQ.toFrac_nnqsmul := rfl
#same_binders Adr47Check.FQ.toFrac_nnqsmul _root_.Risch.FF.FQ.toFrac_nnqsmul

-- toFrac_qsmul: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_qsmul (q : ℚ) (x : FQ k) : toFrac (q • x) = q • toFrac x := by
  first | exact _root_.Risch.FF.FQ.toFrac_qsmul | (apply _root_.Risch.FF.FQ.toFrac_qsmul <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_qsmul = type_of% @_root_.Risch.FF.FQ.toFrac_qsmul := rfl
#same_binders Adr47Check.FQ.toFrac_qsmul _root_.Risch.FF.FQ.toFrac_qsmul

-- toFrac_npow: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_npow (x : FQ k) (n : ℕ) : toFrac (x ^ n) = toFrac x ^ n := by
  first | exact _root_.Risch.FF.FQ.toFrac_npow | (apply _root_.Risch.FF.FQ.toFrac_npow <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_npow = type_of% @_root_.Risch.FF.FQ.toFrac_npow := rfl
#same_binders Adr47Check.FQ.toFrac_npow _root_.Risch.FF.FQ.toFrac_npow

-- toFrac_zpow: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_zpow (x : FQ k) (n : ℤ) : toFrac (x ^ n) = toFrac x ^ n := by
  first | exact _root_.Risch.FF.FQ.toFrac_zpow | (apply _root_.Risch.FF.FQ.toFrac_zpow <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_zpow = type_of% @_root_.Risch.FF.FQ.toFrac_zpow := rfl
#same_binders Adr47Check.FQ.toFrac_zpow _root_.Risch.FF.FQ.toFrac_zpow

-- toFrac_natCast: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_natCast (n : ℕ) : toFrac (n : FQ k) = n := by
  first | exact _root_.Risch.FF.FQ.toFrac_natCast | (apply _root_.Risch.FF.FQ.toFrac_natCast <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_natCast = type_of% @_root_.Risch.FF.FQ.toFrac_natCast := rfl
#same_binders Adr47Check.FQ.toFrac_natCast _root_.Risch.FF.FQ.toFrac_natCast

-- toFrac_intCast: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_intCast (n : ℤ) : toFrac (n : FQ k) = n := by
  first | exact _root_.Risch.FF.FQ.toFrac_intCast | (apply _root_.Risch.FF.FQ.toFrac_intCast <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_intCast = type_of% @_root_.Risch.FF.FQ.toFrac_intCast := rfl
#same_binders Adr47Check.FQ.toFrac_intCast _root_.Risch.FF.FQ.toFrac_intCast

-- toFrac_nnratCast: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_nnratCast (q : ℚ≥0) : toFrac (q : FQ k) = q := by
  first | exact _root_.Risch.FF.FQ.toFrac_nnratCast | (apply _root_.Risch.FF.FQ.toFrac_nnratCast <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_nnratCast = type_of% @_root_.Risch.FF.FQ.toFrac_nnratCast := rfl
#same_binders Adr47Check.FQ.toFrac_nnratCast _root_.Risch.FF.FQ.toFrac_nnratCast

-- toFrac_ratCast: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem toFrac_ratCast (q : ℚ) : toFrac (q : FQ k) = q := by
  first | exact _root_.Risch.FF.FQ.toFrac_ratCast | (apply _root_.Risch.FF.FQ.toFrac_ratCast <;> assumption)
example : type_of% @Adr47Check.FQ.toFrac_ratCast = type_of% @_root_.Risch.FF.FQ.toFrac_ratCast := rfl
#same_binders Adr47Check.FQ.toFrac_ratCast _root_.Risch.FF.FQ.toFrac_ratCast

-- charZero: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem charZero : CharZero (FQ k) := by
  first | exact _root_.Risch.FF.FQ.charZero | (apply _root_.Risch.FF.FQ.charZero <;> assumption)
example : type_of% @Adr47Check.FQ.charZero = type_of% @_root_.Risch.FF.FQ.charZero := rfl
#same_binders Adr47Check.FQ.charZero _root_.Risch.FF.FQ.charZero

-- widthR_resp: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem widthR_resp (rs rs' : List (FQpair k)) (h : List.Forall₂ (FQpair.setoid k).r rs rs') :
    widthR rs = widthR rs' := by
  first | exact _root_.Risch.FF.FQ.widthR_resp | (apply _root_.Risch.FF.FQ.widthR_resp <;> assumption)
example : type_of% @Adr47Check.FQ.widthR_resp = type_of% @_root_.Risch.FF.FQ.widthR_resp := rfl
#same_binders Adr47Check.FQ.widthR_resp _root_.Risch.FF.FQ.widthR_resp

-- frameR_resp: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem frameR_resp (rs rs' : List (FQpair k)) (a a' : FQpair k)
    (h : List.Forall₂ (FQpair.setoid k).r rs rs') (ha : (FQpair.setoid k).r a a') :
    frameR rs a = frameR rs' a' := by
  first | exact _root_.Risch.FF.FQ.frameR_resp | (apply _root_.Risch.FF.FQ.frameR_resp <;> assumption)
example : type_of% @Adr47Check.FQ.frameR_resp = type_of% @_root_.Risch.FF.FQ.frameR_resp := rfl
#same_binders Adr47Check.FQ.frameR_resp _root_.Risch.FF.FQ.frameR_resp

-- forall₂_ofFn: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem forall₂_ofFn {n : ℕ} (f g : Fin n → FQpair k) (h : ∀ i, (FQpair.setoid k).r (f i) (g i)) :
    List.Forall₂ (FQpair.setoid k).r (List.ofFn f) (List.ofFn g) := by
  first | exact _root_.Risch.FF.FQ.forall₂_ofFn | (apply _root_.Risch.FF.FQ.forall₂_ofFn <;> assumption)
example : type_of% @Adr47Check.FQ.forall₂_ofFn = type_of% @_root_.Risch.FF.FQ.forall₂_ofFn := rfl
#same_binders Adr47Check.FQ.forall₂_ofFn _root_.Risch.FF.FQ.forall₂_ofFn

-- frame_lin': text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem frame_lin' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = ∑ i, c i • frameF F (F.get i) := by
  first | exact _root_.Risch.FF.FQ.frame_lin' | (apply _root_.Risch.FF.FQ.frame_lin' <;> assumption)
example : type_of% @Adr47Check.FQ.frame_lin' = type_of% @_root_.Risch.FF.FQ.frame_lin' := rfl
#same_binders Adr47Check.FQ.frame_lin' _root_.Risch.FF.FQ.frame_lin'

-- frame_inj': text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem frame_inj' (F : List (FQ k)) (c : Fin F.length → ℚ) :
    frameF F (∑ i, (c i : FQ k) * F.get i) = 0 → ∑ i, (c i : FQ k) * F.get i = 0 := by
  first | exact _root_.Risch.FF.FQ.frame_inj' | (apply _root_.Risch.FF.FQ.frame_inj' <;> assumption)
example : type_of% @Adr47Check.FQ.frame_inj' = type_of% @_root_.Risch.FF.FQ.frame_inj' := rfl
#same_binders Adr47Check.FQ.frame_inj' _root_.Risch.FF.FQ.frame_inj'

end Adr47Check.FQ

namespace Adr47Check.Root2
open Risch.FF Risch.FF.SP MvPolynomial

-- evalFQ_exists: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem evalFQ_exists (k : ℕ) {C : Type*} [Field C] [CharZero C] (γ : Fin (k + 1) → C)
    (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, ∀ i, κ (FQ.fvar k i) = γ i := by
  first | exact _root_.Risch.FF.evalFQ_exists | (apply _root_.Risch.FF.evalFQ_exists <;> assumption)
example : type_of% @Adr47Check.Root2.evalFQ_exists.{u} = type_of% @_root_.Risch.FF.evalFQ_exists.{u} :=
  rfl
#same_binders Adr47Check.Root2.evalFQ_exists _root_.Risch.FF.evalFQ_exists

-- simp_equiv: text of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
theorem simp_equiv {k : ℕ} (x : FQpair k) : (FQpair.setoid k).r (FQpair.simp x) x := by
  first | exact _root_.Risch.FF.simp_equiv | (apply _root_.Risch.FF.simp_equiv <;> assumption)
example : type_of% @Adr47Check.Root2.simp_equiv = type_of% @_root_.Risch.FF.simp_equiv := rfl
#same_binders Adr47Check.Root2.simp_equiv _root_.Risch.FF.simp_equiv

end Adr47Check.Root2


/-! ## Definitions -/

namespace Adr47Check.DSP
open Risch.FF Risch.FF.SP MvPolynomial

-- isZero: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def isZero_C : SP → Bool
  | c 0 => true
  | _ => false
example : @isZero_C = @_root_.Risch.FF.SP.isZero := rfl

-- mkP: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def mkP_C (v : ℕ) (ts : List (ℕ × SP)) : SP :=
  match ts.filter (fun t => !t.2.isZero) with
  | [] => c 0
  | [(0, a)] => a
  | ts => p v ts
example : @mkP_C = @_root_.Risch.FF.SP.mkP := rfl

-- varsBelow: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def varsBelow_C (b : ℕ) : SP → Prop
  | c _ => True
  | p v _ => v < b
example : @varsBelow_C = @_root_.Risch.FF.SP.varsBelow := rfl

-- bdB: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def bdB_C (b : ℕ) : SP → Bool
  | c _ => true
  | p v _ => decide (v < b)
example : @bdB_C = @_root_.Risch.FF.SP.bdB := rfl

end Adr47Check.DSP

namespace Adr47Check.DRoot
open Risch.FF Risch.FF.SP MvPolynomial

-- denK: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
noncomputable def denK_C (k : ℕ) (x : SP) : MvPolynomial (Fin (k + 1)) ℤ :=
  aeval (fun v : ℕ => if h : v < k + 1 then X (⟨v, h⟩ : Fin (k + 1)) else 0) (den x)
example : @denK_C = @_root_.Risch.FF.denK := rfl

end Adr47Check.DRoot

namespace Adr47Check.DFQpair
open Risch.FF Risch.FF.SP MvPolynomial Risch.FF.FQpair
variable {k : ℕ}

-- mkK: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def mkK_C (x : SP) (hx : WF x) (bx : varsBelow (k + 1) x) : PolyK k := ⟨x, hx, bx⟩
example : @mkK_C = @_root_.Risch.FF.FQpair.mkK := rfl

-- pmul: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def pmul_C (a b : PolyK k) : PolyK k :=
  ⟨mul a.val b.val, (wf_mul a.wf b.wf a.bd b.bd).1, (wf_mul a.wf b.wf a.bd b.bd).2⟩
example : @pmul_C = @_root_.Risch.FF.FQpair.pmul := rfl

-- padd: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def padd_C (a b : PolyK k) : PolyK k :=
  ⟨add a.val b.val, (wf_add a.wf b.wf a.bd b.bd).1, (wf_add a.wf b.wf a.bd b.bd).2⟩
example : @padd_C = @_root_.Risch.FF.FQpair.padd := rfl

-- pneg: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def pneg_C (a : PolyK k) : PolyK k :=
  ⟨neg a.val, (wf_neg a.wf a.bd).1, (wf_neg a.wf a.bd).2⟩
example : @pneg_C = @_root_.Risch.FF.FQpair.pneg := rfl

-- pone: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def pone_C : PolyK k := ⟨c 1, trivial, trivial⟩
example : @pone_C = @_root_.Risch.FF.FQpair.pone := rfl

-- pzero: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def pzero_C : PolyK k := ⟨c 0, trivial, trivial⟩
example : @pzero_C = @_root_.Risch.FF.FQpair.pzero := rfl

-- accept: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def accept_C (q : SP) : Option (PolyK k) :=
  if h : wfB q = true ∧ bdB (k + 1) q = true then some ⟨q, wfB_sound h.1, bdB_sound h.2⟩ else none
example : @accept_C = @_root_.Risch.FF.FQpair.accept := rfl

-- checkCandidate: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def checkCandidate_C (a g q : PolyK k) : Bool := (sub (mul g.val q.val) a.val).isZero
example : @checkCandidate_C = @_root_.Risch.FF.FQpair.checkCandidate := rfl

-- checkedDiv: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def checkedDiv_C (a g : PolyK k) : Option (PolyK k) := do
  let q ← divExact fuel a.val g.val
  let q ← accept q
  if checkCandidate a g q then some q else none
example : @checkedDiv_C = @_root_.Risch.FF.FQpair.checkedDiv := rfl

-- gcdK: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def gcdK_C (a b : PolyK k) : Option (PolyK k) := accept (gcd fuel a.val b.val)
example : @gcdK_C = @_root_.Risch.FF.FQpair.gcdK := rfl

-- mkPair: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def mkPair_C (n d : PolyK k) : Option (FQpair k) :=
  if h : d.val.isZero = false then some ⟨n, d, h⟩ else none
example : @mkPair_C = @_root_.Risch.FF.FQpair.mkPair := rfl

-- zero: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def zero_C : FQpair k := ⟨pzero, pone, rfl⟩
example : @zero_C = @_root_.Risch.FF.FQpair.zero := rfl

-- one: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def one_C : FQpair k := ⟨pone, pone, rfl⟩
example : @one_C = @_root_.Risch.FF.FQpair.one := rfl

-- simp: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def simp_C (x : FQpair k) : FQpair k :=
  (do
    let g ← gcdK x.n x.d
    let n' ← checkedDiv x.n g
    let d' ← checkedDiv x.d g
    mkPair n' d').getD x
example : @simp_C = @_root_.Risch.FF.FQpair.simp := rfl

-- mulPlain: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def mulPlain_C (x y : FQpair k) : FQpair k :=
  match mkPair (pmul x.n y.n) (pmul x.d y.d) with
  | some z => simp z
  | none => zero
example : @mulPlain_C = @_root_.Risch.FF.FQpair.mulPlain := rfl

-- mul: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def mul_C (x y : FQpair k) : FQpair k :=
  if x.n.val.isZero || y.n.val.isZero then zero else
  (do
    let g1 ← gcdK x.n y.d
    let g2 ← gcdK y.n x.d
    let a ← checkedDiv x.n g1
    let b ← checkedDiv y.d g1
    let c ← checkedDiv y.n g2
    let d ← checkedDiv x.d g2
    mkPair (pmul a c) (pmul d b)).getD (mulPlain x y)
example : @mul_C = @_root_.Risch.FF.FQpair.mul := rfl

-- addPlain: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def addPlain_C (x y : FQpair k) : FQpair k :=
  match mkPair (padd (pmul x.n y.d) (pmul y.n x.d)) (pmul x.d y.d) with
  | some z => simp z
  | none => zero
example : @addPlain_C = @_root_.Risch.FF.FQpair.addPlain := rfl

-- add: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def add_C (x y : FQpair k) : FQpair k :=
  if x.n.val.isZero then y else if y.n.val.isZero then x else
  (do
    let g ← gcdK x.d y.d
    let xd ← checkedDiv x.d g
    let yd ← checkedDiv y.d g
    let n := padd (pmul x.n yd) (pmul y.n xd)
    let g2 ← gcdK n g
    let n' ← checkedDiv n g2
    let xd' ← checkedDiv x.d g2
    mkPair n' (pmul xd' yd)).getD (addPlain x y)
example : @add_C = @_root_.Risch.FF.FQpair.add := rfl

-- neg: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def neg_C (x : FQpair k) : FQpair k := ⟨pneg x.n, x.d, x.hd⟩
example : @neg_C = @_root_.Risch.FF.FQpair.neg := rfl

-- inv: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def inv_C (x : FQpair k) : FQpair k :=
  if h : x.n.val.isZero = false then ⟨x.d, x.n, h⟩ else zero
example : @inv_C = @_root_.Risch.FF.FQpair.inv := rfl

-- relB: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def relB_C (x y : FQpair k) : Bool :=
  (sub (SP.mul x.n.val y.d.val) (SP.mul y.n.val x.d.val)).isZero
example : @relB_C = @_root_.Risch.FF.FQpair.relB := rfl

-- ofInt: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def ofInt_C (z : ℤ) : FQpair k := ⟨⟨c z, trivial, trivial⟩, pone, rfl⟩
example : @ofInt_C = @_root_.Risch.FF.FQpair.ofInt := rfl

-- ofRat: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def ofRat_C (q : ℚ) : FQpair k :=
  ⟨⟨c q.num, trivial, trivial⟩, ⟨c q.den, trivial, trivial⟩, by
    have h : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    show SP.isZero (c (q.den : ℤ)) = false
    unfold SP.isZero; split
    · rename_i h'; injection h' with h''; exact absurd h'' h
    · rfl⟩
example : @ofRat_C = @_root_.Risch.FF.FQpair.ofRat := rfl

end Adr47Check.DFQpair

namespace Adr47Check.DFQ
open Risch.FF Risch.FF.SP MvPolynomial Risch.FF.FQ
variable {k : ℕ}

-- mk: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def mk_C (x : FQpair k) : FQ k := Quotient.mk (FQpair.setoid k) x
example : @mk_C = @_root_.Risch.FF.FQ.mk := rfl

-- toFracR: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
noncomputable def toFracR_C (x : FQpair k) : FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  algebraMap _ (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) (denK k x.n.val) /
    algebraMap _ (FractionRing (MvPolynomial (Fin (k + 1)) ℤ)) (denK k x.d.val)
example : @toFracR_C = @_root_.Risch.FF.FQ.toFracR := rfl

-- toFrac: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
noncomputable def toFrac_C : FQ k → FractionRing (MvPolynomial (Fin (k + 1)) ℤ) :=
  Quotient.lift toFracR toFrac_wd
example : @toFrac_C = @_root_.Risch.FF.FQ.toFrac := rfl

-- fieldAux: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
noncomputable def fieldAux_C : Field (FQ k) :=
  toFrac_injective.field _ toFrac_zero toFrac_one toFrac_add toFrac_mul toFrac_neg toFrac_sub
    toFrac_inv toFrac_div toFrac_nsmul toFrac_zsmul toFrac_nnqsmul toFrac_qsmul toFrac_npow
    toFrac_zpow toFrac_natCast toFrac_intCast toFrac_nnratCast toFrac_ratCast
example : @fieldAux_C = @_root_.Risch.FF.FQ.fieldAux := rfl

-- fvar: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def fvar_C (k : ℕ) (i : Fin (k + 1)) : FQ k :=
  mk ⟨⟨p i [(1, c 1)], ⟨⟨rfl, trivial, trivial, by simp, trivial⟩, ⟨1, c 1, [], rfl, by omega⟩⟩, i.isLt⟩,
    FQpair.pone, rfl⟩
example : @fvar_C = @_root_.Risch.FF.FQ.fvar := rfl

-- cleared: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def cleared_C (rs : List (FQpair k)) : List SP :=
  (List.range rs.length).map fun i =>
    (List.range rs.length).foldl (fun acc j =>
      if j = i then acc else SP.mul acc ((rs.getD j FQpair.one).d.val)) ((rs.getD i FQpair.one).n.val)
example : @cleared_C = @_root_.Risch.FF.FQ.cleared := rfl

-- coeffRows: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def coeffRows_C (ps : List SP) : Array (Array ℚ) :=
  let ms := ps.foldl (fun acc q => (SP.monos q).foldl (fun acc mk =>
    if acc.contains mk.1 then acc else acc.push mk.1) acc) (#[] : Array (List (ℕ × ℕ)))
  ms.map fun m => (ps.map fun q =>
    (((((SP.monos q).find? (fun (mk : List (ℕ × ℕ) × ℤ) => mk.1 == m)).map (·.2)).getD 0 : ℤ) : ℚ)).toArray
example : @coeffRows_C = @_root_.Risch.FF.FQ.coeffRows := rfl

-- solveLast: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def solveLast_C (A : Array (Array ℚ)) (n : ℕ) : Option (Array ℚ) :=
  let rows := A.size
  let M := A.map fun row => (row.extract 0 n)
  let b := A.map fun row => row.getD n 0
  match Risch.Linear.solveArr rows n M b with
  | .inl x => some x
  | .inr _ => none
example : @solveLast_C = @_root_.Risch.FF.FQ.solveLast := rfl

-- basisIdx: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def basisIdx_C (ps : List SP) : List ℕ :=
  (List.range ps.length).foldl (fun B i =>
    let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD i (c 0)])
    match solveLast A B.length with
    | some _ => B
    | none => B ++ [i]) []
example : @basisIdx_C = @_root_.Risch.FF.FQ.basisIdx := rfl

-- widthR: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def widthR_C (rs : List (FQpair k)) : ℕ := (basisIdx (cleared rs)).length
example : @widthR_C = @_root_.Risch.FF.FQ.widthR := rfl

-- frameR: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def frameR_C (rs : List (FQpair k)) (a : FQpair k) : List ℚ :=
  let ps := cleared (rs ++ [a])
  let B := basisIdx (cleared rs)
  let A := coeffRows ((B.map fun j => ps.getD j (c 0)) ++ [ps.getD rs.length (c 0)])
  match solveLast A B.length with
  | some x => x.toList.take B.length
  | none => List.replicate B.length 0
example : @frameR_C = @_root_.Risch.FF.FQ.frameR := rfl

-- repsOf: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def repsOf_C (F : List (FQ k)) : Quotient (@piSetoid (Fin F.length) (fun _ => FQpair k)
    (fun _ => FQpair.setoid k)) :=
  Quotient.finChoice (fun i => F.get i)
example : @repsOf_C = @_root_.Risch.FF.FQ.repsOf := rfl

-- widthQ: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def widthQ_C (F : List (FQ k)) : ℕ :=
  Quotient.lift (fun f : (i : Fin F.length) → FQpair k => widthR (List.ofFn f))
    (fun a b h => widthR_resp _ _ (forall₂_ofFn a b h)) (repsOf F)
example : @widthQ_C = @_root_.Risch.FF.FQ.widthQ := rfl

-- frameQ: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def frameQ_C (F : List (FQ k)) (a : FQ k) : List ℚ :=
  Quotient.lift₂ (fun (f : (i : Fin F.length) → FQpair k) (x : FQpair k) => frameR (List.ofFn f) x)
    (fun a₁ _ a₂ _ h1 h2 => frameR_resp _ _ _ _ (forall₂_ofFn a₁ a₂ h1) h2) (repsOf F) a
example : @frameQ_C = @_root_.Risch.FF.FQ.frameQ := rfl

-- frameF: body of ADR 0047 Appendix A (signed off 2026-11-21, draft v2)
def frameF_C (F : List (FQ k)) (a : FQ k) : Fin (widthQ F) → ℚ := fun i => (frameQ F a).getD i.val 0
example : @frameF_C = @_root_.Risch.FF.FQ.frameF := rfl

end Adr47Check.DFQ

/-! ### Recursive definitions: their defining equations (P-D3, P-D5, P-D7, P-D9, F-D3's `npow`, F-D7's
`monos`) and the inductive and structure types (P-D1, F-D1) -/

namespace Adr47Check.DRec
open Risch.FF Risch.FF.SP MvPolynomial
variable {k : ℕ}

-- P-D1: the constructors' types, and the constructor set (an exhaustive match)
example : type_of% @Risch.FF.SP.c = (ℤ → SP) := rfl
example : type_of% @Risch.FF.SP.p = (ℕ → List (ℕ × SP) → SP) := rfl
def ctorIdx : SP → ℕ
  | .c _ => 0
  | .p _ _ => 1

-- P-D3
example (a : ℤ) : neg (c a) = c (-a) := by rw [neg]
example (v : ℕ) (ts : List (ℕ × SP)) : neg (p v ts) = p v (negT ts) := by rw [neg]
example : negT [] = [] := by rw [negT]
example (e : ℕ) (a : SP) (ts : List (ℕ × SP)) : negT ((e, a) :: ts) = (e, neg a) :: negT ts := by
  rw [negT]
example (k : ℤ) (a : ℤ) : scale k (c a) = c (k * a) := by rw [scale]
example (k : ℤ) (v : ℕ) (ts : List (ℕ × SP)) :
    scale k (p v ts) = if k == 0 then c 0 else p v (scaleT k ts) := by rw [scale]
example (k : ℤ) : scaleT k [] = [] := by rw [scaleT]
example (k : ℤ) (e : ℕ) (a : SP) (ts : List (ℕ × SP)) :
    scaleT k ((e, a) :: ts) = (e, scale k a) :: scaleT k ts := by rw [scaleT]
example (a b : ℤ) : add (c a) (c b) = c (a + b) := by rw [add]
example (v : ℕ) (ts : List (ℕ × SP)) (b : ℤ) : add (p v ts) (c b) = mkP v (add0 ts (c b)) := by
  rw [add]
example (a : ℤ) (w : ℕ) (us : List (ℕ × SP)) : add (c a) (p w us) = mkP w (add0 us (c a)) := by
  rw [add]
example (v : ℕ) (ts : List (ℕ × SP)) (w : ℕ) (us : List (ℕ × SP)) :
    add (p v ts) (p w us) =
      if v = w then mkP v (addT ts us)
      else if w < v then mkP v (add0 ts (p w us))
      else mkP w (add0 us (p v ts)) := by rw [add]
example (y : SP) : add0 [] y = [(0, y)] := by rw [add0]
example (d : ℕ) (a : SP) (ts : List (ℕ × SP)) (y : SP) :
    add0 ((d, a) :: ts) y = if d = 0 then (0, add a y) :: ts else (d, a) :: add0 ts y := by
  rw [add0]
example (us : List (ℕ × SP)) : addT [] us = us := by rw [addT]
example (d : ℕ) (a : SP) (ts : List (ℕ × SP)) : addT ((d, a) :: ts) [] = (d, a) :: ts := by
  rw [addT]; exact fun h => List.cons_ne_nil _ _ h
example (d : ℕ) (a : SP) (ts : List (ℕ × SP)) (e : ℕ) (b : SP) (us : List (ℕ × SP)) :
    addT ((d, a) :: ts) ((e, b) :: us) =
      if d > e then (d, a) :: addT ts ((e, b) :: us)
      else if d < e then (e, b) :: addT ((d, a) :: ts) us
      else (d, add a b) :: addT ts us := by rw [addT]
example (a : ℤ) (y : SP) : mul (c a) y = scale a y := by rw [mul]
example (v : ℕ) (ts : List (ℕ × SP)) (b : ℤ) : mul (p v ts) (c b) = scale b (p v ts) := by
  rw [mul]; intro _ h; cases h
example (v : ℕ) (ts : List (ℕ × SP)) (w : ℕ) (us : List (ℕ × SP)) :
    mul (p v ts) (p w us) =
      if w < v then mkP v (mulL ts (p w us))
      else if v < w then mkP w (mulL us (p v ts))
      else mkP v (mulTT ts us) := by rw [mul]
example (y : SP) : mulL [] y = [] := by rw [mulL]
example (d : ℕ) (a : SP) (ts : List (ℕ × SP)) (y : SP) :
    mulL ((d, a) :: ts) y = (d, mul a y) :: mulL ts y := by rw [mulL]
example (us : List (ℕ × SP)) : mulTT [] us = [] := by rw [mulTT]
example (d : ℕ) (a : SP) (ts us : List (ℕ × SP)) :
    mulTT ((d, a) :: ts) us = addT (mulTerm d a us) (mulTT ts us) := by rw [mulTT]
example (d : ℕ) (a : SP) : mulTerm d a [] = [] := by rw [mulTerm]
example (d : ℕ) (a : SP) (e : ℕ) (b : SP) (us : List (ℕ × SP)) :
    mulTerm d a ((e, b) :: us) = (d + e, mul a b) :: mulTerm d a us := by rw [mulTerm]

-- P-D5
example (a : ℤ) : den (c a) = C a := by rw [den]
example (v : ℕ) (ts : List (ℕ × SP)) : den (p v ts) = den.denT v ts := by rw [den]
example (v : ℕ) : den.denT v [] = 0 := by rw [den.denT]
example (v e : ℕ) (a : SP) (ts : List (ℕ × SP)) :
    den.denT v ((e, a) :: ts) = X v ^ e * den a + den.denT v ts := by rw [den.denT]

-- P-D7
example (a : ℤ) : WF (c a) = True := by rw [WF]
example (v : ℕ) (ts : List (ℕ × SP)) :
    WF (p v ts) = (WFT v ts ∧ ∃ e a ts', ts = (e, a) :: ts' ∧ 0 < e) := by rw [WF]
example (v : ℕ) : WFT v [] = True := by rw [WFT]
example (v e : ℕ) (a : SP) (ts : List (ℕ × SP)) :
    WFT v ((e, a) :: ts) =
      (a.isZero = false ∧ WF a ∧ varsBelow v a ∧ (∀ t ∈ ts, t.1 < e) ∧ WFT v ts) := by rw [WFT]

-- P-D9
example (a : ℤ) : wfB (c a) = true := by rw [wfB]
example (v : ℕ) (ts : List (ℕ × SP)) :
    wfB (p v ts) = (wfTB v ts && (match ts with | (e, _) :: _ => decide (0 < e) | [] => false)) := by
  cases ts <;> rfl
example (v : ℕ) : wfTB v [] = true := by rw [wfTB]
example (v e : ℕ) (a : SP) (ts : List (ℕ × SP)) :
    wfTB v ((e, a) :: ts) =
      (!a.isZero && wfB a && bdB v a && ts.all (fun t => decide (t.1 < e)) && wfTB v ts) := by
  rw [wfTB]

-- F-D1: the structures' constructors
example : type_of% @Risch.FF.PolyK.mk =
    ∀ {k : ℕ} (val : SP), WF val → varsBelow (k + 1) val → PolyK k := rfl
example : type_of% @Risch.FF.FQpair.mk =
    ∀ {k : ℕ} (n d : PolyK k), d.val.isZero = false → FQpair k := rfl

-- F-D2
def setoid_C (k : ℕ) : Setoid (FQpair k) where
  r x y := denK k x.n.val * denK k y.d.val = denK k y.n.val * denK k x.d.val
  iseqv := FQpair.setoid_iseqv k
example : @setoid_C = @Risch.FF.FQpair.setoid := rfl
def FQ_C (k : ℕ) : Type := Quotient (FQpair.setoid k)
example : FQ_C = FQ := rfl

-- F-D3: `npow`
example (x : FQpair k) : FQpair.npow 0 x = FQpair.one := by rw [FQpair.npow]
example (m : ℕ) (x : FQpair k) : FQpair.npow (m + 1) x = FQpair.mul x (FQpair.npow m x) := by
  rw [FQpair.npow]

-- F-D7: `monos`
example (a : ℤ) : monos (c a) = if a = 0 then [] else [([], a)] := by rw [monos]
example (v : ℕ) (ts : List (ℕ × SP)) : monos (p v ts) = monosT v ts := by rw [monos]
example (v : ℕ) : monosT v [] = [] := by rw [monosT]
example (v d : ℕ) (a : SP) (ts : List (ℕ × SP)) :
    monosT v ((d, a) :: ts) =
      (monos a).map (fun mk => (if d = 0 then mk.1 else (v, d) :: mk.1, mk.2)) ++ monosT v ts := by
  rw [monosT]

end Adr47Check.DRec

/-! ### Instances (F-D5, F-D6, F-D7) -/

namespace Adr47Check.DInst
open Risch.FF Risch.FF.SP MvPolynomial Risch.FF.FQ
variable {k : ℕ}

example : (inferInstance : DecidableEq (FQ k)) =
    @Quotient.decidableEq _ (FQpair.setoid k) (fun x y => decidable_of_iff _ (FQpair.relB_iff x y)) :=
  rfl
example : (inferInstance : Zero (FQ k)) = ⟨mk FQpair.zero⟩ := rfl
example : (inferInstance : One (FQ k)) = ⟨mk FQpair.one⟩ := rfl
example : (inferInstance : Add (FQ k)) =
    ⟨Quotient.map₂ FQpair.add (fun _ _ hx _ _ hy => FQpair.add_resp hx hy)⟩ := rfl
example : (inferInstance : Mul (FQ k)) =
    ⟨Quotient.map₂ FQpair.mul (fun _ _ hx _ _ hy => FQpair.mul_resp hx hy)⟩ := rfl
example : (inferInstance : Neg (FQ k)) =
    ⟨Quotient.map FQpair.neg (fun _ _ hx => FQpair.neg_resp hx)⟩ := rfl
example : (inferInstance : Inv (FQ k)) =
    ⟨Quotient.map FQpair.inv (fun _ _ hx => FQpair.inv_resp hx)⟩ := rfl
example (x y : FQ k) : x - y = x + -y := rfl
example (x y : FQ k) : x / y = x * y⁻¹ := rfl
example (n : ℕ) : (n : FQ k) = mk (FQpair.ofInt n) := rfl
example (z : ℤ) : (z : FQ k) = mk (FQpair.ofInt z) := rfl
example (q : ℚ) : (q : FQ k) = mk (FQpair.ofRat q) := rfl
example (q : ℚ≥0) : (q : FQ k) = mk (FQpair.ofRat q) := rfl
example (n : ℕ) (x : FQ k) : n • x = (n : FQ k) * x := rfl
example (z : ℤ) (x : FQ k) : z • x = (z : FQ k) * x := rfl
example (q : ℚ) (x : FQ k) : q • x = (q : FQ k) * x := rfl
example (q : ℚ≥0) (x : FQ k) : q • x = (q : FQ k) * x := rfl
example (x : FQ k) (m : ℕ) : x ^ m = Quotient.map (FQpair.npow m) (fun a b h => by
    induction m with
    | zero => exact (FQpair.setoid k).iseqv.refl _
    | succ m ih => exact FQpair.mul_resp h ih) x := rfl
example (x : FQ k) (z : ℤ) : x ^ z = if 0 ≤ z then x ^ z.toNat else (x ^ z.natAbs)⁻¹ := rfl
