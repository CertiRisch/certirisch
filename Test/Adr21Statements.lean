import Risch.Const.Biquadratic
import Risch.Tor.Run

/-!
# ADR 0021's signed-off statements, machine-checked against the repository

The statements of ADR 0021 (signed off 2026-11-11, draft v2, Appendix A): Q1–Q8 and Q6a, the
eleven theorems of `Risch/Const/Biquadratic.lean`. Each copy is the signed-off text (as in
`Test/BQSignedOff.lean`, generated from Appendix A), proved by the repository lemma of the same
name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`, as ADR 0020's
check. `Test/BQSignedOff.lean` compiles each text against the library theorem, which misses a
stronger signed-off text (an extra hypothesis) and binder kinds; this file catches both.
Negative control: `scripts/test_adr21_statements.py` (lead, 2026-11-14). Docstrings are not
compared.
-/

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

open Risch Risch.Tor

namespace Risch.Adr21Statements

variable {a b : ℚ}

-- checkBQ_fact_a: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem checkBQ_fact_a (h : checkBQ a b = true) : Fact (¬ IsSquare a) :=
  _root_.Risch.checkBQ_fact_a h

example : type_of% @checkBQ_fact_a = type_of% @_root_.Risch.checkBQ_fact_a := rfl
#same_binders checkBQ_fact_a _root_.Risch.checkBQ_fact_a

-- checkBQ_fact_b: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem checkBQ_fact_b [Fact (¬ IsSquare a)] (h : checkBQ a b = true) :
    Fact (¬ IsSquare (⟨b, 0⟩ : QF a)) :=
  _root_.Risch.checkBQ_fact_b h

example : type_of% @checkBQ_fact_b = type_of% @_root_.Risch.checkBQ_fact_b := rfl
#same_binders checkBQ_fact_b _root_.Risch.checkBQ_fact_b

-- checkBQ_iff: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem checkBQ_iff : checkBQ a b = true ↔ ¬ IsSquare a ∧ ¬ IsSquare b ∧ ¬ IsSquare (a * b) :=
  _root_.Risch.checkBQ_iff

example : type_of% @checkBQ_iff = type_of% @_root_.Risch.checkBQ_iff := rfl
#same_binders checkBQ_iff _root_.Risch.checkBQ_iff

-- isSquare_cast_iff: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem isSquare_cast_iff [Fact (¬ IsSquare a)] :
    IsSquare (⟨b, 0⟩ : QF a) ↔ IsSquare b ∨ IsSquare (a * b) :=
  _root_.Risch.isSquare_cast_iff

example : type_of% @isSquare_cast_iff = type_of% @_root_.Risch.isSquare_cast_iff := rfl
#same_binders isSquare_cast_iff _root_.Risch.isSquare_cast_iff

-- BQ.finrank: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem BQ.finrank [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] :
    Module.finrank ℚ (BQ a b) = 4 :=
  _root_.Risch.BQ.finrank

example : type_of% @BQ.finrank = type_of% @_root_.Risch.BQ.finrank := rfl
#same_binders BQ.finrank _root_.Risch.BQ.finrank

-- BQ.lift_spec: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem BQ.lift_spec [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    {A : Type} [Field A] [CharZero A] (ra rb : A) (ha : ra * ra = (a : A))
    (hb : rb * rb = (b : A)) :
    BQ.lift ra rb ha hb BQ.ωa = ra ∧ BQ.lift ra rb ha hb BQ.ωb = rb ∧
      Function.Injective (BQ.lift ra rb ha hb) :=
  _root_.Risch.BQ.lift_spec ra rb ha hb

example : type_of% @BQ.lift_spec = type_of% @_root_.Risch.BQ.lift_spec := rfl
#same_binders BQ.lift_spec _root_.Risch.BQ.lift_spec

-- BQ.exists_embed: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem BQ.exists_embed [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] : Nonempty (BQ a b →+* C) :=
  _root_.Risch.BQ.exists_embed C

example : type_of% @BQ.exists_embed = type_of% @_root_.Risch.BQ.exists_embed := rfl
#same_binders BQ.exists_embed _root_.Risch.BQ.exists_embed

-- checkSplit_spec: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem checkSplit_spec [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))]
    {p : ℕ} [Fact p.Prime] {sa sb : ℕ} (h : checkSplit p a b sa sb = true) :
    ∃ ι : BQ a b →+* ℚ_[p], ∃ ta tb : ℤ_[p],
      ι BQ.ωa = ta ∧ ι BQ.ωb = tb ∧ PadicInt.toZMod ta = sa ∧ PadicInt.toZMod tb = sb ∧
      ∀ z : BQ a b, pIntBQ p z = true →
        ‖ι z‖ ≤ 1 ∧ (‖ι z‖ < 1 ↔ redBQ p sa sb z = 0) :=
  _root_.Risch.checkSplit_spec h

example : type_of% @checkSplit_spec = type_of% @_root_.Risch.checkSplit_spec := rfl
#same_binders checkSplit_spec _root_.Risch.checkSplit_spec

-- checkSplit_prime: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem checkSplit_prime {p : ℕ} {sa sb : ℕ} (h : checkSplit p a b sa sb = true) :
    Fact p.Prime :=
  _root_.Risch.checkSplit_prime h

example : type_of% @checkSplit_prime = type_of% @_root_.Risch.checkSplit_prime := rfl
#same_binders checkSplit_prime _root_.Risch.checkSplit_prime

-- redBQ_mul: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem redBQ_mul {p : ℕ} [Fact p.Prime] {sa sb : ℕ} (h : checkSplit p a b sa sb = true)
    {y z : BQ a b} (hy : pIntBQ p y = true) (hz : pIntBQ p z = true) :
    pIntBQ p (y * z) = true ∧ redBQ p sa sb (y * z) = redBQ p sa sb y * redBQ p sa sb z :=
  _root_.Risch.redBQ_mul h hy hz

example : type_of% @redBQ_mul = type_of% @_root_.Risch.redBQ_mul := rfl
#same_binders redBQ_mul _root_.Risch.redBQ_mul

-- BQ.isAlgebraic: text of ADR 0021 Appendix A (signed off 2026-11-11, draft v2)
theorem BQ.isAlgebraic [Fact (¬ IsSquare a)] [Fact (¬ IsSquare (⟨b, 0⟩ : QF a))] :
    Algebra.IsAlgebraic ℚ (BQ a b) :=
  _root_.Risch.BQ.isAlgebraic

example : type_of% @BQ.isAlgebraic = type_of% @_root_.Risch.BQ.isAlgebraic := rfl
#same_binders BQ.isAlgebraic _root_.Risch.BQ.isAlgebraic

end Risch.Adr21Statements
