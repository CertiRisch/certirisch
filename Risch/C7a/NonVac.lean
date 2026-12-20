import Risch.C7a.Defs
import Risch.Analytic.ComplexReal
import Risch.Analytic.Algebraic

/-!
# ADR 0065 C7a-NV: non-vacuity of the transfer theorem (`nonvacuous13`)

On ADR 0070 §13's integrand `x⁶·(1 − x³)^(1/3)/((1 − x³)(1 + x³))`: the front end computes its input and the source
check passes (by kernel evaluation, `e13_src`), and every hypothesis of `reads_of_sound` holds in a field with
constants `ℂ`: the values field of `e13` in the germs at `0` with ADR 0040's complex exp/log structure `cS 0` (`e13` is
defined there by `cbridge`: `1 − x³` is positive at `0`, `(1 − x³)(1 + x³)` is nonzero there), through
`valField_germ`'s pinned statement (ADR 0046).
-/

open Filter Topology
open scoped Differential

namespace Risch.C7a

open Risch Risch.Build Risch.Route Risch.AlgC Risch.Analytic Risch.Trig Risch.Interval

/-- ADR 0070 §13's integrand `x⁶·(1 − x³)^(1/3)/((1 − x³)(1 + x³))`, as the tool lowers it (`exp((1/3)·log(1 − x³))`). -/
def e13 : Expr :=
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3))))

/-- The front end on `e13`: `toXY`, `inpOf3` and the source check, by kernel evaluation. -/
theorem e13_src : ∃ (p : XYProblem) (inp : AlgInput),
    toXY e13 = some p ∧ inpOf3 p = some inp ∧ checkSrc3 p inp = true := by
  have h : ((toXY e13).bind fun p => (inpOf3 p).map fun inp => checkSrc3 p inp) = some true := by
    decide +kernel
  rcases hp : toXY e13 with _ | p
  · rw [hp] at h; cases h
  rw [hp] at h
  rcases hi : inpOf3 p with _ | inp
  · simp [hi] at h
  simp only [Option.bind_some, hi, Option.map_some, Option.some.injEq] at h
  exact ⟨p, inp, rfl, hi, h⟩

/-- `e13` is defined at the real point `0` in `cS 0` (`cbridge`). -/
theorem e13_defined : e13.Defined (cS 0) (X ((0 : ℝ) : ℂ)) := by
  have hcond : ∀ cd ∈ e13.conditions, cd.RealHoldsAt 0 := by
    have hc : e13.conditions = [.logArg (.add (.rat 1) (.neg (.zpow .x 3))),
        .expArg (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3))))),
        .nonzero (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3)))] := by
      decide +kernel
    intro cd hcd
    rw [hc] at hcd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcd
    rcases hcd with rfl | rfl | rfl <;> simp [Expr.Cond.RealHoldsAt, realValAt]
  exact (cbridge 0 e13 fun s hs => realLocal_of_conditions 0 hcond s hs).1

/-- **C7a-NV (amended at sign-off, §29.7 (1): the full conjunction).** The front end computes `e13`'s input and its
source check passes (by evaluation); and a field `F` with constants `ℂ`, an exp/log structure `S` and `X` satisfy every
hypothesis of `reads_of_sound`: `hconst`, `hC`, `X′ = 1`, `hgen` and `hdef`. Proof plan: an exp/log structure on the
germs at `0` defining `e13` (the principal branch; `1 − x³` is a nonzero real germ at `0`; `cS`, `kbridge_eval`), then
`valField_germ`'s pinned statement (ADR 0046) on its values subfield `F`. -/
theorem nonvacuous13 :
    ∃ (p : XYProblem) (inp : AlgInput), toXY e13 = some p ∧ inpOf3 p = some inp ∧ checkSrc3 p inp = true ∧
      ∃ (F : Type) (_ : Field F) (_ : Differential F) (_ : Algebra ℂ F) (_ : CharZero F) (S : ExpLog F) (X : F),
        (∀ c : ℂ, (algebraMap ℂ F c)′ = 0) ∧ (∀ y : F, y′ = 0 → y ∈ (algebraMap ℂ F).range) ∧ X′ = 1 ∧
        IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e13.subterms, y = s.eval S X}) = ⊤ ∧ e13.Defined S X := by
  obtain ⟨p, inp, hp, hi, hs⟩ := e13_src
  obtain ⟨hF, hc, hC, hX, hgen, hdef, -⟩ :=
    Risch.Analytic.Alg.valField_germ e13 ((0 : ℝ) : ℂ) (cS 0) e13_defined
  let _ := restrictDifferential (valField ℂ (cS 0) (Risch.Analytic.X ((0 : ℝ) : ℂ)) e13) hF
  exact ⟨p, inp, hp, hi, hs, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    hc, hC, hX, hgen, hdef⟩

end Risch.C7a
