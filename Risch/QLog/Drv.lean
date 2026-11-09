import Risch.QLog.Param
import Risch.Structure.Descent

/-!
# S4–S6: the run's parametric questions have ℚ-log form (ADR 0007, K1-S4–S6)

P11b's drivers (`drvs`: the parametric RDE, LimitedIntegrate, P9b) cite only questions of ℚ-log
form on a regular tower, when the RDE coefficient (resp. P9b's `α`) has ℚ-log form
(`drvs_qlog`). LimitedIntegrate's questions have it whatever its arguments, because its
parametric call has coefficient `0`. Then every question `runUW` cites has ℚ-log form
(`runUW_qlog_all`), and K1-S4–S6 follow.

- `qlog_log_descent` (signed off 2026-11-09): a log level's constants of ℚ-log form descend.
- The core's rounds (`coreG`) call the level below with `b₀` (+ `j·η₀` at an exp level), where `b₀`
  is the constant left by the SPDE loop: `b/a` keeps ℚ-log form through the loop
  (`stepsEnd_ratio`), and `b₀` descends (`ev0_qlog` at an exp level, `qlog_log_descent` at a log
  level).
- `intLimFrom` passes `r₁` to LimitedIntegrate as the integrand, not as a coefficient, so it needs
  no ℚ-log form there; P9b's `r₁` has it by K1-L7.
-/

namespace Risch.QLog
open Risch Risch.Run Risch.Exp Risch.P11b Risch.Rde
open scoped Differential

set_option linter.unusedSectionVars false

/-! ## The log-level descent (signed off 2026-11-09) -/


theorem IsQLogForm.finsum {k : Type*} [Field k] [Differential k] {ι : Type*} (s : Finset ι)
    (F : ι → k) (hF : ∀ i ∈ s, IsQLogForm (F i)) : IsQLogForm (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsQLogForm.deriv (0 : k)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem IsQLogForm.qmul_logDeriv {k : Type*} [Field k] [Differential k] (q : ℚ) (h : k) :
    IsQLogForm ((q : k) * (h′ / h)) := by
  by_cases hh : h = 0
  · rw [hh, div_zero, mul_zero]; simpa using IsQLogForm.deriv (0 : k)
  · exact IsQLogForm.logDeriv q hh

/-- **K3-LD (log-level descent).** Over a regular `T.snoc (log u0)` (`Dt = Du0/u0`): an element
`β` of the level below that has ℚ-log form in `Lvl n (t)` already has it in `Lvl n`.
Proof route: ADR 0006's tracked core `exists_liouville_form_log_tracked`
(`Risch/Monomial/Liouville.lean:124`, Rosenlicht pp.969–970) with `A = β`, `cᵢ = qᵢ`: it gives
`β = Σ qᵢ·lcᵢ′/lcᵢ + c₁·Du0/u0 + c₀′` with `c₁′ = 0`, so `c₁ ∈ ℚ` by regularity, i.e.
`c = c₀`, `hs = (qᵢ, lcᵢ) ++ [(c₁, u0)]`. -/
theorem qlog_log_descent {n : ℕ} (T : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (β : Lvl n)
    (h : letI : Differential (Lvl (n + 1)) := ⟨(T.snoc (.log u0 hu0)).D⟩
      IsQLogForm (Lvl.up β)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    IsQLogForm β := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hT : IsRegularTower T := IsRegularTower.of_snoc hreg
  have hnc := Exp.OracleSpec.hnc_of_regular T (.log u0 hu0) hreg
    (CompPoly.CPolynomial.C (T.D u0 / u0)) (fun _ => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc
  set Δ := monomialDerivation (algebraMap (Polynomial (Lvl n)) (RatFunc (Lvl n))
    (Polynomial.C (T.D u0 / u0)))
  have hD : ∀ f : Lvl (n + 1), Frac.toRF ((T.snoc (.log u0 hu0)).D f) = Δ (Frac.toRF f) := by
    intro f
    show Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C (T.D u0 / u0)) (ofL f)) = _
    rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF_C]
    rfl
  obtain ⟨c, hs, -, he⟩ := h
  let R : Lvl (n + 1) →+* RatFunc (Lvl n) := Frac.toRFHom
  have hR : ∀ x : Lvl (n + 1), R x = Frac.toRF x := fun _ => rfl
  have he' := congrArg R he
  rw [map_add, map_list_sum, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn] at he'
  have hβ : R (Lvl.up β) = algebraMap (Lvl n) (RatFunc (Lvl n)) β := by
    show Frac.toRF (Frac.C β) = _
    rw [Frac.toRF_C, RatFunc.algebraMap_eq_C]
  have hterm : ∀ p : ℚ × Lvl (n + 1), R ((p.1 : Lvl (n + 1)) * ((T.snoc (.log u0 hu0)).D p.2 / p.2)) =
      algebraMap (Lvl n) (RatFunc (Lvl n)) ((p.1 : ℚ) : Lvl n) * (Δ (Frac.toRF p.2) / Frac.toRF p.2) := by
    intro p
    rw [map_mul, map_div₀, map_ratCast, map_ratCast, hR, hR, hD]
  simp only [Function.comp_apply] at he'
  rw [hβ, hR, hD] at he'
  simp only [hterm] at he'
  obtain ⟨c₁, c₀, hc1, -, hA⟩ := exists_liouville_form_log_tracked hnc β
    (fun i : Fin hs.length => ((hs[(i : ℕ)].1 : ℚ) : Lvl n)) (fun i => Frac.toRF hs[(i : ℕ)].2)
    (Frac.toRF c) (by rw [he']; ring)
  obtain ⟨r, hr⟩ := hT c₁ hc1
  rw [hA, hr]
  refine ((IsQLogForm.finsum _ _ fun i _ => ?_).add (IsQLogForm.qmul_logDeriv r u0)).add
    (IsQLogForm.deriv c₀)
  exact IsQLogForm.qmul_logDeriv _ _


end Risch.QLog
