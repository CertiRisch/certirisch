import Risch.QLog.Param
import Risch.Structure.Descent
import Risch.P11b.Spec.QsCore
import Risch.P11b.Spec.RunWAll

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


/-- A finite sum of `K₀`-log forms. -/
theorem IsK₀LogForm.finsum {k : Type*} [Field k] [Differential k] {K₀ : Type*} [Field K₀]
    {ιK : K₀ →+* k} {α : Type*} (s : Finset α) (F : α → k) (hF : ∀ i ∈ s, IsK₀LogForm ιK (F i)) :
    IsK₀LogForm ιK (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsK₀LogForm.deriv (ι := ιK) (0 : k)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- A `K₀`-multiple of a log-derivative, `h = 0` allowed. -/
theorem IsK₀LogForm.cmul_logDeriv {k : Type*} [Field k] [Differential k] {K₀ : Type*} [Field K₀]
    {ιK : K₀ →+* k} (q : K₀) (h : k) : IsK₀LogForm ιK (ιK q * (h′ / h)) := by
  by_cases hh : h = 0
  · rw [hh, div_zero, mul_zero]; simpa using IsK₀LogForm.deriv (ι := ιK) (0 : k)
  · exact IsK₀LogForm.logDeriv q hh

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


/-! ## The generic layer: `viaWeak`, `coreG`, `paramPrimX0` with ℚ-log coefficients -/

section Core
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  (P : Q → Prop)

theorem ofP_ne_zero_of {a : Poly K} (ha : a ≠ 0) : ofP a ≠ 0 := fun h0 =>
  ha (ofP_injective'' (by rw [h0, OracleSpec.ofP_zero']))

/-- The step list keeps `b/a` of `K₀`-log form (in `K(t)`, `Dt = tp`; coefficients through
`K₀ → K → K(t)`). -/
theorem stepsEnd_ratioK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (tp : Poly K) {m : ℕ} :
    ∀ (steps : List (ChainStepX K m)) (a b : Poly K) (q : Fin m → Poly K),
      stepsOkX tp steps a b q = true →
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
       IsK₀LogForm (Frac.C.comp ιK) (ofP b / ofP a)) →
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
       IsK₀LogForm (Frac.C.comp ιK)
         (ofP (stepsEndX tp steps a b q).2.1 / ofP (stepsEndX tp steps a b q).1))
  | [], a, b, q, _, hI => hI
  | .div G sq tq :: rest, a, b, q, h, hI => by
    let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
    simp only [stepsOkX, Bool.and_eq_true] at h
    obtain ⟨⟨hv, -⟩, hrest⟩ := h
    simp only [LIStepX.validX, GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at hv
    obtain ⟨⟨⟨⟨ha, hb⟩, -⟩, -⟩, ha0⟩ := hv
    apply stepsEnd_ratioK ιK tp rest G.qa G.qb sq hrest
    have hg : ofP G.g ≠ 0 := fun h0 => ofP_ne_zero_of ha0 (by rw [ha, ofP_mul'', h0, zero_mul])
    rw [ha, hb, ofP_mul'', ofP_mul'', mul_div_mul_left _ _ hg] at hI
    exact hI
  | .spde s t r z :: rest, a, b, q, h, hI => by
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    simp only [stepsOkX, Bool.and_eq_true] at h
    obtain ⟨⟨hv, -⟩, hrest⟩ := h
    simp only [LIStepX.validX, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := hv.2
      rw [CompPoly.CPolynomial.natDegree_toPoly, CompPoly.CPolynomial.toPoly_zero,
        Polynomial.natDegree_zero] at this
      exact lt_irrefl 0 this
    apply stepsEnd_ratioK ιK tp rest _ _ _ hrest
    rw [ofP_add'', ofP_polyDM'', add_div]
    have hl := IsK₀LogForm.logDeriv (k := Frac K) (ι := Frac.C.comp ιK) (1 : K₀) (ofP_ne_zero_of ha0)
    rw [map_one, one_mul] at hl
    exact hI.add hl

/-- The step list keeps `b/a` of ℚ-log form (in `K(t)`, `Dt = tp`). -/
theorem stepsEnd_ratio (tp : Poly K) {m : ℕ} :
    ∀ (steps : List (ChainStepX K m)) (a b : Poly K) (q : Fin m → Poly K),
      stepsOkX tp steps a b q = true →
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm (ofP b / ofP a)) →
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
       IsQLogForm (ofP (stepsEndX tp steps a b q).2.1 / ofP (stepsEndX tp steps a b q).1)) := by
  intro steps a b q h hI
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  exact (isK₀LogForm_ofQ' _ _).1
    (stepsEnd_ratioK (algebraMap ℚ K) tp steps a b q h ((isK₀LogForm_ofQ' _ _).2 hI))

theorem expRounds_qsC (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : ∀ (j : ℕ) M rhs a qs, below (b₀ + (j : K) * η₀) M rhs = some (a, qs) → ∀ q ∈ qs, P q)
    {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), expRounds η₀ b₀ below j S = some (S', qs) →
      ∀ q ∈ qs, P q
  | 0, S, S', qs, h => by
    simp only [expRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | j + 1, S, S', qs, h => by
    simp only [expRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb _ _ _ _ _ ha q hq
    · exact expRounds_qsC η₀ b₀ below hb j _ S'' r hrest q hq

theorem primRounds_qsC (η₀ b₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : ∀ M rhs a qs, below b₀ M rhs = some (a, qs) → ∀ q ∈ qs, P q) {m : ℕ} :
    ∀ (j : ℕ) (S S' : LStateX K m) (qs : List Q), primRounds η₀ b₀ below j S = some (S', qs) →
      ∀ q ∈ qs, P q
  | 0, S, S', qs, h => by
    simp only [primRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | j + 1, S, S', qs, h => by
    simp only [primRounds] at h
    split at h
    · cases h
    rename_i a qs₀ ha
    split_ifs at h with hc
    obtain ⟨⟨S'', r⟩, hrest, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb _ _ _ _ ha q hq
    · exact primRounds_qsC η₀ b₀ below hb j _ S'' r hrest q hq

/-- The rounds' coefficient over `K₀`: `b₀ = b(0)` at the end of the step list has `K₀`-log form in
`K(t)` (as the constant `Frac.C b₀`) when `ci.b/ci.a` does. -/
theorem coreG_b0K {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (κ : Kind) (η₀ : K) {m : ℕ}
    (ci : CoreIn K m) (ha0 : ci.a ≠ 0)
    (hok : stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true)
    (h1 : (cFin κ η₀ ci).1 = 1) (h0 : (cFin κ η₀ ci).2.1.natDegree = 0)
    (hrat : letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsK₀LogForm (Frac.C.comp ιK) (ofP ci.b / ofP ci.a)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
    IsK₀LogForm (Frac.C.comp ιK) (Frac.C ((cFin κ η₀ ci).2.1.coeff 0)) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  have hl : ci.a.leadingCoeff ≠ 0 := by
    rw [ne_eq, CompPoly.CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero]
    intro h; exact ha0 (CompPoly.CPolynomial.toPoly_injective (by rw [h, CompPoly.CPolynomial.toPoly_zero]))
  have hi : IsK₀LogForm (Frac.C.comp ιK) (ofP (cB ci) / ofP (cA ci)) := by
    simp only [cA, cB]
    rw [ofP_mul'', ofP_mul'', OracleSpec.ofP_C', mul_div_mul_right _ _
      ((map_ne_zero Frac.C).mpr (inv_ne_zero hl))]
    exact hrat
  have he := stepsEnd_ratioK ιK (κ.tp η₀) _ _ _ _ hok hi
  change IsK₀LogForm (Frac.C.comp ιK) (ofP (cFin κ η₀ ci).2.1 / ofP (cFin κ η₀ ci).1) at he
  have hC : (cFin κ η₀ ci).2.1 = CompPoly.CPolynomial.C ((cFin κ η₀ ci).2.1.coeff 0) := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.natDegree_toPoly] at h0
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.eq_C_of_natDegree_eq_zero h0,
      CompPoly.CPolynomial.coeff_toPoly]
  have h1' : (1 : Poly K) = CompPoly.CPolynomial.C 1 := CompPoly.CPolynomial.toPoly_injective (by
    rw [CompPoly.CPolynomial.toPoly_one, CompPoly.CPolynomial.C_toPoly, map_one])
  rw [h1, hC, OracleSpec.ofP_C', h1', OracleSpec.ofP_C', map_one, div_one] at he
  exact he


/-- The rounds' coefficient: `b₀ = b(0)` at the end of the step list has ℚ-log form in `K(t)`
(as the constant `Frac.C b₀`) when `ci.b/ci.a` does. -/
theorem coreG_b0 (κ : Kind) (η₀ : K) {m : ℕ} (ci : CoreIn K m) (ha0 : ci.a ≠ 0)
    (hok : stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true)
    (h1 : (cFin κ η₀ ci).1 = 1) (h0 : (cFin κ η₀ ci).2.1.natDegree = 0)
    (hrat : letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsQLogForm (ofP ci.b / ofP ci.a)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
    IsQLogForm (Frac.C ((cFin κ η₀ ci).2.1.coeff 0)) := by
  letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  exact (isK₀LogForm_ofQ' _ _).1 (coreG_b0K (algebraMap ℚ K) κ η₀ ci ha0 hok h1 h0
    ((isK₀LogForm_ofQ' _ _).2 hrat))

/-- **`coreG` with `K₀`-log coefficients.** If `ci.b/ci.a` has `K₀`-log form in `K(t)` and
constants of `K₀`-log form in `K(t)` give coefficients satisfying `Cb`, every question of `coreG`
comes from a call of `below` with a coefficient satisfying `Cb`. -/
theorem coreG_qsK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Cb : K → Prop)
    (hb : ∀ b' M rhs a qs, Cb b' → below b' M rhs = some (a, qs) → ∀ q ∈ qs, P q)
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (a : ParamRdeAns (Frac K) m) (qs : List Q) (h : coreG κ η₀ below f g ci = some (a, qs))
    (hrat : letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsK₀LogForm (Frac.C.comp ιK) (ofP ci.b / ofP ci.a))
    (hC : ∀ c : K, (letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsK₀LogForm (Frac.C.comp ιK) (Frac.C c)) → ∀ j : ℕ, Cb (c + (j : K) * (match κ with
        | .exp => η₀
        | .prim => 0))) :
    ∀ q ∈ qs, P q := by
  obtain ⟨ha0, -, hok, hfin, S, hR, -⟩ := coreG_eq_some κ η₀ ci below f g a qs h
  unfold cRounds at hR
  split_ifs at hR with hn hd
  · cases hR; simp
  · cases hR; simp
  · have h1 : (cFin κ η₀ ci).1 = 1 := by
      by_contra hne; exact hfin ⟨hne, not_lt.mp hn⟩
    have h0 : (cFin κ η₀ ci).2.1.natDegree = 0 := Nat.eq_zero_of_not_pos hd
    have hb0 := hC _ (coreG_b0K ιK κ η₀ ci ha0 hok h1 h0 hrat)
    cases κ with
    | exp =>
      exact expRounds_qsC P η₀ _ below (fun j M rhs a qs h => hb _ M rhs a qs (hb0 j) h)
        _ _ S qs hR
    | prim =>
      exact primRounds_qsC P η₀ _ below
        (fun M rhs a qs h => hb _ M rhs a qs (by simpa using hb0 0) h) _ _ S qs hR

/-- **`coreG` with ℚ-log coefficients.** If `ci.b/ci.a` has ℚ-log form in `K(t)` and constants of
ℚ-log form in `K(t)` give coefficients satisfying `Cb`, every question of `coreG` comes from a
call of `below` with a coefficient satisfying `Cb`. -/
theorem coreG_qsQ (κ : Kind) (η₀ : K)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q)) (Cb : K → Prop)
    (hb : ∀ b' M rhs a qs, Cb b' → below b' M rhs = some (a, qs) → ∀ q ∈ qs, P q)
    {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (ci : CoreIn K m)
    (a : ParamRdeAns (Frac K) m) (qs : List Q) (h : coreG κ η₀ below f g ci = some (a, qs))
    (hrat : letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsQLogForm (ofP ci.b / ofP ci.a))
    (hC : ∀ c : K, (letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsQLogForm (Frac.C c)) → ∀ j : ℕ, Cb (c + (j : K) * (match κ with
        | .exp => η₀
        | .prim => 0))) :
    ∀ q ∈ qs, P q := by
  letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  cases κ <;> exact coreG_qsK P (algebraMap ℚ K) _ η₀ below Cb hb f g ci a qs h
    ((isK₀LogForm_ofQ' _ _).2 hrat) (fun c hc j => hC c ((isK₀LogForm_ofQ' _ _).1 hc) j)

/-- **`viaWeak` keeps `K₀`-log coefficients**: `f − Dq/q`. -/
theorem viaWeak_qsK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hs : ∀ (f' : Frac K) (m : ℕ) (g' : Fin m → Frac K) a qs,
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsK₀LogForm (Frac.C.comp ιK) f') →
      solve f' g' = some (a, qs) → ∀ q ∈ qs, P q)
    (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsK₀LogForm (Frac.C.comp ιK) f)
    {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) : ∀ q ∈ qs, P q := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  obtain ⟨a₀, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := viaWeak_questions tp q solve f g a qs h
  · exact hs _ _ _ _ _ hf h1
  · refine hs _ _ _ _ _ ?_ h1
    by_cases hq : ofP q = 0
    · rw [hq, div_zero, sub_zero]; exact hf
    · exact hf.sub_logDeriv hq

/-- **`viaWeak` keeps ℚ-log coefficients**: `f − Dq/q`. -/
theorem viaWeak_qsQ (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (hs : ∀ (f' : Frac K) (m : ℕ) (g' : Fin m → Frac K) a qs,
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm f') →
      solve f' g' = some (a, qs) → ∀ q ∈ qs, P q)
    (f : Frac K) (hf : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm f)
    {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) : ∀ q ∈ qs, P q := by
  letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
  exact viaWeak_qsK P (algebraMap ℚ K) tp q solve
    (fun f' m g' a qs hf' h => hs f' m g' a qs ((isK₀LogForm_ofQ' _ _).1 hf') h)
    f ((isK₀LogForm_ofQ' _ _).2 hf) g a qs h

section Prim
open Polynomial
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "τ" => CompPoly.CPolynomial.toPoly

/-- `paramPrimX0`'s core entry ratio: `B/A = f − Dh/h` (`ppA = den·h`, `ppB = h·num − den·Dh`). -/
theorem pp_ratio (η₀ : K) {m : ℕ} (f : Frac K) (g : Fin m → Frac K) (hh : ppH f g ≠ 0) :
    ofP (ppB η₀ f g) / ofP (ppA f g) =
      f - Frac.derivation (CompPoly.CPolynomial.C η₀) (ofP (ppH f g)) / ofP (ppH f g) := by
  apply Frac.toRFHom_injective
  rw [map_sub, map_div₀, map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, Frac.toRFHom_apply,
    Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, toRF_ofP, toRF_derivC, toRF_ofP]
  have hBd : ppB η₀ f g = ppH f g * f.1.num -
      f.1.den * Poly.polyDM (CompPoly.CPolynomial.C η₀) (ppH f g) := rfl
  have hAd : ppA f g = f.1.den * ppH f g := rfl
  have hpd : ∀ p : Poly K, ι (τ (Poly.polyDM (CompPoly.CPolynomial.C η₀) p)) =
      monomialDerivation (ι (C η₀)) (ι (τ p)) := by
    intro p
    rw [Poly.toPoly_polyDM, CompPoly.CPolynomial.C_toPoly,
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
  have hh' : τ (ppH f g) ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr hh
  have hden : τ f.1.den ≠ 0 :=
    (CompPoly.CPolynomial.toPoly_eq_zero_iff _).not.mpr f.1.den_ne_zero
  have hfr : Frac.toRF f = ι (τ f.1.num) / ι (τ f.1.den) := by
    rw [Frac.toRF, RatFn.toRatFunc_def]
  have hD' : ι (τ f.1.den) ≠ 0 := RatFunc.algebraMap_ne_zero hden
  have hH' : ι (τ (ppH f g)) ≠ 0 := RatFunc.algebraMap_ne_zero hh'
  rw [hfr, ← hpd, hBd, hAd, CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_mul, map_sub, map_mul, map_mul,
    map_mul]
  field_simp

/-- **`paramPrimX0` with a `K₀`-log coefficient**: LimitedIntegrate's questions (any arguments),
P9b's on `r₁` (`K₀`-log form by `ppR1_k0log`), and the core's (the rounds' `b₀`, by `hdesc`). -/
theorem paramPrimX0_qsK {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (hι : ∀ c, (ιK c)′ = 0)
    (η₀ : K) (hη : IsK₀LogForm ιK η₀)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ c : K₀, a = Frac.C (ιK c))
    (hdesc : ∀ c : K, (letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩; IsK₀LogForm (Frac.C.comp ιK) (Frac.C c)) →
      IsK₀LogForm ιK c)
    (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β r qs, li α β = some (r, qs) → ∀ q ∈ qs, P q)
    (ld : K → Option (LogDerivAns K × List Q))
    (hld : ∀ α r qs, IsK₀LogForm ιK α → ld α = some (r, qs) → ∀ q ∈ qs, P q)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : ∀ b' M rhs a qs, IsK₀LogForm ιK b' → below b' M rhs = some (a, qs) → ∀ q ∈ qs, P q)
    (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsK₀LogForm (Frac.C.comp ιK) f)
    {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : paramPrimX0 η₀ li ld below f g = some (a, qs)) : ∀ q ∈ qs, P q := by
  obtain ⟨hh, ans1, q1, ansL, qL, ans2, q2, r, h1, hL, h2, hr, -, rfl⟩ :=
    paramPrimX0_eq_some η₀ f g li ld below a qs h
  have hq1 : ∀ q ∈ q1, P q := by
    unfold ppO1 at h1
    split_ifs at h1
    · exact intLimFrom_qs P li hli _ _ _ _ h1
    · cases h1; simp
  have hqL : ∀ q ∈ qL, P q := by
    unfold ppOL at hL
    split_ifs at hL with hbd
    · exact hld _ _ _ (ppR1_k0log ιK hι η₀ hη f g hreg hf hbd) hL
    · cases hL; simp
  have hq2 : ∀ q ∈ q2, P q := by
    cases ansL with
    | yes z =>
      unfold ppO2 at h2
      dsimp only at h2
      split_ifs at h2
      exact intLimFrom_qs P li hli _ _ _ _ h2
    | no => cases h2; simp
  have hqr : ∀ q ∈ r.2, P q := by
    refine coreG_qsK P ιK Kind.prim η₀ below (IsK₀LogForm ιK) hb f g _ r.1 r.2 hr ?_ ?_
    · letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      show IsK₀LogForm (Frac.C.comp ιK) (ofP (ppB η₀ f g) / ofP (ppA f g))
      rw [pp_ratio η₀ f g hh]
      exact hf.sub_logDeriv (ofP_ne_zero_of hh)
    · intro c hc j
      simpa using hdesc c hc
  intro q hq
  simp only [List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact hq1 q hq
  · exact hqL q hq
  · exact hq2 q hq
  · exact hqr q hq

/-- **`paramPrimX0` with a ℚ-log coefficient**: LimitedIntegrate's questions (any arguments), P9b's
on `r₁` (ℚ-log form by K1-L7), and the core's (the rounds' `b₀`, by `hdesc`). -/
theorem paramPrimX0_qsQ (η₀ : K) (hη : IsQLogForm η₀)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))
    (hdesc : ∀ c : K, (letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩; IsQLogForm (Frac.C c)) → IsQLogForm c)
    (li : K → K → Option (LIAnswer K × List Q))
    (hli : ∀ α β r qs, li α β = some (r, qs) → ∀ q ∈ qs, P q)
    (ld : K → Option (LogDerivAns K × List Q))
    (hld : ∀ α r qs, IsQLogForm α → ld α = some (r, qs) → ∀ q ∈ qs, P q)
    (below : K → (M : ℕ) → (Fin M → K) → Option (ParamRdeAns K M × List Q))
    (hb : ∀ b' M rhs a qs, IsQLogForm b' → below b' M rhs = some (a, qs) → ∀ q ∈ qs, P q)
    (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : paramPrimX0 η₀ li ld below f g = some (a, qs)) : ∀ q ∈ qs, P q := by
  letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  refine paramPrimX0_qsK P (algebraMap ℚ K) (fun c => deriv_ratCast c) η₀
    ((isK₀LogForm_ofQ η₀).2 hη) (fun x hx => ?_)
    (fun c hc => (isK₀LogForm_ofQ c).2 (hdesc c ((isK₀LogForm_ofQ' _ _).1 hc)))
    li hli ld (fun α r qs hα h' => hld α r qs ((isK₀LogForm_ofQ α).1 hα) h')
    below (fun b' M rhs a' qs' hb' h' => hb b' M rhs a' qs' ((isK₀LogForm_ofQ b').1 hb') h')
    f ((isK₀LogForm_ofQ' _ f).2 hf) g a qs h
  obtain ⟨q, rfl⟩ := hreg x hx
  exact ⟨q, by rw [eq_ratCast (algebraMap ℚ K), map_ratCast]⟩

end Prim

end Core

/-! ## The level helpers -/

section Levels
open Polynomial
variable {n : ℕ}

/-- Back from the model: ℚ-log form of `toRF y` (for `Dt = η₀·t`) gives it for `y`. -/
theorem qlog_of_toRF_X {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] (η₀ : K) (y : Frac K)
    (h : letI : Differential (RatFunc K) :=
      ⟨monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X))⟩; IsQLogForm (Frac.toRF y)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    IsQLogForm y := by
  letI dR : Differential (RatFunc K) :=
    ⟨monomialDerivation (algebraMap K[X] (RatFunc K) (C η₀ * X))⟩
  letI : Differential (Frac K) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
  have hφ : ∀ z : RatFunc K, Frac.toRFEquiv.symm.toRingHom z′ =
      (Frac.toRFEquiv.symm.toRingHom z)′ := by
    intro z
    obtain ⟨w, rfl⟩ := Frac.toRFEquiv.surjective z
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    apply Frac.toRFEquiv.injective
    rw [RingEquiv.apply_symm_apply, Frac.toRFEquiv_apply, Frac.toRFEquiv_apply]
    exact (toRF_derivX η₀ w).symm
  have := IsQLogForm.map Frac.toRFEquiv.symm.toRingHom hφ h
  have e : Frac.toRFEquiv.symm.toRingHom (Frac.toRF y) = y := Frac.toRFEquiv.symm_apply_apply y
  rwa [e] at this

/-- At an exp level, a constant of ℚ-log form in `K(t)` has it in `K`, and so does `c + j·Db₀`. -/
theorem qlog_const_exp (T' : Tower n) (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (c : Lvl n)
    (hc : letI : Differential (Lvl n) := ⟨T'.D⟩
      letI : Differential (Frac (Lvl n)) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)⟩
      IsQLogForm (Frac.C c)) (j : ℕ) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm (c + (j : Lvl n) * T'.D b0) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hη := OracleSpec.not_radical_of_regular_exp T' b0 hreg
  letI dR : Differential (RatFunc (Lvl n)) :=
    ⟨monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C (T'.D b0) * X))⟩
  have hm : IsQLogForm (Frac.toRF (Frac.C c)) :=
    @IsQLogForm.map (Frac (Lvl n)) _ ⟨Frac.derivation _⟩ _ _ _ Frac.toRFHom
      (fun y => toRF_derivX (T'.D b0) y) _ hc
  rw [Frac.toRF_C, ← RatFunc.algebraMap_C] at hm
  obtain ⟨h0, hv⟩ := ev0_const c
  have hq := ev0_qlog (T'.D b0) hη (IsQLogForm.deriv b0) _ hm h0
  rw [hv] at hq
  have hj := (IsQLogForm.deriv b0).qsmul (j : ℚ)
  rw [Rat.cast_natCast] at hj
  exact hq.add hj

theorem ofP_neg' {K : Type} [Field K] [DecidableEq K] [Differential K] (p : Poly K) :
    ofP (-p) = -ofP p := by
  have := ofP_add'' (-p) p
  rw [neg_add_cancel, OracleSpec.ofP_zero'] at this
  linear_combination -this

/-- `liReduceExp`'s ratio `b/a = −Dh_n/h_n − k·η₀` has ℚ-log form. -/
theorem liReduceExp_ratio (T' : Tower n) (b0 : Lvl n) {m : ℕ} (g : Fin m → Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    letI : Differential (Frac (Lvl n)) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)⟩
    IsQLogForm (ofP (liReduceExp (T'.D b0) g).b / ofP (liReduceExp (T'.D b0) g).a) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  letI : Differential (Frac (Lvl n)) :=
    ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)⟩
  set hn := (liReduceExp (T'.D b0) g).a
  set k := Finset.univ.sup fun i => ordX (g i).1.den
  have hb : (liReduceExp (T'.D b0) g).b =
      -(Poly.polyDM (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) hn +
        CompPoly.CPolynomial.C ((k : Lvl n) * T'.D b0) * hn) := rfl
  by_cases h0 : ofP hn = 0
  · rw [h0, div_zero]; simpa using IsQLogForm.deriv (0 : Frac (Lvl n))
  rw [hb, ofP_neg', ofP_add'', ofP_polyDM'', ofP_mul'', OracleSpec.ofP_C']
  have e : -(Frac.derivation (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofP hn) +
      Frac.C ((k : Lvl n) * T'.D b0) * ofP hn) / ofP hn =
      ((-1 : ℚ) : Frac (Lvl n)) * ((ofP hn)′ / ofP hn) +
        ((-(k : ℚ) : ℚ) : Frac (Lvl n)) * (Frac.C b0)′ := by
    have hC : (Frac.C b0)′ = Frac.C (T'.D b0) := Frac.derivation_C _ b0
    rw [hC, map_mul, map_natCast]
    push_cast
    field_simp
    exact neg_add _ _
  rw [e]
  exact (IsQLogForm.logDeriv (-1) h0).add ((IsQLogForm.deriv _).qsmul _)

end Levels

/-! ## The drivers on a regular tower -/

section Drivers
open Polynomial
variable {n : ℕ} (orc : ElemOracleFam)

set_option maxHeartbeats 2000000 in
/-- **`paramExpX0` with a ℚ-log coefficient**: its questions (K1-L4, K1-L5) and the core's
(the rounds' `b₀ + j·η₀`) have ℚ-log form, given the level below's `param` does. -/
theorem paramExpX0_qlog (T' : Tower n) (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (below : BelowP T')
    (hb : ∀ b' M rhs a qs, (letI : Differential (Lvl n) := ⟨T'.D⟩; IsQLogForm b') →
      below b' M rhs = some (a, qs) → ∀ q ∈ qs, q.QLog)
    (f : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    {M : ℕ} (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Frac (Lvl n)) M)
    (qs : List (PLDQ (T'.snoc (.exp b0)))) (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    ∀ q ∈ qs, q.QLog := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  unfold paramExpX0 at h
  split at h
  · cases h
  rename_i F hF
  split at h
  · cases h
  rename_i nS qs₁ hsd
  dsimp only at h
  split at h
  · cases h
  rename_i nD qs₂ hbd
  obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
  cases hre
  intro q hq
  simp only [List.mem_append, List.mem_map] at hq
  rcases hq with (hq | hq) | ⟨q₀, hq₀, rfl⟩
  · obtain ⟨α, hα, -, rfl⟩ := sdStage_questions orc T' b0 F hsd q hq
    exact (qlog_askAt T' b0 α _ _ _).mpr (alphaSD_qlog T' b0 hreg f g F hF hf α hα)
  · obtain ⟨α, hα, -, rfl⟩ := bdStage_questions orc T' b0 _ hbd q hq
    exact (qlog_askAt T' b0 α _ _ _).mpr (alphaDB_qlog T' b0 hreg f g F hF hf nS α hα)
  · refine (qlog_lift _ q₀).mpr ?_
    refine coreG_qsQ (fun q : PLDQ T' => q.QLog) Kind.exp (T'.D b0) below IsQLogForm hb _ _ _
      r.1 r.2 hr ?_ (fun c hc j => qlog_const_exp T' b0 hreg c hc j) q₀ hq₀
    obtain ⟨-, hQ⟩ := expBD_ratio_qlog T' b0 f g F hF hf nS
    apply qlog_of_toRF_X
    letI : Differential (RatFunc (Lvl n)) :=
      ⟨monomialDerivation (algebraMap (Lvl n)[X] (RatFunc (Lvl n)) (C (T'.D b0) * X))⟩
    show IsQLogForm (Frac.toRFHom (ofP (expBD T' b0 F nS).B / ofP (expBD T' b0 F nS).A))
    rw [map_div₀, Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, toRF_ofP, ← pm_id_eq,
      ← pm_id_eq]
    exact hQ

/-- What the drivers cite has ℚ-log form: `param` with a ℚ-log coefficient, LimitedIntegrate on
anything, P9b on a ℚ-log `α`. -/
def DrvQ {n : ℕ} (T : Tower n) : Prop :=
  (∀ f M g a qs, (letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm f) →
      (drvs orc T).param f M g = some (a, qs) → ∀ q ∈ qs, q.QLog) ∧
    (∀ f w r qs, (drvs orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.QLog) ∧
    (∀ α r qs, (letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm α) →
      logDeriv3 orc T α = some (r, qs) → ∀ q ∈ qs, q.QLog)

set_option maxHeartbeats 4000000 in
/-- **The drivers on a regular tower cite only ℚ-log questions** (`DrvQ`), by induction on the
tower. -/
theorem drvs_qlog : ∀ {n : ℕ} (T : Tower n), IsRegularTower T → DrvQ orc T
  | 0, .base, _ => by
    refine ⟨fun f M g a qs _ h => ?_, fun f w r qs h => ?_, fun α r qs _ h => ?_⟩
    · obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
    · cases h; simp
    · simp only [logDeriv3] at h
      obtain ⟨a', -, he⟩ := Option.map_eq_some_iff.mp h
      have hqs : qs = [] := (congrArg Prod.snd he).symm
      subst hqs; simp
  | _, .snoc T' (.log u hu), hreg => by
    obtain ⟨ih1, ih2, ih3⟩ := drvs_qlog T' hreg.of_snoc
    letI : Differential (Lvl _) := ⟨T'.D⟩
    have hη : IsQLogForm (T'.D u / u) := by
      have h1 := IsQLogForm.logDeriv (k := Lvl _) (1 : ℚ) hu
      rw [Rat.cast_one, one_mul] at h1
      exact h1
    have hparam : ∀ f M g a qs,
        (letI : Differential (Lvl (_ + 1)) := ⟨(T'.snoc (.log u hu)).D⟩; IsQLogForm f) →
        (drvs orc (T'.snoc (.log u hu))).param f M g = some (a, qs) → ∀ q ∈ qs, q.QLog := by
      intro f M g a qs hf h
      have h' : (paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
          (ofL f) (fun i => ofL (g i))).map (fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) =
            some (a, qs) := h
      obtain ⟨⟨ra, rq⟩, hr, hfr⟩ := Option.map_eq_some_iff.mp h'
      have hqs : qs = rq.map (PLDQ.lift (.log u hu)) := (congrArg Prod.snd hfr).symm
      subst hqs
      have e : paramPrimX (T'.D u / u) (drvs orc T').li (logDeriv3 orc T') (drvs orc T').param
          (ofL f) (fun i => ofL (g i)) = viaWeak (CompPoly.CPolynomial.C (T'.D u / u))
            (weakNormWitG (CompPoly.CPolynomial.C (T'.D u / u))
              (splitWit (CompPoly.CPolynomial.C (T'.D u / u))) (ofL f)).1
            (fun f' _ g' => paramPrimX0 (T'.D u / u) (drvs orc T').li (logDeriv3 orc T')
              (drvs orc T').param f' g') (ofL f) (fun i => ofL (g i)) := rfl
      rw [e] at hr
      intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      refine (qlog_lift _ q₀).mpr ?_
      refine viaWeak_qsQ (fun q : PLDQ T' => q.QLog) _ _ _ (fun f' m g' a' qs' hf' h'' => ?_)
        (ofL f) hf _ ra rq hr q₀ hq₀
      exact paramPrimX0_qsQ (fun q : PLDQ T' => q.QLog) (T'.D u / u) hη
        (fun a ha => hreg a ha) (fun c hc => qlog_log_descent T' u hu hreg c hc)
        _ (fun α β r qs h q hq => ih2 α β r qs h q hq)
        _ (fun α r qs hα h q hq => ih3 α r qs hα h q hq)
        _ (fun b' M rhs a qs hb' h q hq => ih1 b' M rhs a qs hb' h q hq) f' hf' g' a' qs' h''
    refine ⟨hparam, fun f w r qs h => ?_, fun α r qs hα h => ?_⟩
    · by_cases hL : T'.isLogB = true
      · have h' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
            else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
              some (r, qs) := h
        rw [if_pos hL] at h'
        cases h'; simp
      · have h' : liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) =
            some (r, qs) := by
          have h'' : (if T'.isLogB then some (limitedIntegrateX (T'.snoc (.log u hu)) f w, [])
              else liFromParam ((drvs orc (T'.snoc (.log u hu))).param 0 2 ![f, -w])) =
                some (r, qs) := h
          rwa [if_neg hL] at h''
        rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
        · simp
        · refine hparam 0 2 _ a qs ?_ ha
          letI : Differential (Lvl (_ + 1)) := ⟨(T'.snoc (.log u hu)).D⟩
          simpa using IsQLogForm.deriv (0 : Lvl (_ + 1))
    · simp only [logDeriv3] at h
      split at h
      · rename_i z₁ rp hs
        split_ifs at h with hd
        · cases h; simp
        · split at h
          · split_ifs at h; cases h; simp
          · rename_i qs' hb
            cases h
            intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            refine (qlog_lift _ q₀).mpr (ih3 _ _ _ ?_ hb q₀ hq₀)
            -- `α − Dz₁/z₁ = r₀` is a constant of ℚ-log form, so `r₀` descends
            obtain ⟨hz, hrz⟩ := OracleSpec.stripG_some (CompPoly.CPolynomial.C (T'.D u / u))
              (α := ofL α) hs
            have hα' : @IsQLogForm (Frac (Lvl _)) _
                ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩ (ofL α) := hα
            have hq : @IsQLogForm (Frac (Lvl _)) _
                ⟨Frac.derivation (CompPoly.CPolynomial.C (T'.D u / u))⟩ (ofP rp) := by
              rw [← hrz]
              exact @IsQLogForm.sub_logDeriv (Frac (Lvl _)) _ ⟨Frac.derivation _⟩ _ _ _ hα' hz
            have hrC : rp = CompPoly.CPolynomial.C (rp.coeff 0) := by
              apply CompPoly.CPolynomial.toPoly_injective
              have h0 : (CompPoly.CPolynomial.toPoly rp).natDegree = 0 := by
                rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact not_not.mp hd
              rw [CompPoly.CPolynomial.C_toPoly, Polynomial.eq_C_of_natDegree_eq_zero h0,
                CompPoly.CPolynomial.coeff_toPoly]
            rw [hrC, OracleSpec.ofP_C'] at hq
            exact qlog_log_descent T' u hu hreg _ hq
          · cases h
      · cases h; simp
      · cases h
  | _, .snoc T' (.exp b0), hreg => by
    have ih1 := (drvs_qlog T' hreg.of_snoc).1
    letI : Differential (Lvl _) := ⟨T'.D⟩
    refine ⟨fun f M g a qs hf h => ?_, fun f w r qs h => ?_, fun α r qs hα h => ?_⟩
    · have h' : paramExpX orc T' b0 (drvs orc T').param f g = some (a, qs) := h
      rw [paramExpX_eq] at h'
      intro q hq
      refine viaWeak_qsQ (fun q => PLDQ.QLog q) _ _ _ (fun f' m g' a' qs' hf' h'' => ?_) _ hf
        _ a qs h' q hq
      exact paramExpX0_qlog orc T' b0 hreg _ ih1 _ hf' _ a' qs' h''
    · have h' : liFromParam (n := _ + 1)
          ((paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w]).map
            fun r => (r.1, r.2.map (PLDQ.lift (.exp b0)))) = some (r, qs) := h
      rcases liFromParam_qs _ r qs h' with rfl | ⟨a, ha⟩
      · simp
      · intro q hq
        rcases hx : paramExpLI (T'.D b0) (drvs orc T').param (m := 2) ![ofL f, -ofL w] with
          _ | ⟨a', qs'⟩
        · rw [hx] at ha; cases ha
        · rw [hx] at ha
          have hqs : qs = qs'.map (PLDQ.lift (.exp b0)) :=
            (congrArg Prod.snd (Option.some.inj ha)).symm
          subst hqs
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          refine (qlog_lift _ q₀).mpr ?_
          exact coreG_qsQ (fun q : PLDQ T' => q.QLog) Kind.exp (T'.D b0) _ IsQLogForm ih1 _ _ _
            a' qs' hx (liReduceExp_ratio T' b0 _)
            (fun c hc j => qlog_const_exp T' b0 hreg c hc j) q₀ hq₀
    · intro q hq
      obtain ⟨α₀, hα₀, -, rfl⟩ := logDeriv3_exp_questions orc T' b0 α r qs h q hq
      exact (qlog_askAt T' b0 α₀ _ _ _).mpr (ldAlpha0_qlog T' b0 hreg α hα α₀ hα₀)

end Drivers

/-! ## The run -/

section RunAll

set_option maxHeartbeats 4000000 in
/-- **Every question `runUW` cites on a regular tower has ℚ-log form**, for every `f` and every
oracle family (the P11a sites by K3's `runUW_ga`'s route, the P11b sites by `drvs_qlog`). -/
theorem runUW_qlog_all (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    ∀ (f : Lvl n) (qs : List (PLDQ T)), runUW orc T f = .undecided qs → ∀ q ∈ qs, q.QLog
  | 0, .base, _, f, qs, h => absurd h (ofRunResG_NU _ _)
  | _, .snoc T' (.log u hu), hreg, f, qs, h => by
    have h' : (if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f)
        else stepLogW T' u hu (drvs orc T').li (runUW orc T') f) = .undecided qs := h
    split_ifs at h' with hL
    · exact absurd h' (ofRunResG_NU _ _)
    let _ : Differential (Lvl _) := ⟨T'.D⟩
    obtain ⟨v₀, logs, roots, p, -, qs₀, rfl, hip⟩ :=
      stepLogW_undec_cases T' u hu (drvs orc T').li (runUW orc T') f qs h'
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    refine (qlog_lift _ q₀).mpr ?_
    rcases hip with hip | ⟨a₀, acc, -, hd⟩
    · obtain ⟨lc, hlc⟩ := ippLoop3_qs _ _ _ _ _ qs₀ hip
      exact (drvs_qlog orc T' hreg.of_snoc).2.1 _ _ _ _ hlc q₀ hq₀
    · exact runUW_qlog_all orc T' hreg.of_snoc a₀ qs₀ hd q₀ hq₀
  | _, .snoc T' (.exp b0), hreg, f, qs, h => by
    have h' : (if (T'.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T'.snoc (.exp b0)) f
        else stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f) =
          .undecided qs := h
    split_ifs at h' with hL
    · exact fun q hq => runUcoreWith_qlog orc _ hreg f qs h' q hq
    letI : Differential (Lvl _) := ⟨T'.D⟩
    have hrc : ∀ (g g' : Lvl _) qsi, IsQLogForm g →
        rdeFromParam (drvs orc T').param g g' = .undecided qsi → ∀ q ∈ qsi, q.QLog := by
      intro g g' qsi hg hqsi
      obtain ⟨-, a, ha⟩ := rdeFromParam_qs _ g g' qsi hqsi
      exact (drvs_qlog orc T' hreg.of_snoc).1 _ _ _ _ _ hg ha
    unfold stepExpR at h'
    simp only at h'
    split at h'
    · cases h'
    · cases h'
    rename_i v₀ logs roots s a _
    have hflat : ∀ q ∈ ((s.sort (· ≤ ·)).map (fun (i : ℤ) =>
        (i, rdeFromParam (drvs orc T').param (((i : ℤ) : Lvl _) * T'.D b0) (a i)))).flatMap
          (fun r => match r.2 with | .undecided qs => qs.map (PLDQ.lift (.exp b0)) | _ => []),
        q.QLog := by
      intro q hq
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      revert hqr
      generalize hro : rdeFromParam (drvs orc T').param (((i : ℤ) : Lvl _) * T'.D b0) (a i) = o
      cases o with
      | undecided qsi =>
        intro hqr
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hqr
        refine (qlog_lift _ q₀).mpr (hrc _ _ qsi ?_ hro q₀ hq₀)
        have hi := (IsQLogForm.deriv b0).qsmul (i : ℚ)
        rw [Rat.cast_intCast] at hi
        exact hi
      | _ => intro hqr; cases hqr
    split at h'
    · cases h'
    cases hd : runUW orc T' (a 0) with
    | internalError => rw [hd] at h'; cases h'
    | notYetImplemented => rw [hd] at h'; cases h'
    | no => rw [hd] at h'; cases h'
    | undecided qd =>
      rw [hd] at h'
      simp only at h'
      split_ifs at h'
      cases h'
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hflat q hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact (qlog_lift _ q₀).mpr (runUW_qlog_all orc T' hreg.of_snoc (a 0) qd hd q₀ hq₀)
    | int v' logs' roots' =>
      rw [hd] at h'
      simp only at h'
      split_ifs at h'
      cases h'
      exact hflat

end RunAll

/-! ## K1-S4–S6 and K1-S, the signed-off texts -/

section Run

variable (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
  (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs)

include hreg h

/-- **K1-S4.** -/
theorem runUW_qlog_pSpecialDenom : ∀ q ∈ qs, q.site = .pSpecialDenom → q.QLog :=
  fun q hq _ => runUW_qlog_all orc T hreg f qs h q hq
/-- **K1-S5.** -/
theorem runUW_qlog_pDegreeBound : ∀ q ∈ qs, q.site = .pDegreeBound → q.QLog :=
  fun q hq _ => runUW_qlog_all orc T hreg f qs h q hq
/-- **K1-S6.** -/
theorem runUW_qlog_logDeriv : ∀ q ∈ qs, q.site = .logDeriv → q.QLog :=
  fun q hq _ => runUW_qlog_all orc T hreg f qs h q hq

/-- **K1-S.** All sites (proved from K1-S1..S6: `Site` has exactly these six constructors). -/
theorem runUW_qlog : ∀ q ∈ qs, q.QLog := by
  intro q hq
  cases hs : q.site
  · exact runUW_qlog_specialDenom orc T hreg f qs h q hq hs
  · exact runUW_qlog_degreeBound orc T hreg f qs h q hq hs
  · exact runUW_qlog_cancel orc T hreg f qs h q hq hs
  · exact runUW_qlog_pSpecialDenom orc T hreg f qs h q hq hs
  · exact runUW_qlog_pDegreeBound orc T hreg f qs h q hq hs
  · exact runUW_qlog_logDeriv orc T hreg f qs h q hq hs

end Run

end Risch.QLog
