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

/-- The step list keeps `b/a` of ℚ-log form (in `K(t)`, `Dt = tp`). -/
theorem stepsEnd_ratio (tp : Poly K) {m : ℕ} :
    ∀ (steps : List (ChainStepX K m)) (a b : Poly K) (q : Fin m → Poly K),
      stepsOkX tp steps a b q = true →
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm (ofP b / ofP a)) →
      (letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
       IsQLogForm (ofP (stepsEndX tp steps a b q).2.1 / ofP (stepsEndX tp steps a b q).1))
  | [], a, b, q, _, hI => hI
  | .div G sq tq :: rest, a, b, q, h, hI => by
    let _ : Differential (Frac K) := ⟨Frac.derivation tp⟩
    simp only [stepsOkX, Bool.and_eq_true] at h
    obtain ⟨⟨hv, -⟩, hrest⟩ := h
    simp only [LIStepX.validX, GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at hv
    obtain ⟨⟨⟨⟨ha, hb⟩, -⟩, -⟩, ha0⟩ := hv
    apply stepsEnd_ratio tp rest G.qa G.qb sq hrest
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
    apply stepsEnd_ratio tp rest _ _ _ hrest
    rw [ofP_add'', ofP_polyDM'', add_div]
    have hl := IsQLogForm.logDeriv (k := Frac K) (1 : ℚ) (ofP_ne_zero_of ha0)
    rw [Rat.cast_one, one_mul] at hl
    exact hI.add hl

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

/-- The rounds' coefficient: `b₀ = b(0)` at the end of the step list has ℚ-log form in `K(t)`
(as the constant `Frac.C b₀`) when `ci.b/ci.a` does. -/
theorem coreG_b0 (κ : Kind) (η₀ : K) {m : ℕ} (ci : CoreIn K m) (ha0 : ci.a ≠ 0)
    (hok : stepsOkX (κ.tp η₀) (cSteps κ η₀ ci) (cA ci) (cB ci) (cQ ci) = true)
    (h1 : (cFin κ η₀ ci).1 = 1) (h0 : (cFin κ η₀ ci).2.1.natDegree = 0)
    (hrat : letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
      IsQLogForm (ofP ci.b / ofP ci.a)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
    IsQLogForm (Frac.C ((cFin κ η₀ ci).2.1.coeff 0)) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (κ.tp η₀)⟩
  have hl : ci.a.leadingCoeff ≠ 0 := by
    rw [ne_eq, CompPoly.CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff_eq_zero]
    intro h; exact ha0 (CompPoly.CPolynomial.toPoly_injective (by rw [h, CompPoly.CPolynomial.toPoly_zero]))
  have hi : IsQLogForm (ofP (cB ci) / ofP (cA ci)) := by
    simp only [cA, cB]
    rw [ofP_mul'', ofP_mul'', OracleSpec.ofP_C', mul_div_mul_right _ _
      ((map_ne_zero Frac.C).mpr (inv_ne_zero hl))]
    exact hrat
  have he := stepsEnd_ratio (κ.tp η₀) _ _ _ _ hok hi
  change IsQLogForm (ofP (cFin κ η₀ ci).2.1 / ofP (cFin κ η₀ ci).1) at he
  have hC : (cFin κ η₀ ci).2.1 = CompPoly.CPolynomial.C ((cFin κ η₀ ci).2.1.coeff 0) := by
    apply CompPoly.CPolynomial.toPoly_injective
    rw [CompPoly.CPolynomial.natDegree_toPoly] at h0
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.eq_C_of_natDegree_eq_zero h0,
      CompPoly.CPolynomial.coeff_toPoly]
  have h1' : (1 : Poly K) = CompPoly.CPolynomial.C 1 := CompPoly.CPolynomial.toPoly_injective (by
    rw [CompPoly.CPolynomial.toPoly_one, CompPoly.CPolynomial.C_toPoly, map_one])
  rw [h1, hC, OracleSpec.ofP_C', h1', OracleSpec.ofP_C', map_one, div_one] at he
  exact he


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
  obtain ⟨ha0, -, hok, hfin, S, hR, -⟩ := coreG_eq_some κ η₀ ci below f g a qs h
  unfold cRounds at hR
  split_ifs at hR with hn hd
  · cases hR; simp
  · cases hR; simp
  · have h1 : (cFin κ η₀ ci).1 = 1 := by
      by_contra hne; exact hfin ⟨hne, not_lt.mp hn⟩
    have h0 : (cFin κ η₀ ci).2.1.natDegree = 0 := Nat.eq_zero_of_not_pos hd
    have hb0 := hC _ (coreG_b0 κ η₀ ci ha0 hok h1 h0 hrat)
    cases κ with
    | exp =>
      exact expRounds_qsC P η₀ _ below (fun j M rhs a qs h => hb _ M rhs a qs (hb0 j) h)
        _ _ S qs hR
    | prim =>
      exact primRounds_qsC P η₀ _ below
        (fun M rhs a qs h => hb _ M rhs a qs (by simpa using hb0 0) h) _ _ S qs hR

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
  obtain ⟨a₀, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := viaWeak_questions tp q solve f g a qs h
  · exact hs _ _ _ _ _ hf h1
  · refine hs _ _ _ _ _ ?_ h1
    by_cases hq : ofP q = 0
    · rw [hq, div_zero, sub_zero]; exact hf
    · exact hf.sub_logDeriv hq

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
    · exact hld _ _ _ (ppR1_qlog η₀ hη f g hreg hf hbd) hL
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
    refine coreG_qsQ P Kind.prim η₀ below IsQLogForm hb f g _ r.1 r.2 hr ?_ ?_
    · letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      show IsQLogForm (ofP (ppB η₀ f g) / ofP (ppA f g))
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

end Prim

end Core

end Risch.QLog
