import Risch.Run.RunTotal
import Risch.Rde.NoCancel

/-!
# Certificate completeness: the run's own `int` answer passes S14′ (ADR 0005 P10c, Appendix I v2
§8, row 10; L-4)

`runX_int_check` (signed off; no log-tower or regularity hypothesis). By induction on the tower.
Each level's stages give `f = v₀′ + Σ logs + Σ roots + p` (`logStage_ok_eq`: the remainder entered
by `ippEntryX` is `p`); at level 0, `p = (∫p)′` (`deriv_polyIntQ`); at a log step, the IPP loop's
`done` gives `p = acc′ + a₀` (`ippLoop_done_eq`), and the level below's certificate for `a₀`, lifted
by `checkTowerIntegral_up`, completes the identity. The logs are nonzero by
`logPartB_logs_ne_zero` (with the sound reader `lvlToRat_sound`), the root sums pass by
`logStage_ok_cond`.
-/

namespace Risch.Run

open Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- A remainder entered by `ippEntryX` is its polynomial. -/
theorem eq_of_ippEntryX (rem : Frac K) (p : Poly K) (h : ippEntryX rem.1 = some p) :
    rem = Frac.mk (RatFn.ofPoly p) := by
  apply (psiF (RingHom.id K)).injective
  rw [psiF_apply, ippEntryX_some (RingHom.id K) rem.1 p h, psiF_mk, rm_ofPoly]

/-- A constant polynomial is its constant. -/
theorem mk_ofPoly_of_natDegree_zero (p : Poly K) (h0 : p.natDegree = 0) :
    Frac.mk (RatFn.ofPoly p) = Frac.C (p.coeff 0) := by
  apply (psiF (RingHom.id K)).injective
  rw [psiF_mk, rm_ofPoly, psiF_C, Polynomial.eq_C_of_natDegree_eq_zero
    (by rw [natDegree_pm]; exact h0 : (pm (RingHom.id K) p).natDegree = 0), coeff_pm,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- The IPP step on representatives subtracts the derivative of `q₀`. -/
theorem mk_ofPoly_ippNextX (η₀ : K) (p : Poly K) (b c : K) :
    Frac.mk (RatFn.ofPoly (ippNextX η₀ p b c)) = Frac.mk (RatFn.ofPoly p) -
      Frac.derivation (CompPoly.CPolynomial.C η₀) (Frac.mk (RatFn.ofPoly (ippQ0 p b c))) := by
  apply (psiF (RingHom.id K)).injective
  rw [map_sub, psiF_deriv (RingHom.id K) (fun _ => rfl) η₀, psiF_mk, psiF_mk, psiF_mk, rm_ofPoly,
    rm_ofPoly, rm_ofPoly, RingHom.id_apply, ← RatFunc.algebraMap_C, monomialDerivation_ι, ← map_sub]
  congr 1
  show pm _ (p - Poly.polyDM (CompPoly.CPolynomial.C η₀) (ippQ0 p b c)) = _
  rw [pm_sub, pm_polyDM (RingHom.id K) (fun _ => rfl), pm_C, RingHom.id_apply]

/-- **The IPP loop's `done`**: `p + acc₀′ = acc′ + a₀`. -/
theorem ippLoop_done_eq (η₀ : K) (LI : K → LIAnswer K) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (a₀ : K) (acc' : Frac K),
      ippLoop η₀ LI fuel p acc = .done a₀ acc' →
      Frac.mk (RatFn.ofPoly p) + Frac.derivation (CompPoly.CPolynomial.C η₀) acc =
        Frac.derivation (CompPoly.CPolynomial.C η₀) acc' + Frac.C a₀
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, p, acc, a₀, acc', h => by
    unfold ippLoop at h
    split_ifs at h with h0
    · cases h
      rw [mk_ofPoly_of_natDegree_zero p h0, add_comm]
    · split at h
      · split_ifs at h
        have ih := ippLoop_done_eq η₀ LI fuel _ _ a₀ acc' h
        rw [← ih, mk_ofPoly_ippNextX, map_add]
        ring
      · cases h
      · cases h

end Generic

section Stage

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]

/-- What an `ok` answer of the stages records. **P11.13 item 4:** the log part comes from the
proved producer `logPartB` or from the accepted fast path `logPartF`. -/
theorem logStage_ok_data [FastResultant K] (η₀ : K) (f : Frac K) {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {p : Poly K} (h : logStage η₀ f = .ok v₀ logs roots p) :
    (logPartB η₀ (fun R => [R]) (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2 = some (logs, roots) ∨
      logPartF η₀ (fun R => [R]) (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2 = some (logs, roots)) ∧
      v₀ = Frac.mk (RatFn.hermiteReduceM (CompPoly.CPolynomial.C η₀) f.1).1 ∧
      ippEntryX (logRem η₀ f logs roots).1 = some p := by
  unfold logStage logStageB at h
  simp only at h
  split_ifs at h with hc
  split at h
  · rename_i r hF
    obtain ⟨logs', roots', p', rfl, hpF, -, hp'⟩ := logStageFast_spec _ _ _ _ hF
    cases h
    exact ⟨Or.inr hpF, rfl, hp'⟩
  unfold logStageTail at h
  simp only at h
  split at h
  · cases h
  · rename_i logs' roots' hp
    split_ifs at h with hr
    split at h
    · cases h
    · rename_i p' hp'
      cases h
      exact ⟨Or.inl hp, rfl, hp'⟩

/-- The rational logs of an `ok` answer have `c ≠ 0`, `u ≠ 0` (either producer). -/
theorem logStage_ok_logs_ne_zero [FastResultant K]
    (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K)) (η₀ : K) (f : Frac K)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs roots p) : ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  rcases (logStage_ok_data η₀ f h).1 with hp | hp
  · exact logPartB_logs_ne_zero hread η₀ f _ logs roots hp
  · exact logPartF_logs_ne_zero hread η₀ f _ logs roots hp

/-- **The stages' identity**: `f = v₀′ + Σ logs + Σ roots + p`. -/
theorem logStage_ok_eq [FastResultant K] (η₀ : K) (f : Frac K) {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {p : Poly K} (h : logStage η₀ f = .ok v₀ logs roots p) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    f = v₀′ + (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum +
      (roots.map contribG).sum + Frac.mk (RatFn.ofPoly p) := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  obtain ⟨-, hv, he⟩ := logStage_ok_data η₀ f h
  have e := eq_of_ippEntryX _ p he
  unfold logRem at e
  simp only at e
  subst hv
  rw [← e]
  ring

/-- The decomposition of a level's `int` answer. -/
theorem stepRunG_int [FastResultant K] (η₀ : K) (LI : K → LIAnswer K) (down : K → RunResG K) (f : Frac K)
    {v : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))}
    (h : stepRunG η₀ LI down f = .int v logs roots) :
    ∃ v₀ logs₀ roots₀ p a₀ acc v' logs' roots',
      logStage η₀ f = .ok v₀ logs₀ roots₀ p ∧ ippLoop η₀ LI (p.natDegree + 1) p 0 = .done a₀ acc ∧
      down a₀ = .int v' logs' roots' ∧ v = v₀ + acc + Frac.C v' ∧
      logs = logs₀ ++ logs'.map (fun cu => (cu.1, Frac.C cu.2)) ∧
      roots = roots₀ ++ roots'.map (RootSumG.map Frac.C) := by
  unfold stepRunG at h
  cases hs : logStage η₀ f with
  | no => rw [hs] at h; cases h
  | err => rw [hs] at h; cases h
  | ok v₀ logs₀ roots₀ p =>
    rw [hs] at h
    simp only at h
    cases hl : ippLoop η₀ LI (p.natDegree + 1) p 0 with
    | no => rw [hl] at h; cases h
    | err => rw [hl] at h; cases h
    | done a₀ acc =>
      rw [hl] at h
      simp only at h
      cases hd : down a₀ with
      | int v' logs' roots' =>
        rw [hd] at h
        cases h
        exact ⟨_, _, _, _, _, _, _, _, _, rfl, hl, hd, rfl, rfl, rfl⟩
      | no => rw [hd] at h; cases h
      | internalError => rw [hd] at h; cases h
      | notYetImplemented => rw [hd] at h; cases h

/-- **A level with the polynomial part integrated** (the base shape): if `w′ = p`, then
`f = (v₀ + w)′ + Σ logs + Σ roots`. -/
theorem logStage_ok_eq_int [FastResultant K] (η₀ : K) (f : Frac K) {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {p : Poly K} (h : logStage η₀ f = .ok v₀ logs roots p)
    (w : Frac K) (hw : Frac.derivation (CompPoly.CPolynomial.C η₀) w = Frac.mk (RatFn.ofPoly p)) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    f = (v₀ + w)′ + (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum +
      (roots.map contribG).sum := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  have e := logStage_ok_eq η₀ f h
  have hw' : w′ = Frac.mk (RatFn.ofPoly p) := hw
  rw [map_add, hw']
  conv_lhs => rw [e]
  ring

/-- **A log level's identity**, given the level below's identity for every `int` answer of
`down`. -/
theorem stepRunG_int_eq [FastResultant K] (η₀ : K) (LI : K → LIAnswer K) (down : K → RunResG K) (f : Frac K)
    {v : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))}
    (h : stepRunG η₀ LI down f = .int v logs roots)
    (hdown : ∀ a₀ v' logs' roots', down a₀ = .int v' logs' roots' →
      letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      Frac.C a₀ = (Frac.C v')′ +
        ((logs'.map fun cu => (cu.1, Frac.C cu.2)).map
          fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum +
        ((roots'.map (RootSumG.map Frac.C)).map contribG).sum) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    f = v′ + (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum +
      (roots.map contribG).sum := by
  let _ : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
  obtain ⟨v₀, logs₀, roots₀, p, a₀, acc, v', logs', roots', hs, hl, hd, rfl, rfl, rfl⟩ :=
    stepRunG_int η₀ LI down f h
  have e1 := logStage_ok_eq η₀ f hs
  have e2 := ippLoop_done_eq η₀ LI _ p 0 a₀ acc hl
  rw [map_zero, add_zero] at e2
  have e2' : Frac.mk (RatFn.ofPoly p) = acc′ + Frac.C a₀ := e2
  have e3 := hdown a₀ v' logs' roots' hd
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, map_add, map_add]
  conv_lhs => rw [e1, e2', e3]
  ring

end Stage

section Base

/-- `polyIntQ` integrates `p` (`d/dx`). -/
theorem derivative_polyIntQ (p : Poly ℚ) :
    derivative (CompPoly.CPolynomial.toPoly (polyIntQ p)) = CompPoly.CPolynomial.toPoly p := by
  ext i
  have hz : ∀ j, p.natDegree < j → p.coeff j = 0 := fun j hj => by
    rw [CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt]
    rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact hj
  rw [coeff_derivative, ← CompPoly.CPolynomial.coeff_toPoly, ← CompPoly.CPolynomial.coeff_toPoly,
    polyIntQ, CompPoly.CPolynomial.coeff_ofArray]
  generalize hc : CompPoly.CPolynomial.coeff p = c at hz ⊢
  generalize p.natDegree = N at hz ⊢
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases hi : i + 1 < N + 2
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel]
    push_cast
    field_simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none, zero_mul]
    exact (hz i (by omega)).symm

/-- At level 0, `(∫p)′ = p`. -/
theorem deriv_polyIntQ (p : Poly ℚ) :
    letI : Differential ℚ := ⟨0⟩
    Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ)) (Frac.mk (RatFn.ofPoly (polyIntQ p))) =
      Frac.mk (RatFn.ofPoly p) := by
  let _ : Differential ℚ := ⟨0⟩
  apply (psiF (RingHom.id ℚ)).injective
  rw [psiF_deriv (RingHom.id ℚ) (fun _ => rfl) 1, psiF_mk, psiF_mk, rm_ofPoly, rm_ofPoly,
    RingHom.id_apply, ← RatFunc.algebraMap_C, monomialDerivation_ι,
    Risch.Rde.implicitDeriv_of_isDdt ⟨Polynomial.C_1, fun c => Derivation.zero_apply c⟩]
  simp only [pm, Polynomial.map_id]
  rw [derivative_polyIntQ]

/-- The decomposition of the base level's `int` answer. -/
theorem baseRun_int (f : Frac ℚ) {v : Frac ℚ} {logs : List (ℚ × Frac ℚ)}
    {roots : List (RootSumG (Frac ℚ))} (h : baseRun f = .int v logs roots) :
    letI : Differential ℚ := ⟨0⟩
    ∃ v₀ p, logStage (1 : ℚ) f = .ok v₀ logs roots p ∧
      v = v₀ + Frac.mk (RatFn.ofPoly (polyIntQ p)) := by
  let _ : Differential ℚ := ⟨0⟩
  unfold baseRun at h
  cases hs : logStage (1 : ℚ) f with
  | ok v₀ logs₀ roots₀ p => rw [hs] at h; cases h; exact ⟨_, _, rfl, rfl⟩
  | no => rw [hs] at h; cases h
  | err => rw [hs] at h; cases h

end Base

/-- The induction behind `runX_int_check`. -/
theorem runX_int_check_aux : {n : ℕ} → (T : Tower n) → (f v : Lvl n) →
    (logs : List (ℚ × Lvl n)) → (roots : List (RootSumX n)) → runX T f = .int v logs roots →
    checkTowerIntegral T f (certOf v logs roots) = true
  | 0, .base, f, v, logs, roots, h => by
    let _ : Differential ℚ := ⟨0⟩
    let _ : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ))⟩
    obtain ⟨v₀, p, hs, rfl⟩ := baseRun_int f h
    have hlogs := logStage_ok_logs_ne_zero toRat_rat_sound (1 : ℚ) f hs
    have hroots := (logStage_ok_cond (1 : ℚ) f hs).1
    have he := logStage_ok_eq_int (1 : ℚ) f hs _ (deriv_polyIntQ p)
    unfold checkTowerIntegral certOf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨fun cu hcu => ?_, fun rs hrs => hroots rs hrs⟩, he⟩
    exact hlogs cu hcu
  | _, .snoc T (.log u hu), f, v, logs, roots, h => by
    let _ : Differential (Lvl _) := ⟨T.D⟩
    let _ : Differential (Frac (Lvl _)) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
    have h' : stepRunG (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f =
        .int v logs roots := h
    -- the level below's certificate, lifted
    have hlift : ∀ a₀ v' logs' roots', runX T a₀ = .int v' logs' roots' →
        checkTowerIntegral (T.snoc (.log u hu)) (Lvl.up a₀)
          ((certOf (T := T) (f := a₀) v' logs' roots').up (.log u hu)) = true :=
      fun a₀ v' logs' roots' hd =>
        checkTowerIntegral_up _ _ (runX_int_check_aux T a₀ v' logs' roots' hd)
    have he := stepRunG_int_eq (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u))
      (runX T) f h' fun a₀ v' logs' roots' hd => by
        have hc := hlift a₀ v' logs' roots' hd
        unfold checkTowerIntegral at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2
    obtain ⟨v₀, logs₀, roots₀, p, a₀, acc, v', logs', roots', hs, hl, hd, rfl, rfl, rfl⟩ :=
      stepRunG_int _ _ _ f h'
    have hlogs := logStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ f hs
    have hroots := (logStage_ok_cond _ f hs).1
    have hc := hlift a₀ v' logs' roots' hd
    unfold checkTowerIntegral TowerIntegralCert.up certOf at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hl', hr'⟩, -⟩ := hc
    unfold checkTowerIntegral certOf
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨List.all_eq_true.mpr fun cu hcu => ?_, List.all_eq_true.mpr fun rs hrs => ?_⟩, he⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rcases List.mem_append.mp hcu with hcu | hcu
      · exact hlogs cu hcu
      · exact hl' cu hcu
    · rcases List.mem_append.mp hrs with hrs | hrs
      · exact hroots rs hrs
      · exact hr' rs hrs
  | _, .snoc _ (.exp _), _, _, _, _, h => by cases h

/-- **Certificate completeness**: the run's own `int` answer passes S14′. No `hT`, `hreg` (L-4):
the `int` path is exact; the nonzero conditions come from coprimality and `lvlToRat_sound`. -/
theorem runX_int_check {n : ℕ} (T : Tower n) (f : Lvl n) (v : Lvl n) (logs : List (ℚ × Lvl n))
    (roots : List (RootSumX n)) (h : runX T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true :=
  runX_int_check_aux T f v logs roots h

end Risch.Run
