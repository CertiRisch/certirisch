import Risch.QLog.Residue
import Risch.QLog.Stages
import Risch.QLog.B1

/-!
# K1-B and K1-H (ADR 0007 open conjecture, restated on option 2; signed off 2026-11-10)

The headline `risch_ne_unknown` and its components: the helper `isRegularTower_prefix`, K1-B2
(`integrateWith_qlog`, from B2-R3, B2-C, B2-D, `qlog_log_descent`, K1-S and the run's lemmas),
K1-B3 (`b1At_qlog`, from K1-B1 and K1-B2) and K1-H (from K1-S, K1-B3 and H3).
-/

namespace Risch.QLog

open Risch Risch.Run Risch.Exp Risch.P11b Risch.B1
open scoped Differential

/-- Helper: a prefix of a regular tower is regular (by `IsRegularTower.of_snoc`). -/
theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (j : ℕ)
    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) := by
  induction T with
  | base =>
    obtain rfl : j = 0 := by omega
    rwa [Tower.prefix_self]
  | snoc T s IH =>
    rename_i m
    by_cases hjm : j = m + 1
    · subst hjm
      rwa [Tower.prefix_self]
    · rw [Tower.prefix_snoc_of_le T s j (by omega)]
      exact IH hreg.of_snoc (by omega)

/-! ## The IPP loops keep ℚ-log form -/

section IPP
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

theorem ofP_natDegree_zero (p : Poly K) (hp : p.natDegree = 0) :
    Frac.mk (RatFn.ofPoly p) = Frac.C (p.coeff 0) := by
  apply Frac.toRF_injective
  change Frac.toRF (Run.ofP p) = _
  rw [Run.toRF_ofP, Frac.toRF_C]
  have h1 : (CompPoly.CPolynomial.toPoly p).natDegree = 0 := by
    rwa [← CompPoly.CPolynomial.natDegree_toPoly]
  have : CompPoly.CPolynomial.toPoly p = Polynomial.C (p.coeff 0) := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, CompPoly.CPolynomial.coeff_toPoly]
  rw [this, RatFunc.algebraMap_C]

theorem ippLoop_qlog (η₀ : K) (LI : K → LIAnswer K) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (a₀ : K) (acc' : Frac K),
      ippLoop η₀ LI fuel p acc = .done a₀ acc' →
      (letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩;
        IsQLogForm (Frac.mk (RatFn.ofPoly p))) →
      (letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩;
        IsQLogForm (Frac.C a₀))
  | 0, _, _, _, _, h, _ => by cases h
  | fuel + 1, p, acc, a₀, acc', h, hp => by
    unfold ippLoop at h
    split_ifs at h with h0
    · cases h
      rw [← ofP_natDegree_zero p h0]; exact hp
    · split at h
      · split_ifs at h
        exact ippLoop_qlog η₀ LI fuel _ _ a₀ acc' h (qlog_ippNextX η₀ p _ _ hp)
      · cases h
      · cases h

theorem ippLoop3_qlog {Q : Type} (η₀ : K) (LI : K → Option (LIAnswer K × List Q)) :
    ∀ (fuel : ℕ) (p : Poly K) (acc : Frac K) (a₀ : K) (acc' : Frac K),
      ippLoop3 η₀ LI fuel p acc = .done a₀ acc' →
      (letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩;
        IsQLogForm (Frac.mk (RatFn.ofPoly p))) →
      (letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩;
        IsQLogForm (Frac.C a₀))
  | 0, _, _, _, _, h, _ => by cases h
  | fuel + 1, p, acc, a₀, acc', h, hp => by
    unfold ippLoop3 at h
    split_ifs at h with h0
    · cases h
      rw [← ofP_natDegree_zero p h0]; exact hp
    · split at h
      · split_ifs at h
        exact ippLoop3_qlog η₀ LI fuel _ _ a₀ acc' h (qlog_ippNextX η₀ p _ _ hp)
      all_goals cases h

end IPP

/-! ## No root sums on a ℚ-log-form input: P10's run on log towers -/

/-- `ℚ(x)` has no new constants (`Dℚ = 0`, `Dx = 1`), in the form B2-R3 takes. -/
theorem hnc_base_toPoly :
    letI : Differential ℚ := ⟨0⟩
    ModelNoNewConstants (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C (1 : ℚ))) := by
  letI : Differential ℚ := ⟨0⟩
  rw [CompPoly.CPolynomial.C_toPoly]
  exact modelNoNewConstants_of_primitive (1 : ℚ) (fun _ h => one_ne_zero (h.symm.trans rfl))

/-- The base level (`baseRun`) on a ℚ-log-form element emits no root sum. -/
theorem baseRun_roots_nil (f : Lvl 0)
    (hf : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; IsQLogForm f)
    (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0))
    (h : runX .base f = .int v logs roots) : roots = [] := by
  let _ : Differential ℚ := ⟨0⟩
  obtain ⟨v₀, p, hs, -⟩ := baseRun_int f h
  exact logStage_ok_roots_nil OracleSpec.ratLawful (1 : ℚ) hnc_base_toPoly f hf hs

/-- `runX` on a ℚ-log-form element of a regular log tower emits no root sum. -/
theorem runX_roots_nil : ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ (f : Lvl n),
    (letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm f) →
    ∀ v logs roots, runX T f = .int v logs roots → roots = []
  | 0, .base, _, f, hf, v, logs, roots, h => baseRun_roots_nil f hf v logs roots h
  | _, .snoc T (.log u hu), hreg, f, hf, v, logs, roots, h => by
    letI : Differential (Lvl _) := ⟨T.D⟩
    have hT := IsRegularTower.of_snoc hreg
    change stepRunG (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (runX T) f = _ at h
    obtain ⟨v₀, logs₀, roots₀, p, a₀, acc, v', logs', roots', hs, hip, hd, -, -, rfl⟩ :=
      stepRunG_int _ _ _ f h
    have hnc := OracleSpec.hnc_of_regular T (.log u hu) hreg
      (CompPoly.CPolynomial.C (T.D u / u)) (fun _ => rfl)
    have hr0 := logStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ hnc f hf hs
    subst hr0
    have hp := logStage_ok_qlog _ f hf hs
    have ha := ippLoop_qlog _ _ _ _ _ _ _ hip hp
    have ha' := qlog_log_descent T u hu hreg a₀ ha
    rw [runX_roots_nil T hT a₀ ha' v' logs' roots' hd]
    rfl
  | _, .snoc T (.exp b), _, f, _, v, logs, roots, h => by cases h

/-! ## No root sums: P11a's run and the run on every tower -/

/-- `runUcoreWith` (P11a's run) on a ℚ-log-form element of a regular tower emits no root sum,
for any oracle family. -/
theorem runUcoreWith_roots_nil (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n),
    IsRegularTower T → ∀ (f : Lvl n), (letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm f) →
    ∀ v logs roots, runUcoreWith orc T f = .int v logs roots → roots = []
  | 0, .base, _, f, hf, v, logs, roots, h => by
    change ofRunResG (runX .base f) = _ at h
    cases hr : runX .base f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;> try cases h
    exact baseRun_roots_nil f hf _ _ _ hr
  | _, .snoc T (.log u hu), hreg, f, hf, v, logs, roots, h => by
    simp only [runUcoreWith] at h
    split_ifs at h
    · cases hr : runX (T.snoc (.log u hu)) f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;>
        try cases h
      exact runX_roots_nil _ hreg f hf _ _ _ hr
  | _, .snoc T (.exp b0), hreg, f, hf, v, logs, roots, h => by
    letI : Differential (Lvl _) := ⟨T.D⟩
    have hT := IsRegularTower.of_snoc hreg
    obtain ⟨v₀, logs₀, roots₀, s, a, v', logs', roots', y, hs, hd, -, -, -, rfl⟩ :=
      stepExpUWith_int_cases orc T b0 (runUcoreWith orc T) f
        (fun g g' qs h => rdeXWith_NE orc T g g' qs h) v logs roots h
    have hnc := OracleSpec.hnc_of_regular T (.exp b0) hreg
      (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X) (fun _ => rfl)
    have hr0 := expLogStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ hnc (ofL f) hf hs
    subst hr0
    have hL := expLogStage_ok_qlog _ (ofL f) hf hs
    have ha := qlog_laurent_coeff0 (T.D b0) (IsQLogForm.deriv b0) s a
      (expLogStage_ok_zero _ _ _ hs) hL
    rw [runUcoreWith_roots_nil orc T hT (a 0) ha v' logs' roots' hd]
    rfl

/-- **No root sums on a ℚ-log-form input** (B2's second half): `runUW`, for **any** oracle
family, on a ℚ-log-form element of a regular tower emits no root sum. -/
theorem runUW_roots_nil (orc : ElemOracleFam) : ∀ {n : ℕ} (T : Tower n),
    IsRegularTower T → ∀ (f : Lvl n), (letI : Differential (Lvl n) := ⟨T.D⟩; IsQLogForm f) →
    ∀ v logs roots, runUW orc T f = .int v logs roots → roots = []
  | 0, .base, _, f, hf, v, logs, roots, h => by
    change ofRunResG (runX .base f) = _ at h
    cases hr : runX .base f <;> rw [hr] at h <;> simp only [ofRunResG] at h <;> try cases h
    exact baseRun_roots_nil f hf _ _ _ hr
  | _, .snoc T (.log u hu), hreg, f, hf, v, logs, roots, h => by
    have h' : (if T.isLogB then ofRunResG (runX (T.snoc (.log u hu)) f)
        else stepLogW T u hu (drvs orc T).li (runUW orc T) f) = .int v logs roots := h
    split_ifs at h' with hL
    · cases hr : runX (T.snoc (.log u hu)) f <;> rw [hr] at h' <;> simp only [ofRunResG] at h' <;>
        try cases h'
      exact runX_roots_nil _ hreg f hf _ _ _ hr
    · letI : Differential (Lvl _) := ⟨T.D⟩
      have hT := IsRegularTower.of_snoc hreg
      obtain ⟨v₀, logs₀, roots₀, p, a₀, acc, v', logs', roots', hs, hip, hd, -, -, rfl⟩ :=
        stepLogW_int_cases T u hu _ _ f h'
      have hnc := OracleSpec.hnc_of_regular T (.log u hu) hreg
        (CompPoly.CPolynomial.C (T.D u / u)) (fun _ => rfl)
      have hr0 := logStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ hnc (ofL f) hf hs
      subst hr0
      have hp := logStage_ok_qlog _ (ofL f) hf hs
      have ha := ippLoop3_qlog _ _ _ _ _ _ _ hip hp
      have ha' := qlog_log_descent T u hu hreg a₀ ha
      rw [runUW_roots_nil orc T hT a₀ ha' v' logs' roots' hd]
      rfl
  | _, .snoc T (.exp b0), hreg, f, hf, v, logs, roots, h => by
    have h' : (if (T.snoc (.exp b0)).isLogBelowExpB then runUcoreWith orc (T.snoc (.exp b0)) f
        else stepExpR T b0 (rdeFromParam (drvs orc T).param) (runUW orc T) f) =
          .int v logs roots := h
    split_ifs at h' with hL
    · exact runUcoreWith_roots_nil orc _ hreg f hf v logs roots h'
    · letI : Differential (Lvl _) := ⟨T.D⟩
      have hT := IsRegularTower.of_snoc hreg
      obtain ⟨v₀, logs₀, roots₀, s, a, v', logs', roots', y, hs, hd, -, -, -, rfl⟩ :=
        stepExpR_int_cases T b0 _ (runUW orc T) f
          (fun g g' qs hq => (rdeFromParam_qs _ g g' qs hq).1) v logs roots h'
      have hnc := OracleSpec.hnc_of_regular T (.exp b0) hreg
        (CompPoly.CPolynomial.C (T.D b0) * CompPoly.CPolynomial.X) (fun _ => rfl)
      have hr0 := expLogStage_ok_roots_nil (OracleSpec.lvlToRat_lawful _) _ hnc (ofL f) hf hs
      subst hr0
      have hL := expLogStage_ok_qlog _ (ofL f) hf hs
      have ha := qlog_laurent_coeff0 (T.D b0) (IsQLogForm.deriv b0) s a
        (expLogStage_ok_zero _ _ _ hs) hL
      rw [runUW_roots_nil orc T hT (a 0) ha v' logs' roots' hd]
      rfl

/-! ## K1-B2 -/

/-- A ℚ-log form has an elementary integral (`c + Σ qᵢ·log hᵢ`). -/
theorem qlog_hasElemAny {F : Type} [Field F] [CharZero F] [Differential F] {x : F}
    (hx : IsQLogForm x) : HasElementaryIntegralAnyConstants F x := by
  obtain ⟨c, hs, h0, rfl⟩ := hx
  induction hs with
  | nil => simpa using Exp.hasElemAny_deriv c
  | cons p l ih =>
    have hl := ih (fun q hq => h0 q (List.mem_cons_of_mem _ hq))
    have := hasElemAny_add_logDeriv (p.1 : F) p.2 (deriv_ratCast p.1)
      (h0 p List.mem_cons_self) hl
    convert this using 1
    simp only [List.map_cons, List.sum_cons, Differential.logDeriv]
    ring

/-- **K1-B2. Integration of a ℚ-log-form element is decided and root-sum-free**, for any correct
oracle family that decides every ℚ-log-form question (`η = Db`) below level `j`.
Uses O2-C through K1-B0 (each log part's residues are rational, so it emits no root sum), and
K1's provenance part: `runUW_qlog` (the run's own questions have ℚ-log form, so `hdec` decides
them and `runUW_cited` excludes `undecided`), and the descent lemmas (`ev0_qlog`,
`qlog_log_descent`: what the run passes `down` is again of ℚ-log form, one level down). -/
theorem integrateWith_qlog (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ}
    (T : Tower j) (hreg : IsRegularTower T)
    (hdec : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b α' : Lvl i),
      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') → orc T' (T'.D b) α' ≠ .undecided)
    (α : Lvl j) (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    ∃ c, integrateWith orc T α = .int c ∧ c.roots = [] := by
  cases hr : runUW orc T α with
  | int v logs roots =>
    refine ⟨certOf v logs roots, ?_, runUW_roots_nil orc T hreg α hα v logs roots hr⟩
    unfold integrateWith
    rw [hr]
    simp only [runUW_int_check orc T α v logs roots hr, if_true]
  | no =>
    exfalso
    let C := AlgebraicClosure ℚ
    letI : Differential (MO C j) := ⟨MD C T⟩
    haveI : CharZero (MO C j) :=
      charZero_of_injective_algebraMap (algebraMap C (MO C j)).injective
    apply runUW_no C orc hc T hreg α hr
    letI : Differential (Lvl j) := ⟨T.D⟩
    exact qlog_hasElemAny (IsQLogForm.map (emb C j) (fun a => emb_D C T a) hα)
  | undecided qs =>
    exfalso
    obtain ⟨hne, -⟩ := runUW_undecided (AlgebraicClosure ℚ) orc hc T hreg α qs hr
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    have hcited := runUW_cited orc T α qs hr q hq
    have hQ := runUW_qlog orc T hreg α qs hr q hq
    exact hdec q.j (by have := q.hj; omega) _
      (isRegularTower_prefix T hreg q.j (by have := q.hj; omega)) q.b q.α hQ hcited
  | internalError => exact absurd hr (runUW_total orc hc T hreg α).1
  | notYetImplemented => exact absurd hr (runUW_total orc hc T hreg α).2

/-! ## K1-B3 and K1-H -/

/-- `b1Below j` is correct (as in `b1Fam_correct`'s proof). -/
theorem b1Below_correct (j : ℕ) : OracleCorrectAll (b1Below j) := by
  intro i T' hreg' η' α' hη'
  dsimp only
  by_cases hij : i < j
  · rw [show b1Below j T' η' α' = b1At i T' η' α' from if_pos hij]
    exact b1Fam_correct T' hreg' η' α' hη'
  · rw [show b1Below j T' η' α' = .undecided from if_neg hij]
    trivial

/-- **K1-B3. B1 decides every question with `η = Db` and `α` of ℚ-log form** (strong induction
on `j`, from K1-B1 and K1-B2 with `orc = b1Below j`). -/
theorem b1At_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)
    (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    b1At j T (T.D b) α ≠ .undecided := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hdec : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b' α' : Lvl i),
      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') →
        b1Below j T' (T'.D b') α' ≠ .undecided := by
    intro i hi T' hreg' b' α' hα'
    rw [show b1Below j T' (T'.D b') α' = b1At i T' (T'.D b') α' from if_pos hi]
    exact IH i hi T' hreg' b' α' hα'
  rw [b1At_eq]
  split_ifs with h0
  · exact fun h => by cases h
  obtain ⟨cη, hiη, hrη⟩ := integrateWith_qlog (b1Below j) (b1Below_correct j) T hreg hdec
    (T.D b) (by letI : Differential (Lvl j) := ⟨T.D⟩; exact qlog_deriv b)
  obtain ⟨cα, hiα, hrα⟩ := integrateWith_qlog (b1Below j) (b1Below_correct j) T hreg hdec α hα
  rw [hiη, hiα]
  exact b1Core_ne_undecided T hreg (T.D b) α cη (integrateWith_int hiη) hrη (.int cα)
    (Or.inr ⟨cα, rfl, integrateWith_int hiα, hrα⟩)

/-- **K1-H. `risch` never answers `unknown`**, on every tower. `internalError` and
`notYetImplemented` (every failed-certificate, empty-citation, failed-tower-check and run-failure
path of `rischW`/`rischB`) are excluded by H3 (`risch_ne_internal`, proved); a cited `unknown`
by the bridge, H-B9 and K1-S/K1-B3. -/
theorem risch_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := by
  intro h
  cases r with
  | internalError => exact (risch_ne_internal T f).2 h
  | notYetImplemented => exact (risch_ne_internal T f).1 h
  | parametricLogDeriv qs hne =>
    obtain ⟨hreg, hrun⟩ := Exp.risch_unknown_runUW h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    have hb := (Exp.risch_cited_undecided T f qs hne h q hq).2
    exact b1At_qlog _ (isRegularTower_prefix T hreg q.j (by have := q.hj; omega)) q.b q.α
      (runUW_qlog combFam T hreg f qs hrun q hq) hb

end Risch.QLog
