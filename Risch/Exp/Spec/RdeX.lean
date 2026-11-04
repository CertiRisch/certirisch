import Risch.Exp.Spec.BaseLevelSpec
import Risch.Exp.Spec.ExpLevelSpec
import Risch.Exp.Spec.LogLevelDriverSpec
import Risch.Exp.Spec.DerivExpSpec
import Risch.Exp.Spec.WeakNormTotal

/-!
# P11a item (3): the RDE driver `rdeX` and the derivative oracle `derivX` are correct

Each level's spec (`BaseLevelSpec`, `LogLevelDriverSpec`, `ExpLevelSpec`, `DerivExpSpec`) given
weak-normalization totality (`WeakNormTotal`: Thm 6.1.1, the producer's witness always passes),
then the induction on the tower: the signed-off `rdeX_no`, `rdeX_undecided`, `rdeX_ne_err`,
`derivX_spec`, `rdeX_sol` (no hypotheses), and `rdeX_logTower` (log towers cite nothing).
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Exp

theorem rdeBase_spec : RdeSpec Tower.base rdeBase ∧ NoUndec Tower.base rdeBase :=
  rdeBase_spec_of_weakNorm (fun f => WN.weakNorm_total_base' f)

theorem rdeLog_spec {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0) (hT' : T'.IsLogTower)
    (hreg : IsRegularTower (T'.snoc (.log u hu))) (rde : Lvl n → Lvl n → RdeOutX T')
    (h1 : RdeSpec T' rde) (h2 : NoUndec T' rde) :
    RdeSpec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) ∧
      NoUndec (T'.snoc (.log u hu)) (rdeLog T' u hu rde) :=
  rdeLog_spec_of_wn T' u hu hT' hreg rde h1 h2 (fun f => WN.weakNorm_total_log T' u hu hT' hreg f)

theorem rdeExp_spec {n : ℕ} (T' : Tower n) (b0 : Lvl n) (hT' : T'.IsLogBelowExp)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (rde : Lvl n → Lvl n → RdeOutX T')
    (deriv : Lvl n → Ans3 (Lvl n) (PLDQ T')) (h1 : RdeSpec T' rde) (h2 : DerivSpec T' deriv) :
    RdeSpec (T'.snoc (.exp b0)) (rdeExp T' b0 rde deriv) :=
  rdeExp_spec_of_wn T' b0 hT' hreg rde deriv h1 h2 (fun f => WN.weakNorm_total_exp T' b0 hT' hreg f)

/-! ## Assembly (main session) -/

/-- The driver and the oracle are correct on every regular P11a tower (and cite nothing on log
towers). -/
theorem rdeD_spec : ∀ {n : ℕ} (T : Tower n), T.IsLogBelowExp → IsRegularTower T →
    RdeSpec T (rdeD T).1 ∧ DerivSpec T (rdeD T).2 ∧ (T.IsLogTower → NoUndec T (rdeD T).1)
  | 0, .base, _, _ => ⟨rdeBase_spec.1, derivBase_spec, fun _ => rdeBase_spec.2⟩
  | _, .snoc T' (.log u hu), hT, hreg => by
    have hT' : T'.IsLogTower := hT
    have ih := rdeD_spec T' (Tower.isLogBelowExp_of_isLogTower T' hT') (IsRegularTower.of_snoc hreg)
    have h := rdeLog_spec T' u hu hT' hreg (rdeD T').1 ih.1 (ih.2.2 hT')
    exact ⟨h.1, derivLog_spec T' u hu hT' hreg (rdeD T').1 ih.1 (ih.2.2 hT'), fun _ => h.2⟩
  | _, .snoc T' (.exp b0), hT, hreg => by
    have hT' : T'.IsLogBelowExp := hT
    have ih := rdeD_spec T' hT' (IsRegularTower.of_snoc hreg)
    exact ⟨rdeExp_spec T' b0 hT' hreg _ _ ih.1 ih.2.1,
      derivExp_spec T' b0 hT' hreg _ _ ih.1 ih.2.1, fun h => h.elim⟩

theorem rdeX_no {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f g : Lvl n) (h : rdeX T f g = .no) : ¬ ∃ y : Lvl n, T.D y + f * y = g :=
  ((rdeD_spec T hT hreg).1 f g).2.2.1 h

theorem rdeX_undecided {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f g : Lvl n) (qs : List (PLDQ T)) (h : rdeX T f g = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ y : Lvl n, T.D y + f * y = g) :=
  ((rdeD_spec T hT hreg).1 f g).2.2.2 qs h

theorem rdeX_ne_err {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f g : Lvl n) : rdeX T f g ≠ .err :=
  ((rdeD_spec T hT hreg).1 f g).1

theorem derivX_spec {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (γ : Lvl n) :
    (derivX T γ).Spec PLDQ.Holds (fun v => T.D v = γ) (∃ v : Lvl n, T.D v = γ) :=
  (rdeD_spec T hT hreg).2.1 γ

theorem rdeX_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f g : Lvl n) (qs : List (PLDQ T)) : rdeX T f g ≠ .undecided qs :=
  (rdeD_spec T (Tower.isLogBelowExp_of_isLogTower T hT) hreg).2.2 hT f g qs

/-- **A checked solution** (no hypotheses: every `sol` passes the final substitution check). -/
theorem rdeX_sol {n : ℕ} (T : Tower n) (f g y : Lvl n) (h : rdeX T f g = .sol y) :
    T.D y + f * y = g := by
  cases T with
  | base =>
    change rdeBase f g = .sol y at h
    unfold rdeBase at h
    simp only at h
    repeat' (first | split_ifs at h | split at h)
    all_goals first | (cases h; assumption) | (cases h)
  | snoc T' s =>
    cases s with
    | exp b0 =>
      change rdeExp T' b0 (rdeD T').1 (rdeD T').2 f g = .sol y at h
      unfold rdeExp at h
      simp only at h
      repeat' (first | split_ifs at h | split at h)
      all_goals first | (cases h; assumption) | (cases h)
    | log u hu =>
      change rdeLog T' u hu (rdeD T').1 f g = .sol y at h
      unfold rdeLog at h
      simp only at h
      repeat' (first | split_ifs at h | split at h)
      all_goals first | (cases h; assumption) | (cases h)

end Risch.Exp
