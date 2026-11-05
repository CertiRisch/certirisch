import Risch.P11b.Spec.RunWAll
import Risch.Exp.Spec.OracleCheap
import Risch.Run.UnknownIff

/-!
# P11b: the oracles are correct on every regular tower (`expFam_correct_all`,
`trueOracle_correct_all`; statements v4)

P11a proved `expFam`'s `no` on P11a towers (`expLogDerivCore_no`, with `T.IsLogBelowExp`). The
hypothesis is only used to read P9b's `none` as a "no" (`logDerivO_not`), which is right on log
towers only. P9b's `some .no` is a correct "no" on every tower (`logDerivO_not_some`: at an exp
step P9b answers `none`), and with it P11a's proof runs on every regular tower
(`expLogDerivCore_no_all`, P11a's proof with that one change and the recursion on any regular
prefix).
-/

namespace Risch.Exp.OracleSpec

open Risch Risch.Exp Risch.Run Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

/-- **P9b's `some .no` is a correct "no" on every tower.** -/
theorem logDerivO_not_some : ∀ {n : ℕ} (T : Tower n) (α : Lvl n), logDerivO T α = some .no →
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ Risch.Rde.IsLogDerivElt α
  | 0, .base, α, h => logDerivO_base_not α (Or.inl h)
  | _, .snoc T' (.log u hu), α, h => by
    letI : Differential (Lvl _) := ⟨T'.D⟩
    rintro ⟨z, hz, hα⟩
    have hF : IsLogDerivF (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := ⟨z, hz, hα⟩
    have e : stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
        stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := by unfold stripL; rfl
    simp only [logDerivO, e] at h
    rcases hs : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
    · exact stripG_not (lvlToRat_lawful _) _ (Or.inr hs) hF
    · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hF
    · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
      have hlog := rem_logDeriv _ hz hz₁ hα hr
      obtain ⟨c, hc, hrc⟩ := polyLogDeriv_prim (T'.D u / u) (div_ne_zero hz hz₁) hlog
      have hdeg : r.natDegree = 0 := by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _
      have hco : r.coeff 0 = T'.D c / c := by rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl
      rw [hs] at h
      simp only [hdeg, ne_eq, not_true_eq_false, ite_false] at h
      rcases hb : logDerivO T' (r.coeff 0) with _ | ⟨z₀ | _⟩
      · rw [hb] at h; cases h
      · rw [hb] at h
        dsimp only at h
        split_ifs at h <;> simp at h
      · exact logDerivO_not_some T' _ hb ⟨c, hc, hco⟩
  | _, .snoc _ (.exp _), _, h => by simp [logDerivO] at h

theorem expLogDerivCore_no_all : ∀ {n : ℕ} (T : Tower n), IsRegularTower T →
    ∀ η α : Lvl n, expLogDerivCore T η α = .no →
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α
  | 0, .base, _, η, α, h => by
    letI : Differential ℚ := ⟨0⟩
    rintro ⟨m, z, hz, hα⟩
    have hc := candG_correct ratLawful true false (CompPoly.CPolynomial.C 1)
      (Or.inl ⟨rfl, 1, rfl⟩) (fun _ => ⟨rfl, rfl, fun c => rfl⟩)
      (fun p hp hd => (hN_base p hp hd).elim) (η := ofL0 η) (α := ofL0 α) hz hα
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    rcases hcg : candG true false (CompPoly.CPolynomial.C 1) (ofL0 η) (ofL0 α) with _ | _ | M
    · rw [hcg] at h; cases h
    · exact hc.1 hcg
    · have hM := hc.2 M hcg
      subst hM
      rw [hcg] at h
      simp only at h
      rcases hl : logDerivO Tower.base (α - (M : Lvl 0) * η) with _ | ⟨w | _⟩
      · rw [hl] at h; cases h
      · rw [hl] at h; cases h
      · exact logDerivO_not_some Tower.base _ hl ⟨z, hz, by rw [hα]; ring⟩
  | k + 1, .snoc T' (.log u hu), hreg, η, α, h => by
    letI : Differential (Lvl _) := ⟨T'.D⟩
    rintro ⟨m, z, hz, hα⟩
    have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
    have hc := candG_correct (lvlToRat_lawful _) false false (CompPoly.CPolynomial.C (T'.D u / u))
      (Or.inl ⟨rfl, _, rfl⟩) (fun h => by cases h)
      (fun p hp hd => (hN_log T' u hu hreg p hp hd).elim) (η := ofL η) (α := ofL α) hz hα
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    rcases hcg : candG false false (CompPoly.CPolynomial.C (T'.D u / u)) (ofL η) (ofL α)
      with _ | _ | M
    · -- p.253's "failed": the (extended) descent
      rw [hcg] at h
      simp only at h
      rcases hib : inBelow η with _ | η'
      · rw [hib] at h; cases h
      have hη' := inBelow_spec hib
      have e : stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
          stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := by unfold stripL; rfl
      rw [hib, e] at h
      -- `α − m·η` is the logarithmic derivative of `z`
      have hβ : IsLogDerivF (CompPoly.CPolynomial.C (T'.D u / u))
          (ofL α + Frac.C (-((m : Lvl _) * η'))) := by
        refine ⟨z, hz, ?_⟩
        have hd : α - (m : Lvl _) * η = (T'.snoc (.log u hu)).D z / z := by
          rw [hα]; ring
        have e2 : (Frac.C (m : Lvl k) : Lvl (k + 1)) = (m : Lvl (k + 1)) :=
          map_intCast (Lvl.up (n := k)) m
        rw [map_neg, map_mul, ← hη', e2, ← sub_eq_add_neg]
        exact hd
      rcases hs : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
      · rw [hs] at h; cases h
      · -- `stripG α = some none`, so `stripG (α − m·η) = some none`
        have hs' := stripG_add_C (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α)
          (-((m : Lvl _) * η'))
        rw [hs] at hs'
        exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs') hβ
      · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
        have hlog := rem_logDeriv_shift _ hz hz₁ hη' hα hr
        obtain ⟨c, hc0, hrc⟩ := polyLogDeriv_prim (T'.D u / u) (div_ne_zero hz hz₁) hlog
        have hrC : r = CompPoly.CPolynomial.C ((m : Lvl _) * η' + T'.D c / c) := by
          rw [C_add']; exact sub_eq_iff_eq_add'.mp hrc
        have hdeg : r.natDegree = 0 := by rw [hrC]; exact CompPoly.CPolynomial.natDegree_C _
        have hco : r.coeff 0 = (m : Lvl k) * η' + T'.D c / c := by
          rw [hrC, CompPoly.CPolynomial.coeff_C]; rfl
        rw [hs] at h
        simp only [hdeg, ne_eq, not_true_eq_false, ite_false] at h
        rcases he : expLogDerivCore T' η' (r.coeff 0) with ⟨q, w⟩ | _ | _
        · rw [he] at h
          simp only at h
          split_ifs at h
        · exact expLogDerivCore_no_all T' hreg' η' _ he
            ⟨m, c, hc0, hco⟩
        · rw [he] at h; cases h
    · exact hc.1 hcg
    · have hM := hc.2 M hcg
      subst hM
      rw [hcg] at h
      simp only at h
      rcases hl : logDerivO (T'.snoc (.log u hu)) (α - (M : Lvl _) * η) with _ | ⟨w | _⟩
      · rw [hl] at h; cases h
      · rw [hl] at h; cases h
      · exact logDerivO_not_some (T'.snoc (.log u hu)) _ hl ⟨z, hz, by rw [hα]; ring⟩
  | k + 1, .snoc T' (.exp b0), hreg, η, α, h => by
    letI : Differential (Lvl k) := ⟨T'.D⟩
    rintro ⟨m, z, hz, hα⟩
    have hreg' : IsRegularTower T' := IsRegularTower.of_snoc hreg
    have hη₀ := not_radical_of_regular_exp T' b0 hreg
    have hc := candG_correct (lvlToRat_lawful _) false true
      (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
      (Or.inr ⟨rfl, _, rfl⟩) (fun h => by cases h)
      (fun p hp hd => ⟨rfl, hN_exp_model (T'.D b0) hη₀ p hp (by
        rwa [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
          CompPoly.CPolynomial.X_toPoly] at hd)⟩)
      (η := ofL η) (α := ofL α) hz hα
    simp only [expLogDerivCore] at h
    split_ifs at h with h0
    rcases hcg : candG false true (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
      (ofL η) (ofL α) with _ | _ | M
    · rw [hcg] at h; cases h
    · exact hc.1 hcg
    · have hM := hc.2 M hcg
      subst hM
      rw [hcg] at h
      simp only at h
      have hd : α - (M : Lvl (k + 1)) * η = (T'.snoc (.exp b0)).D z / z := by rw [hα]; ring
      have hβ : IsLogDerivF (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
          (ofL (α - (M : Lvl (k + 1)) * η)) := ⟨z, hz, hd⟩
      have e : stripL T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
          (α - (M : Lvl (k + 1)) * η) =
          stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
            (ofL (α - (M : Lvl (k + 1)) * η)) := by unfold stripL; rfl
      rw [e] at h
      rcases hs : stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
          (ofL (α - (M : Lvl (k + 1)) * η)) with _ | _ | ⟨z₁, r⟩
      · rw [hs] at h; cases h
      · exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) hβ
      · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
        have hlog := rem_logDeriv _ hz hz₁ hd hr
        obtain ⟨c, q, hc0, hrc⟩ := polyLogDeriv_exp (T'.D b0) (div_ne_zero hz hz₁) hlog
        have hdeg : r.natDegree = 0 := by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _
        have hco : r.coeff 0 = (q : Lvl k) * T'.D b0 + T'.D c / c := by
          rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl
        rw [hs] at h
        simp only [hdeg, ne_eq, not_true_eq_false, ite_false] at h
        rcases he : expLogDerivCore T' (T'.D b0) (r.coeff 0) with ⟨q', w⟩ | _ | _
        · rw [he] at h
          simp only at h
          split_ifs at h
        · exact expLogDerivCore_no_all T' hreg' _ _ he ⟨q, c, hc0, hco⟩
        · rw [he] at h; cases h


end Risch.Exp.OracleSpec

namespace Risch.P11b

open Risch Risch.Exp Risch.Run
open scoped Differential

/-- `expFam`'s `no` is correct on every regular tower. -/
theorem expLogDerivX_no_all {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (η α : Lvl n) (h : expLogDerivX T η α = .no) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  unfold expLogDerivX at h
  split at h
  · exact absurd h (cheapYes_ne_no T η α)
  · exact OracleSpec.expLogDerivCore_no_all T hreg η α h

/-- **`risch`'s oracle is correct on every regular tower** (statements v4
`expFam_correct_all`). -/
theorem expFam_correct_all : OracleCorrectAll expFam := by
  intro j T hreg η α hη
  letI : Differential (Lvl j) := ⟨T.D⟩
  show match expLogDerivX T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True
  rcases h : expLogDerivX T η α with ⟨m, z⟩ | _ | _
  · exact expLogDerivX_yes T η α z m h
  · exact expLogDerivX_no_all T hreg η α h
  · trivial

/-- **The true oracle is correct on every regular tower** (statements v4
`trueOracle_correct_all`). -/
theorem trueOracle_correct_all : OracleCorrectAll trueOracle := by
  intro j T _ η α _
  letI : Differential (Lvl j) := ⟨T.D⟩
  classical
  unfold trueOracle
  simp only
  split_ifs with h
  · exact h.choose_spec.choose_spec
  · exact h

end Risch.P11b
