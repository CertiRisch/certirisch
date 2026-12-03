import Risch.S2b.E2.ModelSpec
import Risch.S2b.B1K
import Risch.S2b.K1.BaseTotal
import Risch.S2b.K1.Spec
import Risch.P11b.Spec.LogDeriv3Spec

/-!
# ADR 0051 (S2b), stage E2-d1: P9b, 3-valued, over `K₀` (`logDeriv3K_spec`)

The `K₀` copy of `Risch.P11b.logDeriv3_spec` (S8) and of its base piece `logDerivO_base_not`
(`Risch/Exp/Spec/OracleNo.lean`): on a tower regular over `K₀`, with an oracle correct on every
regular tower over `K₀` (`OracleCorrectAllK`) and lawful readers (`ToRatLawful`, sound and
complete on `ℚ`, only for `stripG`'s non-answers), `logDeriv3K` meets `LdSpecK`.

* `logDerivOK_base_not`: at `K₀(x)`, `logDerivOK`'s `no` and `none` are correct.
* `logDeriv3K_spec`: S8 over `K₀`, and `ldSpecK_logDeriv3K`, the same as `LdSpecK`.

`yes` answers are checked (`logDeriv3K_yes`, E1b-T2). No constant is read as a rational.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Exp Risch.Run Risch.Rde Risch.P11b Risch.Exp.OracleSpec
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ToRat K₀] [FastResultant K₀]
  [∀ n, ToRat (LvlK K₀ n)] [∀ n, FastResultant (LvlK K₀ n)]

/-- **At `K₀(x)`, `logDerivOK`'s `no` and `none` are correct** (`logDerivO_base_not` over `K₀`). -/
theorem logDerivOK_base_not (hL0 : OracleSpec.ToRatLawful K₀) (α : LvlK K₀ 0)
    (h : logDerivOK TowerK.base α = some .no ∨ logDerivOK TowerK.base α = none) :
    letI : Differential (LvlK K₀ 0) := ⟨TowerK.base.D⟩
    ¬ Risch.Rde.IsLogDerivElt α := by
  letI : Differential K₀ := ⟨0⟩
  rintro ⟨z, hz, hα⟩
  have hF : IsLogDerivF (CompPoly.CPolynomial.C 1) (ofL0K α) := ⟨z, hz, hα⟩
  have e : strip0K α = stripG (CompPoly.CPolynomial.C 1) (ofL0K α) := by unfold strip0K; rfl
  simp only [logDerivOK, e] at h
  rcases hs : stripG (CompPoly.CPolynomial.C 1) (ofL0K α) with _ | _ | ⟨z₁, r⟩
  · exact stripG_not hL0 _ (Or.inr hs) hF
  · exact stripG_not hL0 _ (Or.inl hs) hF
  · obtain ⟨hz₁, hr⟩ := stripG_some _ hs
    have hlog := rem_logDeriv (CompPoly.CPolynomial.C 1) hz hz₁ hα hr
    obtain ⟨c, hc, hrc⟩ := polyLogDeriv_prim (1 : K₀) (div_ne_zero hz hz₁) hlog
    have hr0 : r = 0 := by
      rw [hrc, show c′ = 0 from rfl, zero_div, CompPoly.CPolynomial.C_zero]
    rw [hs] at h
    have hcond : toL0K z₁ ≠ 0 ∧ α = TowerK.base.D (toL0K z₁) / toL0K z₁ := by
      refine ⟨hz₁, ?_⟩
      rw [hr0, ofP_zero', sub_eq_zero] at hr
      exact hr
    simp only [hr0, ne_eq, not_true_eq_false, ite_false, hcond, not_false_eq_true, and_self,
      ite_true] at h
    rcases h with h | h <;> cases h

/-- **S8 over `K₀`: P9b, 3-valued** (`logDeriv3_spec`). A `yes` is a solution; a `no` whose
questions all fail (`HoldsK`) is a true `no` in the level. -/
theorem logDeriv3K_spec (hL0 : OracleSpec.ToRatLawful K₀) (hL : ∀ n, OracleSpec.ToRatLawful (LvlK K₀ n))
    (orc : ElemOracleFamK K₀) (hc : E1b.OracleCorrectAllK orc) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → ∀ α : LvlK K₀ n,
      match logDeriv3K orc T α with
      | some (.yes z, _) => z ≠ 0 ∧ α = T.D z / z
      | some (.no, qs) => (∀ q ∈ qs, ¬ q.HoldsK) → ¬ ∃ z : LvlK K₀ n, z ≠ 0 ∧ α = T.D z / z
      | none => True
  | 0, .base, _, α => by
    rcases hld : logDeriv3K orc TowerK.base α with _ | ⟨ans, qs⟩
    · trivial
    cases ans with
    | yes z => exact K1.logDeriv3K_yes orc _ α z qs hld
    | no =>
      intro _
      simp only [logDeriv3K] at hld
      obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hld
      cases he
      exact logDerivOK_base_not hL0 α (Or.inl ha)
  | _, .snoc T' (.log u hu), hreg, α => by
    letI : Differential (LvlK K₀ _) := ⟨T'.D⟩
    have hreg' := IsRegularTowerK.of_snoc hreg
    have e : stripLK T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
        stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α) := by unfold stripLK; rfl
    -- a logarithmic derivative leaves `Dc/c` with `c` in the level below
    have hstr : ∀ z₁ r, stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α) =
        some (some (z₁, r)) → ∀ z : LvlK K₀ _, z ≠ 0 → α = (T'.snoc (.log u hu)).D z / z →
        ∃ c : LvlK K₀ _, c ≠ 0 ∧ r = CompPoly.CPolynomial.C (T'.D c / c) := fun z₁ r hs z hz hα => by
      obtain ⟨hz₁, hr⟩ := stripG_some _ hs
      have hlog := rem_logDeriv _ hz hz₁ hα hr
      exact polyLogDeriv_prim (T'.D u / u) (div_ne_zero hz hz₁) hlog
    simp only [logDeriv3K, e]
    rcases hs : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofLK α) with _ | _ | ⟨z₁, r⟩
    · trivial
    · intro _
      rintro ⟨z, hz, hα⟩
      exact stripG_not (hL _) _ (Or.inl hs) ⟨z, hz, hα⟩
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · rw [if_pos hd]
        intro _
        rintro ⟨z, hz, hα⟩
        obtain ⟨c, -, hrc⟩ := hstr z₁ r hs z hz hα
        exact hd (by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _)
      · rw [if_neg hd]
        have ih := logDeriv3K_spec hL0 hL orc hc T' hreg' (r.coeff 0)
        rcases hb : logDeriv3K orc T' (r.coeff 0) with _ | ⟨ans, qs⟩
        · trivial
        cases ans with
        | yes z₀ =>
          dsimp only
          split_ifs with hck
          · exact hck
          · trivial
        | no =>
          rw [hb] at ih
          intro hq
          rintro ⟨z, hz, hα⟩
          obtain ⟨c, hc0, hrc⟩ := hstr z₁ r hs z hz hα
          refine ih (fun q hq' => ?_) ⟨c, hc0, ?_⟩
          · have := hq (q.liftK (.log u hu)) (List.mem_map_of_mem hq')
            rwa [PLDQ.liftK_holdsK] at this
          · rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl
  | _, .snoc T' (.exp b0), hreg, α => by
    letI : Differential (LvlK K₀ _) := ⟨T'.D⟩
    have hreg' := IsRegularTowerK.of_snoc hreg
    have hη := K1.not_radical_of_regular_expK T' b0 hreg
    have e : stripLK T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) α =
        stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofLK α) := by
      unfold stripLK; rfl
    have hstr : ∀ z₁ r, stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (ofLK α) = some (some (z₁, r)) → ∀ z : LvlK K₀ _, z ≠ 0 →
        α = (T'.snoc (.exp b0)).D z / z →
        ∃ (c : LvlK K₀ _) (q : ℤ), c ≠ 0 ∧
          r = CompPoly.CPolynomial.C ((q : LvlK K₀ _) * T'.D b0 + T'.D c / c) :=
      fun z₁ r hs z hz hα => by
        obtain ⟨hz₁, hr⟩ := stripG_some _ hs
        have hlog := rem_logDeriv _ hz hz₁ hα hr
        exact polyLogDeriv_exp (T'.D b0) (div_ne_zero hz hz₁) hlog
    simp only [logDeriv3K, e]
    rcases hs : stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofLK α) with
      _ | _ | ⟨z₁, r⟩
    · trivial
    · intro _
      rintro ⟨z, hz, hα⟩
      exact stripG_not (hL _) _ (Or.inl hs) ⟨z, hz, hα⟩
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · rw [if_pos hd]
        intro _
        rintro ⟨z, hz, hα⟩
        obtain ⟨c, q, -, hrc⟩ := hstr z₁ r hs z hz hα
        exact hd (by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _)
      · rw [if_neg hd]
        have hco := hc T' hreg' (T'.D b0) (r.coeff 0) hη
        dsimp only at hco
        -- if `α` is a logarithmic derivative, the question holds
        have hholds : ∀ z : LvlK K₀ _, z ≠ 0 → α = (T'.snoc (.exp b0)).D z / z →
            IsExpLogDerivElt (T'.D b0) (r.coeff 0) := fun z hz hα => by
          obtain ⟨c, q, hc0, hrc⟩ := hstr z₁ r hs z hz hα
          exact ⟨q, c, hc0, by rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl⟩
        rcases hans : orc T' (T'.D b0) (r.coeff 0) with ⟨s, w⟩ | _ | _
        · dsimp only
          split_ifs with hck
          · exact hck
          · trivial
        · rw [hans] at hco
          intro _
          rintro ⟨z, hz, hα⟩
          exact hco (hholds z hz hα)
        · intro hq
          rintro ⟨z, hz, hα⟩
          have := hq _ (List.mem_singleton_self _)
          rw [askAtK_holdsK] at this
          exact this (hholds z hz hα)

/-- **`logDeriv3K` meets the log-derivative contract** `LdSpecK` on a regular tower over `K₀`. -/
theorem ldSpecK_logDeriv3K (hL0 : OracleSpec.ToRatLawful K₀) (hL : ∀ n, OracleSpec.ToRatLawful (LvlK K₀ n))
    (orc : ElemOracleFamK K₀) (hc : E1b.OracleCorrectAllK orc) {n : ℕ} (T : TowerK K₀ n)
    (hreg : IsRegularTowerK T) : LdSpecK T (logDeriv3K orc T) :=
  fun α => logDeriv3K_spec hL0 hL orc hc T hreg α

end Risch.S2b
