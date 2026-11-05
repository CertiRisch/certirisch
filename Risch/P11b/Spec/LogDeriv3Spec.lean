import Risch.P11b.Spec.OracleM
import Risch.P11b.Spec.PrimLevel
import Risch.Exp.Spec.OracleNo

/-!
# P11b: P9b, 3-valued (S8, `logDeriv3_spec`)

By recursion on the tower: at `ℚ(x)` it is `logDerivO`; at a log level the remainder after
`stripG` is `Dc/c` for `c` in the level below (`polyLogDeriv_prim`); at an exp level it is
`q·η₀ + Dc/c` (`polyLogDeriv_exp`), the element-form question one level down, answered by the
oracle (`OracleCorrectAll`), or cited.
-/

namespace Risch.P11b

open Risch Risch.Exp Risch.Run Risch.Exp.OracleSpec
open scoped Differential

/-- **S8: P9b, 3-valued** (statements v4). A `yes` is a solution; a `no` whose questions all fail is
a true `no` in `Lvl`. -/
theorem logDeriv3_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) :
    ∀ {n : ℕ} (T : Tower n), IsRegularTower T → ∀ α : Lvl n,
      match logDeriv3 orc T α with
      | some (.yes z, _) => z ≠ 0 ∧ α = T.D z / z
      | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z
      | none => True
  | 0, .base, _, α => by
    simp only [logDeriv3]
    rcases hb : logDerivO Tower.base α with _ | ⟨z | _⟩
    · trivial
    · exact logDerivO_yes _ _ _ hb
    · intro _
      exact logDerivO_base_not α (Or.inl hb)
  | _, .snoc T' (.log u hu), hreg, α => by
    letI : Differential (Lvl _) := ⟨T'.D⟩
    have hreg' := IsRegularTower.of_snoc hreg
    have e : stripL T' (CompPoly.CPolynomial.C (T'.D u / u)) α =
        stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) := by unfold stripL; rfl
    -- a logarithmic derivative leaves `Dc/c` with `c` in the level below
    have hstr : ∀ z₁ r, stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) =
        some (some (z₁, r)) → ∀ z : Lvl _, z ≠ 0 → α = (T'.snoc (.log u hu)).D z / z →
        ∃ c : Lvl _, c ≠ 0 ∧ r = CompPoly.CPolynomial.C (T'.D c / c) := fun z₁ r hs z hz hα => by
      obtain ⟨hz₁, hr⟩ := stripG_some _ hs
      have hlog := rem_logDeriv _ hz hz₁ hα hr
      exact polyLogDeriv_prim (T'.D u / u) (div_ne_zero hz hz₁) hlog
    simp only [logDeriv3, e]
    rcases hs : stripG (CompPoly.CPolynomial.C (T'.D u / u)) (ofL α) with _ | _ | ⟨z₁, r⟩
    · trivial
    · intro _
      rintro ⟨z, hz, hα⟩
      exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) ⟨z, hz, hα⟩
    · dsimp only
      by_cases hd : r.natDegree ≠ 0
      · rw [if_pos hd]
        intro _
        rintro ⟨z, hz, hα⟩
        obtain ⟨c, -, hrc⟩ := hstr z₁ r hs z hz hα
        exact hd (by rw [hrc]; exact CompPoly.CPolynomial.natDegree_C _)
      · rw [if_neg hd]
        have ih := logDeriv3_spec orc hc T' hreg' (r.coeff 0)
        rcases hb : logDeriv3 orc T' (r.coeff 0) with _ | ⟨ans, qs⟩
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
          · have := hq (q.lift (.log u hu)) (List.mem_map_of_mem hq')
            rwa [PLDQ.lift_holds] at this
          · rw [hrc, CompPoly.CPolynomial.coeff_C]; rfl
  | _, .snoc T' (.exp b0), hreg, α => by
    letI : Differential (Lvl _) := ⟨T'.D⟩
    have hreg' := IsRegularTower.of_snoc hreg
    have hη := not_radical_of_regular_exp T' b0 hreg
    have e : stripL T' (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) α =
        stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL α) := by
      unfold stripL; rfl
    have hstr : ∀ z₁ r, stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (ofL α) = some (some (z₁, r)) → ∀ z : Lvl _, z ≠ 0 →
        α = (T'.snoc (.exp b0)).D z / z →
        ∃ (c : Lvl _) (q : ℤ), c ≠ 0 ∧
          r = CompPoly.CPolynomial.C ((q : Lvl _) * T'.D b0 + T'.D c / c) :=
      fun z₁ r hs z hz hα => by
        obtain ⟨hz₁, hr⟩ := stripG_some _ hs
        have hlog := rem_logDeriv _ hz hz₁ hα hr
        exact polyLogDeriv_exp (T'.D b0) (div_ne_zero hz hz₁) hlog
    simp only [logDeriv3, e]
    rcases hs : stripG (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X) (ofL α) with
      _ | _ | ⟨z₁, r⟩
    · trivial
    · intro _
      rintro ⟨z, hz, hα⟩
      exact stripG_not (lvlToRat_lawful _) _ (Or.inl hs) ⟨z, hz, hα⟩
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
        have hholds : ∀ z : Lvl _, z ≠ 0 → α = (T'.snoc (.exp b0)).D z / z →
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
          rw [askAt_holds] at this
          exact this (hholds z hz hα)

end Risch.P11b
