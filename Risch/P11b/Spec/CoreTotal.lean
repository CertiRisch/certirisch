import Risch.P11b.Spec.CoreChain
import Risch.Run.PipeTotal
import Risch.P11b.Spec.ExpExec

/-!
# P11b: `coreG` answers (toward S2, `drvs_param_ne_none`)

The exits of `coreG` that do not depend on the front end or the level below:

* `stepsWitB_spec`: the divide-by-gcd / ParSPDE witnesses pass `stepsOkX`, and the loop ends at
  `a = 1` or with a negative bound (so `coreG`'s `fin.1 ≠ 1 ∧ 0 ≤ nBz` exit is unreachable). The
  measure is `deg a + n`: a division lowers `deg a`, an SPDE step lowers `n` by `deg a > 0`.
* `coreG_linCons`: LinearConstraints passes on `coreG`'s own data (exact division by the lcm).
-/

namespace Risch.P11b

open Polynomial Risch.Rde Risch.Run
open scoped Differential

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]

local notation "P" => pm (RingHom.id K)

private theorem P_inj' (x y : Poly K) (h : P x = P y) : x = y :=
  sub_eq_zero.mp ((pm_eq_zero_iff (RingHom.id K) _).mp (by rw [pm_sub]; exact sub_eq_zero.mpr h))

/-- **The divide/SPDE witnesses of `stepsWitB` pass their checks**, and the loop ends at `a = 1`
or with the bound run out (`n − drop < 0`), for monic `a` and fuel above `deg a + n`. -/
theorem stepsWitB_spec (η : Poly K) {m : ℕ} :
    ∀ (fuel : ℕ) (n : ℤ) (a b : Poly K) (q : Fin m → Poly K), 0 ≤ n → a.leadingCoeff = 1 →
      a.natDegree + n.toNat + 1 < fuel →
      stepsOkX η (stepsWitB η fuel n a b q) a b q = true ∧
        ((stepsEndX η (stepsWitB η fuel n a b q) a b q).1 = 1 ∨
          n - stepsDropX (stepsWitB η fuel n a b q) a < 0)
  | 0, _, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, n, a, b, q, hn, ha, hf => by
    by_cases ha1 : a = 1
    · subst ha1
      simp only [stepsWitB, ite_true, stepsOkX, stepsEndX]
      exact ⟨trivial, Or.inl trivial⟩
    have haM : (P a).Monic := (P_monic_iff _).mpr ha
    have hPa0 : P a ≠ 0 := haM.ne_zero
    have ha0 : a ≠ 0 := fun h => hPa0 (by rw [h]; exact pm_zero _)
    obtain ⟨hGc, -⟩ := gcdWit_check a b
    have hGm : (gcdWit a b).g.leadingCoeff = 1 := gcdWit_monic a b (Or.inl ha0)
    have hGc' := hGc
    simp only [GcdEvX.check, Bool.and_eq_true, decide_eq_true_eq] at hGc'
    obtain ⟨⟨hag, -⟩, hbez⟩ := hGc'
    by_cases hdeg : 0 < (gcdWit a b).g.natDegree
    · -- divide by `g`
      set G := gcdWit a b with hG
      set sq : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR (q i) G.g
      have hsw : stepsWitB η (fuel + 1) n a b q =
          .div G sq (fun i => q i - G.g * sq i) :: stepsWitB η fuel n G.qa G.qb sq := by
        rw [stepsWitB]; simp only [ha1, ite_false, ← hG, hdeg, ite_true]; rfl
      have hgM : (P G.g).Monic := (P_monic_iff _).mpr hGm
      have hPa : P a = P G.g * P G.qa := by rw [← pm_mul, ← hag]
      have hqaM : (P G.qa).Monic := hgM.of_mul_monic_left (hPa ▸ haM)
      have hqa : G.qa.leadingCoeff = 1 := (P_monic_iff _).mp hqaM
      have hg0 : G.g ≠ 0 := fun h => by
        rw [h, CompPoly.CPolynomial.leadingCoeff_toPoly, CompPoly.CPolynomial.toPoly_zero,
          Polynomial.leadingCoeff_zero] at hGm
        exact zero_ne_one hGm
      have hdega : a.natDegree = G.g.natDegree + G.qa.natDegree := by
        have := congrArg natDegree hPa
        rw [natDegree_mul hgM.ne_zero hqaM.ne_zero] at this
        simpa only [natDegree_pm] using this
      obtain ⟨ih1, ih2⟩ := stepsWitB_spec η fuel n G.qa G.qb sq hn hqa (by omega)
      rw [hsw]
      simp only [stepsOkX, stepsEndX, stepsDropX, LIStepX.validX, divQCheckX, Bool.and_eq_true,
        bne_iff_ne, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true]
      refine ⟨⟨⟨⟨⟨hGc, hGm⟩, ha0⟩, ha0, fun i => ⟨(add_sub_cancel _ _).symm, ?_⟩⟩, ih1⟩, ih2⟩
      exact (sub_mul_divR_natDegree _ _ hg0).imp id decide_eq_true
    · -- SPDE
      set G := gcdWit a b with hG
      have hg1 : G.g = 1 := P_inj' _ _ (by
        rw [Polynomial.eq_one_of_monic_natDegree_zero ((P_monic_iff _).mpr hGm)
          (by simpa [natDegree_pm] using hdeg), pm_one])
      have hst : G.s * a + G.t * b = 1 := hg1 ▸ hbez
      have hadeg : 0 < a.natDegree := by
        by_contra h0
        exact ha1 (P_inj' _ _ (by
          rw [Polynomial.eq_one_of_monic_natDegree_zero haM (by simpa [natDegree_pm] using h0),
            pm_one]))
      set r : Fin m → Poly K := fun i => G.t * q i - a * CompPoly.CPolynomial.divR (G.t * q i) a
      set z : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR (q i - b * r i) a
      have hz : ∀ i, q i = a * z i + b * r i := fun i => by
        have hdiv : q i - b * r i =
            a * (G.s * q i + b * CompPoly.CPolynomial.divR (G.t * q i) a) := by
          simp only [r]; linear_combination (-(q i)) * hst
        have := eq_mul_divR_of_dvd (a := a) (b := q i - b * r i)
          ⟨_, by rw [hdiv, CompPoly.CPolynomial.toPoly_mul]⟩
        simp only [z]; linear_combination this
      have hhead : ((LIStepX.spde G.s G.t).validX (a, b) && spdeQCheckX a b q r z) = true := by
        simp only [LIStepX.validX, spdeQCheckX, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true]
        exact ⟨⟨hst, hadeg⟩, hadeg, fun i => ⟨hz i, (sub_mul_divR_natDegree _ _ ha0).imp id id⟩⟩
      by_cases hneg : n - a.natDegree < 0
      · have hsw : stepsWitB η (fuel + 1) n a b q = [.spde G.s G.t r z] := by
          rw [stepsWitB]; simp only [ha1, ite_false, ← hG, hdeg, hneg, ite_true]; rfl
        rw [hsw]
        simp only [stepsOkX, stepsEndX, stepsDropX, Bool.and_true]
        refine ⟨hhead, Or.inr ?_⟩
        omega
      · have hsw : stepsWitB η (fuel + 1) n a b q =
            .spde G.s G.t r z :: stepsWitB η fuel (n - a.natDegree) a (b + Poly.polyDM η a)
              (fun i => z i - Poly.polyDM η (r i)) := by
          rw [stepsWitB]; simp only [ha1, ite_false, ← hG, hdeg, hneg]; rfl
        obtain ⟨ih1, ih2⟩ := stepsWitB_spec η fuel (n - a.natDegree) a (b + Poly.polyDM η a)
          (fun i => z i - Poly.polyDM η (r i)) (by omega) ha (by omega)
        rw [hsw]
        simp only [stepsOkX, stepsEndX, stepsDropX]
        refine ⟨?_, ?_⟩
        · simp only [Bool.and_eq_true] at hhead ⊢
          exact ⟨hhead, ih1⟩
        · rcases ih2 with h | h
          · exact Or.inl h
          · right; push_cast; omega

/-- **LinearConstraints passes on `coreG`'s own data.** -/
theorem coreG_linCons {m : ℕ} (G : Fin m → RatFn K) :
    let d := lcmL fun i => (G i).den
    let qd : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR d (G i).den
    let q0 : Fin m → Poly K := fun i => CompPoly.CPolynomial.divR ((G i).num * qd i) d
    linConsCheckX d G qd q0 (fun i => (G i).num * qd i - d * q0 i) = true := by
  intro d qd q0
  have hd : d ≠ 0 := lcmL_ne_zero G
  simp only [linConsCheckX, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, Bool.or_eq_true, true_implies]
  refine ⟨hd, fun i => ⟨⟨eq_mul_divR_of_dvd (den_dvd_lcmL G i), ?_⟩, ?_⟩⟩
  · exact (add_sub_cancel _ _).symm
  · exact (sub_mul_divR_natDegree _ _ hd).imp id decide_eq_true

end Risch.P11b
