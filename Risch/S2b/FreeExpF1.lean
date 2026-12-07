import Risch.S2b.FreeLedger
import Risch.S2b.RelFreeC
import Risch.S2b.RanRel

/-!
# ADR 0051 S2b-P2: the free-ledger lemma's exp half, F1

F1: on the headline's scope no exp constant has a fractional coefficient on a log entry, so the
builder's fallback (a) is never taken. Its algebraic part (this section): `ι`'s image avoids every
log symbol's variable (`lift_mem_otherSub`), so a `ℚ`-relation that writes an element of the image
through the ledger's exponents puts coefficient `0` on each log entry (`coeff_zero_of_notMem`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I Risch.TB.SF Risch.TB.W0

section Alg

open MvPolynomial

/-- **`ι`'s image avoids the variables above `k`.** -/
theorem lift_mem_otherSub {k J v : ℕ} (hv : k + 1 ≤ v) (x : FQ k) :
    liftHom k J x ∈ FQ.otherSub (k + J) v := by
  have key : ∀ a : MvPolynomial (Fin (k + 1)) ℤ, liftHom k J (evF k a) ∈ FQ.otherSub (k + J) v := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C z =>
      rw [show evF k (C z) = (z : FQ k) by simp [evF], map_intCast]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp (Subfield.subset_closure ⟨⟨i, by omega⟩, ?_, ?_⟩)
      · simp only [ne_eq]; have := i.isLt; omega
      · rw [show evF k (X i) = FQ.fvar k i by simp [evF]]
        exact liftFn_fvar k J i
  induction x using Quotient.inductionOn with
  | h r =>
    change liftHom k J (FQ.mk r) ∈ _
    rw [mk_eq_evF, map_div₀]
    exact div_mem (key _) (key _)

/-- A log symbol's variable is outside the subfield of the other variables. -/
theorem fvar_notMem_otherSub {m v : ℕ} (hv : v < m + 1) : FQ.fvar m ⟨v, hv⟩ ∉ FQ.otherSub m v :=
  fun h => fvar_not_mem_freeSub hv (otherSub_le_freeSub m v h)

/-- A `ℚ`-combination through the constant embedding. -/
theorem combQK_cst {K : Type} [Field K] [DecidableEq K] [CharZero K] {m : ℕ} (r : Fin m → ℚ)
    (as : Fin m → K) :
    combQK r (fun j => LvlK.cst 0 (as j)) = LvlK.cst 0 (∑ j, (r j : K) * as j) := by
  simp [combQK, map_sum, map_mul, map_ratCast]

/-- **A coefficient on an element outside a subfield is `0`** when the target and every other
term lie in the subfield. -/
theorem coeff_zero_of_notMem {K : Type} [Field K] [CharZero K] (F : Subfield K) {m : ℕ}
    (r : Fin m → ℚ) (as : Fin m → K) (Q : K) (hQ : Q ∈ F) (hsum : ∑ j, (r j : K) * as j = Q)
    (j0 : Fin m) (hj0 : as j0 ∉ F) (hrest : ∀ j, j ≠ j0 → as j ∈ F) : r j0 = 0 := by
  by_contra hne
  apply hj0
  have hsplit : ∑ j, (r j : K) * as j = (r j0 : K) * as j0 + ∑ j ∈ Finset.univ.erase j0, (r j : K) * as j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have hrest' : ∑ j ∈ Finset.univ.erase j0, (r j : K) * as j ∈ F :=
    sum_mem fun j hj => mul_mem (SubfieldClass.ratCast_mem F _) (hrest j (Finset.ne_of_mem_erase hj))
  have hr0 : (r j0 : K) ≠ 0 := by exact_mod_cast hne
  have : as j0 = (r j0 : K)⁻¹ * (Q - ∑ j ∈ Finset.univ.erase j0, (r j : K) * as j) := by
    rw [← hsum, hsplit]; field_simp; ring
  rw [this]
  exact mul_mem (inv_mem (SubfieldClass.ratCast_mem F _)) (sub_mem hQ hrest')

end Alg

end Risch.S2b
