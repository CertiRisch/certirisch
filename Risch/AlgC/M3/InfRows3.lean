import Risch.AlgC.M3.OrdRedK3
import Risch.AlgC.M1.OrdRedLocal

/-!
# ADR 0060 stage S5a: `rowsInf3`'s rows give the pieces' auxiliary orders (§11q)

**Cyclic-specific.** `rowsInf3` imposes, for the `r`-th piece at a place at infinity, milestone 1's `rowsUnram` on
the auxiliary curve with each unknown `(k, l)` read as the auxiliary monomial `(k/e, A_r − β·(k/e) − l)` and the
other pieces' entries masked to `0`.
* `masked_rows`: a masked row vanishing on `v` is the unmasked row vanishing on `maskV e r U v`.
* `bVec_aux_eq_pieceK`: under the weight bound `e·l + β·k ≤ M`, `bVec` on the auxiliary columns with the masked
  vector is `pieceK` of `bVec` (`reflect` on monomials).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.AlgC.M1

variable {p : ℕ} [Fact p.Prime]

/-- `v` with the entries off the `r`-th piece (`k ≢ r mod e`) set to `0`. -/
def maskV (e r : ℕ) (U : List (ℕ × ℕ)) (v : Fin U.length → ZMod p) : Fin U.length → ZMod p :=
  fun j => if (U.get j).1 % e = r then v j else 0

/-- The auxiliary columns of the `r`-th piece: `(k, l) ↦ (k / e, A_r − β·(k / e) − l)`. -/
def auxU (e β M r : ℕ) (U : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  U.map fun kl => (kl.1 / e, (M - β * r) / e - β * (kl.1 / e) - kl.2)

lemma auxU_length (e β M r : ℕ) (U : List (ℕ × ℕ)) : (auxU e β M r U).length = U.length := by
  simp [auxU]

lemma auxU_get (e β M r : ℕ) (U : List (ℕ × ℕ)) (j : Fin (auxU e β M r U).length) :
    (auxU e β M r U).get j = ((U.get (Fin.cast (auxU_length e β M r U) j)).1 / e,
      (M - β * r) / e - β * ((U.get (Fin.cast (auxU_length e β M r U) j)).1 / e) -
        (U.get (Fin.cast (auxU_length e β M r U) j)).2) := by
  obtain ⟨i, hi⟩ := j
  simp only [List.get_eq_getElem, Fin.cast_mk]
  simp only [auxU, List.getElem_map]

/-- A row of `rowsUnram` has one entry per unknown. -/
lemma rowsUnram_row_length (n : ℕ) (F : PF p) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ)) (ρ : List (ZMod p))
    (hρ : ρ ∈ rowsUnram p n F w c U) : ρ.length = U.length := by
  unfold rowsUnram at hρ
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hρ
  obtain ⟨i, -, r, -, rfl⟩ := hρ
  simp

/-- **Masked rows.** If the masked row vanishes on `v`, the unmasked row vanishes on `maskV e r U v`. -/
lemma masked_rows (e r : ℕ) (U V : List (ℕ × ℕ)) (hUV : V.length = U.length) (v : Fin U.length → ZMod p)
    (ρ : List (ZMod p)) (hlen : ρ.length = V.length)
    (h : ∑ j : Fin U.length, ((ρ.zip U).map fun xk => if xk.2.1 % e = r then xk.1 else 0).getD j.1 0 * v j = 0) :
    ∑ j : Fin U.length, ρ.getD j.1 0 * maskV e r U v j = 0 := by
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 < ρ.length := by rw [hlen, hUV]; exact j.2
  have hjz : j.1 < ((ρ.zip U).map fun xk => if xk.2.1 % e = r then xk.1 else 0).length := by
    simp [List.length_zip, hj, j.2]
  have e1 : ((ρ.zip U).map fun xk => if xk.2.1 % e = r then xk.1 else 0).getD j.1 0 =
      if (U.get j).1 % e = r then ρ.getD j.1 0 else 0 := by
    rw [List.getD_eq_getElem _ _ hjz, List.getElem_map, List.getElem_zip, List.getD_eq_getElem _ _ hj]
    rfl
  rw [e1]
  simp only [maskV]
  by_cases hc : (U.get j).1 % e = r
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, mul_zero, zero_mul]

/-- `reflect` over a finite sum. -/
lemma reflect_finset_sum {ι R : Type*} [Semiring R] (N : ℕ) (t : Finset ι) (f : ι → R[X]) :
    reflect N (∑ i ∈ t, f i) = ∑ i ∈ t, reflect N (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

/-- **`bVec` on the auxiliary columns is `pieceK` of `bVec`** (the masked vector; the weight bound). -/
lemma bVec_aux_eq_pieceK (n e g β M r : ℕ) (heg : e * g = n) (he : 0 < e) (hr : r < e) (U : List (ℕ × ℕ))
    (hU : ∀ kl ∈ U, kl.1 < n ∧ e * kl.2 + β * kl.1 ≤ M) (v : Fin U.length → ZMod p) :
    (fun m : Fin g => bVec g (auxU e β M r U) (fun j => maskV e r U v (Fin.cast (auxU_length e β M r U) j)) m) =
      pieceK n e g β M (bVec n U v) r := by
  funext m
  have hterm : ∀ j : Fin (auxU e β M r U).length,
      (if ((auxU e β M r U).get j).1 = (m : ℕ) then
        C (maskV e r U v (Fin.cast (auxU_length e β M r U) j)) * X ^ ((auxU e β M r U).get j).2 else 0) =
      (fun i : Fin U.length => if (U.get i).1 % e = r ∧ (U.get i).1 / e = (m : ℕ) then
        C (v i) * X ^ ((M - β * r) / e - β * ((U.get i).1 / e) - (U.get i).2) else 0)
        (Fin.cast (auxU_length e β M r U) j) := by
    intro j
    rw [auxU_get]
    simp only [maskV, List.get_eq_getElem, Fin.coe_cast]
    split_ifs <;> simp_all
  have hL : bVec g (auxU e β M r U) (fun j => maskV e r U v (Fin.cast (auxU_length e β M r U) j)) m =
      ∑ i : Fin U.length, if (U.get i).1 % e = r ∧ (U.get i).1 / e = (m : ℕ) then
        C (v i) * X ^ ((M - β * r) / e - β * ((U.get i).1 / e) - (U.get i).2) else 0 := by
    rw [bVec, Finset.sum_congr rfl fun j _ => hterm j]
    exact Fintype.sum_equiv (finCongr (auxU_length e β M r U)) _ _ (fun j => rfl)
  rw [hL]
  simp only [pieceK]
  split_ifs with hk
  · rw [bVec, reflect_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hkn, hw⟩ := hU _ (List.get_mem U i)
    generalize U.get i = kl at hkn hw ⊢
    obtain ⟨k, l⟩ := kl
    simp only at hkn hw ⊢
    by_cases hkr : k = r + e * m
    · have hmod : k % e = r := by rw [hkr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have hdiv : k / e = m := by
        rw [hkr, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hr, zero_add]
      have hle : l + β * m ≤ (M - β * r) / e := by
        rw [Nat.le_div_iff_mul_le he]
        have : (l + β * m) * e = e * l + β * (e * m) := by ring
        rw [hkr, Nat.mul_add] at hw
        omega
      rw [if_pos ⟨hmod, hdiv⟩, if_pos hkr, reflect_C_mul_X_pow, revAt_le (by omega), hdiv]
    · rw [if_neg hkr, reflect_zero]
      rw [if_neg]
      rintro ⟨hmod, hdiv⟩
      apply hkr
      have := Nat.div_add_mod k e
      rw [hdiv, hmod] at this
      omega
  · refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hkn, -⟩ := hU _ (List.get_mem U i)
    generalize U.get i = kl at hkn ⊢
    obtain ⟨k, l⟩ := kl
    simp only at hkn ⊢
    rw [if_neg]
    rintro ⟨hmod, hdiv⟩
    apply hk
    have := Nat.div_add_mod k e
    rw [hdiv, hmod] at this
    omega

end Risch.AlgC.M3
