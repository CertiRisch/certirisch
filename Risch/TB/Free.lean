import Risch.TB.Indep

/-!
# ADR 0055, TB-S10: the ledger-freedom check is sound

`ledgerFreeB` certifies the log entries' arguments independent modulo `±1` one prefix at a time, and
the exponents `ℚ`-independent one prefix at a time (`spanQS`, exact). The log half is TB-S10a
(`logIndepFQ_sound`) on the whole list (the last prefix); the exponent half is `spanQS_spec`'s
completeness on each prefix, by induction on the support.
-/

namespace Risch.TB

open Risch Risch.FF Risch.S2

section S10

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The exponent half: if no `aᵢ` is in the `ℚ`-span of the earlier ones, the family is
`ℚ`-independent. -/
theorem qindep_of_spanQS_none (as : List K)
    (h : ∀ i < as.length, (spanQS (k := 0) (fun j : Fin (as.take i).length => LvlK.cst 0 ((as.take i).get j))
        (LvlK.cst 0 (as.getD i 0))).isNone = true) :
    ∀ r : Fin as.length → ℚ, ∑ i, (r i : K) * as.get i = 0 → r = 0 := by
  -- on ℕ-indexed coefficients supported below `n`
  have key : ∀ n ≤ as.length, ∀ R : ℕ → ℚ, (∀ j, n ≤ j → R j = 0) →
      ∑ j ∈ Finset.range n, (R j : K) * as.getD j 0 = 0 → ∀ j, R j = 0 := by
    intro n
    induction n with
    | zero => intro _ R hR _ j; exact hR j (Nat.zero_le j)
    | succ n ih =>
      intro hn R hR hs
      rw [Finset.sum_range_succ] at hs
      by_cases hRn : R n = 0
      · rw [hRn, Rat.cast_zero, zero_mul, add_zero] at hs
        exact ih (by omega) R (fun j hj => by
          rcases Nat.eq_or_lt_of_le hj with h' | h'
          · exact h' ▸ hRn
          · exact hR j h') hs
      · exfalso
        have hnl : n < as.length := by omega
        have hsp := h n hnl
        have hlen : (as.take n).length = n := by simp; omega
        refine (spanQS_spec (k := 0) _ _).2 (Option.isNone_iff_eq_none.mp hsp)
          (fun j => - R j / R n) ?_
        unfold combQK
        have hcast : ∀ q : ℚ, (q : LvlK K 0) = LvlK.cst 0 (q : K) := fun q => (map_ratCast _ q).symm
        simp only [hcast, ← map_mul, ← map_sum]
        congr 1
        have hg : ∀ j : Fin (as.take n).length, (as.take n).get j = as.getD j 0 := by
          intro j
          have hj : (j : ℕ) < as.length := by have := j.2; simp at this; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        simp only [hg]
        rw [Fin.sum_univ_eq_sum_range (fun j => (((- R j / R n : ℚ)) : K) * as.getD j 0), hlen]
        have hRn' : (R n : K) ≠ 0 := by exact_mod_cast hRn
        have : ∑ j ∈ Finset.range n, (R j : K) * as.getD j 0 = - ((R n : K) * as.getD n 0) :=
          eq_neg_of_add_eq_zero_left hs
        calc ∑ j ∈ Finset.range n, (((- R j / R n : ℚ)) : K) * as.getD j 0
            = - (R n : K)⁻¹ * ∑ j ∈ Finset.range n, (R j : K) * as.getD j 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              push_cast; field_simp
          _ = as.getD n 0 := by rw [this]; field_simp
  intro r hr
  funext i
  let R : ℕ → ℚ := fun j => if hj : j < as.length then r ⟨j, hj⟩ else 0
  have hsum : ∑ j ∈ Finset.range as.length, (R j : K) * as.getD j 0 = 0 := by
    have he : ∑ j ∈ Finset.range as.length, (R j : K) * as.getD j 0 = ∑ i, (r i : K) * as.get i := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (R j : K) * as.getD j 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [R, List.getD_eq_getElem?_getD]
    rw [he, hr]
  have := key as.length le_rfl R (fun j hj => by simp [R]; omega) hsum i
  simpa [R, i.2] using this

end S10

/-- **TB-S10 (v3). The ledger-freedom check is sound**, for every representative. Plan: TB-S10a for
the log entries (incrementally), `spanQS_spec` for the exponents. -/
theorem ledgerFreeB_sound (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (h : ledgerFreeB (cfFQ rep k J) Lg = true) : LedgerFree (symsFQ k J) Lg := by
  unfold ledgerFreeB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.all_eq_true] at h1 h2
  refine ⟨?_, ?_⟩
  · -- the log half: the last prefix is the whole list
    generalize hb : List.filterMap _ Lg = bs at h1
    have hbs : logBs Lg = bs := by
      rw [← hb]; unfold logBs; apply List.filterMap_congr; intro e _; cases e <;> rfl
    rw [hbs]
    rcases Nat.eq_zero_or_pos bs.length with h0 | hpos
    · intro m _
      funext i
      exact absurd i.2 (by omega)
    · have hl : bs.take (bs.length - 1) ++ [bs.getD (bs.length - 1) 0] = bs := by
        conv_rhs => rw [← List.take_append_drop (bs.length - 1) bs]
        congr 1
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show bs.length - 1 < bs.length by omega)]
      have := logIndepFQ_sound rep k J _ _ (h1 (bs.length - 1) (List.mem_range.mpr (by omega)))
      rw [hl] at this
      exact this
  · -- the exponent half
    exact qindep_of_spanQS_none _ fun i hi => h2 i (List.mem_range.mpr (by simpa using hi))

end Risch.TB
