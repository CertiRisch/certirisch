import Risch.S2b.NoWitTop

/-!
# ADR 0051 S2b-P2: the free-ledger lemma

On the headline's scope the builder's ledger is free (`LedgerFree`). This file: the log half's
step, from amendment S′: when the builder's `logRel` finds no relation for a new log constant, the
constant is outside the multiplicative span of the earlier log entries (`logRel_none_sound`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.FF Risch.TB Risch.TB.FQOps

/-- **(Amendment S′) `logRel` finding nothing certifies independence of the new entry** (for a
lawful representative and nonzero entries). -/
theorem logRel_none_sound (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (k J : ℕ) (bs : List (FQ (k + J))) (κ : FQ (k + J)) (h0 : ∀ b ∈ bs ++ [κ], b ≠ 0)
    (h : (opsFQ rep k J).logRel bs κ = none) :
    ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0 := by
  have hchk : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome :=
    fun b hb => ⟨h0 b hb, by simp [rep?, hrep]⟩
  have hrel : (searchPt rep bs κ).bind (fun pt => relAt rep pt bs κ) = none := by
    simp only [opsFQ, Option.orElse] at h
    split at h
    · cases h
    · exact h
  unfold searchPt at hrel
  cases hfs : (List.range searchFuel).findSome? (fun n =>
      if indepAt rep (ptEnum n) bs κ || (relAt rep (ptEnum n) bs κ).isSome then some (ptEnum n)
      else none) with
  | some pt =>
    rw [hfs] at hrel
    simp only [Option.orElse_some, Option.bind_some] at hrel
    obtain ⟨-, n, -, -, hn, -⟩ := List.findSome?_eq_some_iff.1 hfs
    split_ifs at hn with hc
    cases hn
    have hind : indepAt rep (ptEnum n) bs κ = true := by
      rw [hrel] at hc; simpa using hc
    have hli : (opsFQ rep k J).logIndep bs κ = true := by
      simp only [opsFQ]
      rw [Bool.or_eq_true]
      right
      unfold searchPt
      rw [hfs]
      simpa using hind
    intro m hm
    rw [logIndepFQ_sound rep k J bs κ hli m hm]; rfl
  | none =>
    rw [hfs] at hrel
    simp only [Option.orElse_none, dite_cond_eq_true (eq_true hchk), Option.bind_some] at hrel
    have hdec := Nat.find_spec (exists_decPt rep bs κ hchk)
    rcases Bool.or_eq_true_iff.1 hdec with h1 | h1
    · exact outSpanAt_sound rep k J _ bs κ h1
    · exfalso
      have h3 : relAt rep (ptEnum (Nat.find (exists_decPt rep bs κ hchk))) bs κ = none := hrel
      have h2 : (relAt rep (ptEnum (Nat.find (exists_decPt rep bs κ hchk))) bs κ).isSome = true := h1
      rw [h3] at h2
      cases h2

end Risch.S2b
