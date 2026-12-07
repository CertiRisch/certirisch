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


/-- What a successful `relAt` gives, with the exponents' length. -/
theorem relAt_spec' {rep : FQRep} {k : ℕ} {pt : ℕ → ℚ} {bs : List (FQ k)} {κ : FQ k} {N : ℕ}
    {m : List ℤ} (h : relAt rep pt bs κ = some (N, m)) :
    0 < N ∧ m.length = bs.length ∧
      npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := relAt_spec h
  refine ⟨h1, ?_, h2⟩
  unfold relAt at h
  cases h1' : (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => simp [h1'] at h
  | some qs =>
    simp only [h1', bind, Option.bind_some] at h
    obtain ⟨hl, -⟩ := mapM_some _ _ _ h1'
    split_ifs at h <;> try (simp at h; done)
    cases h3 : expVecs qs with
    | none => simp [h3] at h
    | some vs =>
      obtain ⟨ps, -, -, E, -, hvE⟩ := expVecs_spec h3
      simp only [h3, Option.bind_some] at h
      cases h4 : spanQS (k := 0) (fun j : Fin (vs.take bs.length).length => (vs.take bs.length).get j)
        (vs.getD bs.length 0) with
      | none => simp at h4; simp [h4] at h
      | some r =>
        rw [h4, Option.bind_some] at h
        split_ifs at h <;> try (simp at h; done)
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [List.length_map, List.length_finRange, List.length_take, hvE] at *
        simp at hl
        omega

/-- What the builder's `logRel` over `FQ` gives when it finds a relation: the builder's own check. -/
theorem logRel_some_spec {rep : FQRep} {k J : ℕ} {bs : List (FQ (k + J))} {κ : FQ (k + J)}
    {N : ℕ} {m : List ℤ} (h : (opsFQ rep k J).logRel bs κ = some (N, m)) :
    0 < N ∧ m.length = bs.length ∧
      npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 := by
  rw [logRel_eq_pointsFor] at h
  obtain ⟨-, pt, -, -, hpt, -⟩ := List.findSome?_eq_some_iff.1 h
  exact relAt_spec' hpt


section LogHalf

variable {K : Type} [Field K]

/-- Prefix independence: each entry is outside the multiplicative span of the ones before it. -/
def PrefInd (bs : List K) : Prop :=
  ∀ i (hi : i < bs.length), ∀ m : Fin (bs.take i ++ [bs.getD i 0]).length → ℤ,
    (∏ j, (bs.take i ++ [bs.getD i 0]).get j ^ m j) ^ 2 = 1 → m ⟨i, by simp; omega⟩ = 0

/-- The entry at `i` is outside the span of the others (an index-safe form, closed under `=`). -/
def IndepAt (l : List K) (i : ℕ) : Prop :=
  ∀ m : Fin l.length → ℤ, (∏ j, l.get j ^ m j) ^ 2 = 1 → ∀ hi : i < l.length, m ⟨i, hi⟩ = 0

theorem IndepAt.congr {l l' : List K} {i : ℕ} (e : l = l') (h : IndepAt l i) : IndepAt l' i := by
  subst e; exact h

theorem PrefInd.snoc {bs : List K} {κ : K} (h : PrefInd bs)
    (hκ : ∀ m : Fin (bs ++ [κ]).length → ℤ, (∏ i, (bs ++ [κ]).get i ^ m i) ^ 2 = 1 →
      m ⟨bs.length, by simp⟩ = 0) : PrefInd (bs ++ [κ]) := by
  intro i hi m hm
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · have e : bs.take i ++ [bs.getD i 0] = (bs ++ [κ]).take i ++ [(bs ++ [κ]).getD i 0] := by
      rw [List.take_append_of_le_length hi.le, List.getD_append _ _ _ _ hi]
    exact IndepAt.congr e (fun m hm _ => h i hi m hm) m hm _
  · have e : bs ++ [κ] = (bs ++ [κ]).take bs.length ++ [(bs ++ [κ]).getD bs.length 0] := by simp
    exact IndepAt.congr e (fun m hm _ => hκ m hm) m hm _

theorem PrefInd.indep {bs : List K} (h : PrefInd bs) :
    ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0 :=
  indep_of_prefixes bs h

end LogHalf

theorem logBs_zipIdx {K : Type} : ∀ (L : List (LedgerE K)) (n : ℕ),
    ((L.zipIdx n).filterMap fun ei => match ei.1 with
      | .logK _ _ bb _ => some (ei.2, bb) | _ => none).map (·.2) = logBs L
  | [], _ => rfl
  | e :: L, n => by
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases e <;> simp [logBs, logBs_zipIdx L (n + 1)]

end Risch.S2b
