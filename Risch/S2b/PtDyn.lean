import Risch.S2b.IntegrateE

/-!
# ADR 0051 S2b-P1: the headline's proposer `ptDyn` and C-S9d

`ptDyn` (C-D17d) and C-S9c's lawful form, moved verbatim from the draft; C-S9d (`freeE_complete`):
on a free ledger with nonzero log arguments and checked representatives, `freeE` with `ptDyn`
passes. At each entry's `Nat.find` point `decEntry` holds (C-S9c); on a free ledger `relAt` cannot
succeed (its exact check would be a nontrivial relation), so `outSpanAt` holds there. The exp
half is `spanQS`'s exactness against the exponents' `ℚ`-independence.
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.FF Risch.TB Risch.TB.FQOps

/-- **C-S9c, the lead's form (v3.3, R-2; proved from C-S9c)**: for a lawful representative, nonzero
entries suffice. -/
theorem exists_decPt_lawful (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {m : ℕ} (bs : List (FQ m)) (κ : FQ m) (h0 : ∀ b ∈ bs ++ [κ], b ≠ 0) :
    ∃ n, decEntry rep (ptEnum n) bs κ = true :=
  exists_decPt rep bs κ fun b hb => ⟨h0 b hb, by simp [FQOps.rep?, hrep]⟩

/-- **C-D17d (v3.3: per entry). The headline's proposer**: for each entry, a point that decides it
against the entries before it (`FQOps.decPt`, ADR 0055 amendment S″, signed off 2026-12-08: the
first of `nzFuel` points with every coordinate nonzero that decides it, else the first enumerated one
by `Nat.find` over C-S9c; defined at every entry with C-S9c's hypotheses; nothing elsewhere). Computable (S2b-S, 2026-12-08: the
`noncomputable` marker removed, signed off on condition that the unmarked copy is `rfl`-equal). -/
def ptDyn : PtProp := fun rep _ bs =>
  (List.range bs.length).filterMap fun i =>
    if h : ∀ b ∈ bs.take i ++ [bs.getD i 0], b ≠ 0 ∧ (FQOps.rep? rep b).isSome then
      some (FQOps.decPt rep (bs.take i) (bs.getD i 0) h)
    else none

/-! ### Helpers -/

/-- A `foldr` of powers over a zipped list, as a product over the first list's indices (missing
exponents read `0`). -/
theorem foldr_zip_pow {G : Type*} [Field G] :
    ∀ (l : List G) (m : List ℤ), (l.zip m).foldr (fun bm acc => bm.1 ^ bm.2 * acc) 1 =
      ∏ j ∈ Finset.range l.length, l.getD j 0 ^ m.getD j 0
  | [], _ => by simp
  | a :: l, [] => by
    simp
  | a :: l, c :: m => by
    simp only [List.zip_cons_cons, List.foldr_cons, List.length_cons]
    rw [Finset.prod_range_succ', foldr_zip_pow l m]
    simp [mul_comm]

/-- On independent elements (`(Π bⱼ^{mⱼ})² = 1 → m = 0`), no entry has a relation
`bᵢ^{2N} = (Π_{j<i} bⱼ^{mⱼ})²` with `N > 0` to the entries before it. -/
theorem no_prefix_rel {G : Type*} [Field G] (bs : List G)
    (hfree : ∀ m : Fin bs.length → ℤ, (∏ j, bs.get j ^ m j) ^ 2 = 1 → m = 0)
    (hne : ∀ b ∈ bs, b ≠ 0) (i : ℕ) (hi : i < bs.length) (N : ℕ) (hN : 0 < N) (m : List ℤ)
    (h : bs.getD i 0 ^ (2 * N) = (∏ j ∈ Finset.range i, bs.getD j 0 ^ m.getD j 0) ^ 2) : False := by
  classical
  set e : ℕ → ℤ := fun j => if j < i then m.getD j 0 else if j = i then -(N : ℤ) else 0
  have hbi : bs.getD i 0 ≠ 0 := by
    rw [List.getD_eq_getElem _ _ hi]; exact hne _ (List.getElem_mem _)
  have hprod : ∏ j : Fin bs.length, bs.get j ^ e j =
      (∏ j ∈ Finset.range i, bs.getD j 0 ^ m.getD j 0) * bs.getD i 0 ^ (-(N : ℤ)) := by
    rw [Finset.prod_congr rfl (fun (j : Fin bs.length) _ => show bs.get j ^ e j = bs.getD j 0 ^ e j by
        rw [List.getD_eq_getElem _ _ j.2]; rfl),
      Fin.prod_univ_eq_prod_range (fun j => bs.getD j 0 ^ e j) bs.length]
    · rw [← Finset.prod_range_mul_prod_Ico _ (show i + 1 ≤ bs.length by omega),
        Finset.prod_range_succ, Finset.prod_eq_one (s := Finset.Ico (i + 1) bs.length)
          (fun j hj => by
            have := Finset.mem_Ico.1 hj
            simp only [e, show ¬ j < i by omega, show j ≠ i by omega, if_false, zpow_zero]),
        mul_one]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by
          simp [e, Finset.mem_range.1 hj]
      · simp [e]
  have hsq : (∏ j : Fin bs.length, bs.get j ^ e j) ^ 2 = 1 := by
    rw [hprod, mul_pow, ← h, ← zpow_natCast (bs.getD i 0 ^ (-(N : ℤ))) 2, ← zpow_mul,
      ← zpow_natCast (bs.getD i 0) (2 * N), ← zpow_add₀ hbi]
    have : ((2 * N : ℕ) : ℤ) + -(N : ℤ) * ((2 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [this, zpow_zero]
  have := congrFun (hfree _ hsq) ⟨i, hi⟩
  simp [e] at this
  omega


/-- On `ℚ`-independent elements, no entry is in the `ℚ`-span of the entries before it. -/
theorem no_prefix_span {G : Type*} [Field G] [CharZero G] (as : List G)
    (hfree : ∀ r : Fin as.length → ℚ, ∑ j, (r j : G) * as.get j = 0 → r = 0)
    (i : ℕ) (hi : i < as.length) (r : Fin (as.take i).length → ℚ)
    (h : ∑ j, (r j : G) * (as.take i).get j = as.getD i 0) : False := by
  classical
  have hti : (as.take i).length = i := by simp; omega
  set e : ℕ → ℚ := fun j => if hj : j < (as.take i).length then r ⟨j, hj⟩ else if j = i then -1 else 0
  have hsum : ∑ j : Fin as.length, (e j : G) * as.get j = 0 := by
    rw [Finset.sum_congr rfl (fun (j : Fin as.length) _ =>
        show (e j : G) * as.get j = (e j : G) * as.getD j 0 by rw [List.getD_eq_getElem _ _ j.2]; rfl),
      Fin.sum_univ_eq_sum_range (fun j => (e j : G) * as.getD j 0) as.length,
      ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ as.length by omega), Finset.sum_range_succ,
      Finset.sum_eq_zero (s := Finset.Ico (i + 1) as.length) (fun j hj => by
        have := Finset.mem_Ico.1 hj
        simp only [e, show ¬ j < (as.take i).length by omega, show j ≠ i by omega, dif_neg,
          if_false, Rat.cast_zero, zero_mul, not_false_eq_true]), add_zero]
    have h1 : ∑ j ∈ Finset.range i, (e j : G) * as.getD j 0 = as.getD i 0 := by
      rw [← h, ← Fin.sum_univ_eq_sum_range (fun j => (e j : G) * as.getD j 0) i]
      refine Fintype.sum_equiv (finCongr hti.symm) _ _ fun j => ?_
      simp only [e, finCongr_apply, Fin.val_cast, show (j : ℕ) < (as.take i).length by omega,
        dif_pos]
      congr 1
      rw [List.get_eq_getElem, List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
      rfl
    rw [h1]
    simp [e, hti]
  have := congrFun (hfree _ hsum) ⟨i, hi⟩
  simp [e, hti] at this

/-- What a successful `relAt` gives: `N > 0` and its exact check. -/
theorem relAt_spec {rep : FQRep} {k : ℕ} {pt : ℕ → ℚ} {bs : List (FQ k)} {κ : FQ k} {N : ℕ}
    {m : List ℤ} (h : relAt rep pt bs κ = some (N, m)) :
    0 < N ∧ npowB κ (2 * N) = ((bs.zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1) ^ 2 := by
  unfold relAt at h
  cases h1 : (bs ++ [κ]).mapM (evalAt rep pt) with
  | none => simp [h1] at h
  | some qs =>
    simp only [h1, bind, Option.bind_some] at h
    split_ifs at h with h2 <;> try (simp at h; done)
    cases h3 : expVecs qs with
    | none => simp [h3] at h
    | some vs =>
      simp only [h3, Option.bind_some] at h
      cases h4 : spanQS (k := 0) (fun j : Fin (vs.take bs.length).length => (vs.take bs.length).get j)
        (vs.getD bs.length 0) with
      | none => simp at h4; simp [h4] at h
      | some r =>
        rw [h4, Option.bind_some] at h
        split_ifs at h with h5 <;> try (simp at h; done)
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact h5


/-- **C-S9d (S2b-P1). The specialization lemma, completeness direction**: a ledger that is
free (`LedgerFree`), with nonzero log arguments and checked representatives, is certified free
by `freeE` with the headline's proposer. With C-S9b′ (the soundness direction, independence at a
point implies generic independence), `freeE rep ptDyn` decides `LedgerFree`'s log half. -/
theorem freeE_complete (rep : FQRep) (k J : ℕ) (Lg : List (LedgerE (FQ (k + J))))
    (hb : ∀ b ∈ logBs Lg, b ≠ 0 ∧ (FQOps.rep? rep b).isSome)
    (hf : LedgerFree (symsFQ k J) Lg) : freeE rep ptDyn k J Lg = true := by
  unfold freeE
  rw [Bool.or_eq_true]
  right
  unfold ledgerFreeAt
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · generalize hbdef : List.filterMap _ Lg = bs
    have hbs : logBs Lg = bs := by
      rw [← hbdef]; unfold logBs; apply List.filterMap_congr; intro e _; cases e <;> rfl
    have hf1 := hf.1
    rw [hbs] at hb hf1
    rw [hbs]
    intro i hi
    rw [List.mem_range] at hi
    have hmem : ∀ b ∈ bs.take i ++ [bs.getD i 0], b ∈ bs := by
      intro b hb'
      rcases List.mem_append.1 hb' with hb' | hb'
      · exact List.mem_of_mem_take hb'
      · rw [List.mem_singleton.1 hb', List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have hi' : ∀ b ∈ bs.take i ++ [bs.getD i 0], b ≠ 0 ∧ (FQOps.rep? rep b).isSome :=
      fun b hb' => hb b (hmem b hb')
    have hdec := FQOps.decPt_spec rep (bs.take i) (bs.getD i 0) hi'
    set p := FQOps.decPt rep (bs.take i) (bs.getD i 0) hi'
    have hp : p ∈ ptDyn rep bs := by
      unfold ptDyn
      exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, dif_pos hi'⟩
    refine List.any_eq_true.2 ⟨p, hp, ?_⟩
    unfold decEntry at hdec
    rcases Bool.or_eq_true_iff.1 hdec with h | h
    · exact h
    · exfalso
      obtain ⟨⟨N, m⟩, hrel⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨hN, hchk⟩ := relAt_spec hrel
      have hti : (bs.take i).length = i := by simp; omega
      apply no_prefix_rel bs hf1 (fun b hb' => (hb b hb').1) i hi N hN m
      rw [npowB_eq] at hchk
      have hz : ((bs.take i).zip m).foldr (fun bm acc => zpowB bm.1 bm.2 * acc) 1 =
          ((bs.take i).zip m).foldr (fun bm acc => bm.1 ^ bm.2 * acc) 1 := by
        simp only [zpowB_eq]
      rw [hchk, hz, foldr_zip_pow, hti]
      refine congrArg (· ^ 2) (Finset.prod_congr rfl fun j hj => ?_)
      have hj' := Finset.mem_range.1 hj
      rw [List.getD_eq_getElem (bs.take i) 0 (by rw [hti]; exact hj'), List.getElem_take,
        List.getD_eq_getElem bs 0 (by omega)]
  · intro i hi
    rw [List.mem_range] at hi
    set as := Lg.map (·.a (cfFQ rep k J).σ)
    cases hs : spanQS (k := 0) (fun j : Fin (as.take i).length => LvlK.cst 0 ((as.take i).get j))
      (LvlK.cst 0 (as.getD i 0)) with
    | none => dsimp only; rw [hs]; rfl
    | some r =>
      exfalso
      have hc := (spanQS_spec _ _).1 r hs
      unfold combQK at hc
      have hcast : ∀ q : ℚ, (q : LvlK (FQ (k + J)) 0) = LvlK.cst 0 (q : FQ (k + J)) := fun q => by
        rw [map_ratCast]
      have hsum : ∑ x : Fin (as.take i).length, ((r x : ℚ) : LvlK (FQ (k + J)) 0) *
          LvlK.cst 0 ((as.take i).get x) =
          LvlK.cst 0 (∑ x : Fin (as.take i).length, ((r x : ℚ) : FQ (k + J)) * (as.take i).get x) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [map_mul, hcast]
      rw [hsum] at hc
      have hc' := (LvlK.cst (K := FQ (k + J)) 0).injective hc
      exact no_prefix_span as hf.2 i (by simpa [as] using hi) r hc'

end Risch.S2b
