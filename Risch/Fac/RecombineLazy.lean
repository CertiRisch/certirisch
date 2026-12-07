import Risch.Fac.Recombine

/-!
# ADR 0060 §11as (signed off 2026-12-06): F-D6's recombination, lazily

`recombine` (F-D6, signed) builds every sublist of the remaining lifts, filters and merge-sorts them by size,
and repeats this at each of its `r` steps: `2^r` lists per step (1.1.2.4:1689's degree-32 norm has `r = 20`:
67 s). `recombineL` gives the same answer:
* the candidates of each size `s` are generated in `sublists` order (`subsBetween s s`), smallest size first,
  and the search stops at the first divisor (`find?`); a stable sort by size followed by `find?` is exactly this
  (`find?_mergeSort_len`);
* a cheap **constant-term pre-test** runs first: when every lift of `S` is monic, the candidate is monic, and it
  divides `f` only if its constant term `symRep N (Π L_j(0))` divides `f(0)` (`pre_of_divides`);
* the loop stops at the first step that finds nothing (`rstep` then fixes the state).

`recombineL_eq : recombineL = recombine`. The exponential worst case (Zassenhaus) remains: van Hoeij's lattice
recombination is recorded as known debt.
-/

namespace Risch.AlgC

open CompPoly Risch.GC Risch.NumField Polynomial

/-! ## Sublists of bounded size, in `sublists` order -/

theorem flatMap_filter_ite {β γ : Type*} (l : List β) (q : β → Bool) (h : β → List γ) :
    (l.filter q).flatMap h = l.flatMap fun x => if q x then h x else [] := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hq : q a <;> simp [hq, ih]

theorem subsBetween_eq (l : List ℕ) : ∀ lo hi,
    subsBetween lo hi l = l.sublists.filter fun x => decide (lo ≤ x.length ∧ x.length ≤ hi) := by
  induction l with
  | nil => intro lo hi; by_cases h : lo = 0 <;> simp [subsBetween, h]
  | cons a l ih =>
    intro lo hi
    rw [subsBetween, ih, List.sublists_cons, List.bind_eq_flatMap, List.filter_flatMap, flatMap_filter_ite]
    -- both sides are flatMaps over `l.sublists`; compare the pieces
    congr 1
    funext x
    simp only [List.filter_cons, List.filter_nil, List.length_cons]
    split_ifs <;> simp only [decide_eq_true_eq] at * <;> first | omega | simp_all

/-! ## A stable sort by size, then `find?` -/

section SortL

variable {α : Type*} (k : α → ℕ)

/-- Two lists sorted by `k` with the same `k`-classes (in order) are equal. -/
theorem eq_of_pairwise_filters : ∀ {M K : List α}, M.Pairwise (fun a b => k a ≤ k b) →
    K.Pairwise (fun a b => k a ≤ k b) →
    (∀ s, M.filter (fun x => k x == s) = K.filter (fun x => k x == s)) → M = K
  | [], [], _, _, _ => rfl
  | x :: M, [], _, _, h => by simpa using congrArg List.length (h (k x))
  | [], y :: K, _, _, h => by simpa using congrArg List.length (h (k y)) |>.symm
  | x :: M, y :: K, hM, hK, h => by
    have hxy : k x = k y := by
      have h1 := h (k x); have h2 := h (k y)
      simp only [List.filter_cons, beq_self_eq_true, if_true] at h1 h2
      have hy : ∃ z ∈ y :: K, k z = k x := by
        have : x ∈ (y :: K).filter (fun z => k z == k x) := by
          rw [← h (k x)]; simp
        simp only [List.mem_filter] at this; exact ⟨x, this.1, rfl⟩
      have hx : ∃ z ∈ x :: M, k z = k y := by
        have : y ∈ (x :: M).filter (fun z => k z == k y) := by
          rw [h (k y)]; simp
        simp only [List.mem_filter] at this; exact ⟨y, this.1, rfl⟩
      obtain ⟨z, hz, hzk⟩ := hy; obtain ⟨w, hw, hwk⟩ := hx
      have a1 : k y ≤ k x := by
        rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · have := List.rel_of_pairwise_cons hK hz; omega
      have a2 : k x ≤ k y := by
        rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · have := List.rel_of_pairwise_cons hM hw; omega
      omega
    have hs := h (k x)
    simp only [List.filter_cons, beq_self_eq_true, if_true, hxy] at hs
    obtain ⟨rfl, -⟩ := List.cons.inj hs
    congr 1
    refine eq_of_pairwise_filters hM.of_cons hK.of_cons fun s => ?_
    have := h s
    simp only [List.filter_cons] at this
    split_ifs at this
    · exact (List.cons.inj this).2
    · exact this

/-- The size classes of a list, smallest first: `M` sorted by `k` and grouped. -/
theorem pairwise_flatMap_range (L : List α) (B : ℕ) :
    ((List.range B).flatMap fun s => L.filter fun x => k x == s).Pairwise (fun a b => k a ≤ k b) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    simp only [List.mem_filter, beq_iff_eq] at ha hb; omega
  · refine (List.pairwise_lt_range (n := B)).imp fun {s t} hst a ha b hb => ?_
    simp only [List.mem_filter, beq_iff_eq] at ha hb; omega

theorem flatMap_range_single {β : Type*} (X : List β) (s : ℕ) : ∀ B : ℕ,
    ((List.range B).flatMap fun t => if t = s then X else []) = if s < B then X else []
  | 0 => by simp
  | B + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_single X s B]
    by_cases h1 : s < B
    · have : B ≠ s := by omega
      simp [h1, this, show s < B + 1 by omega]
    · by_cases h2 : B = s
      · subst h2; simp
      · simp [h1, h2, show ¬ s < B + 1 by omega]

theorem filter_flatMap_range (L : List α) (B : ℕ) (hB : ∀ x ∈ L, k x < B) (s : ℕ) :
    ((List.range B).flatMap fun t => L.filter fun x => k x == t).filter (fun x => k x == s) =
      L.filter fun x => k x == s := by
  rw [List.filter_flatMap]
  have : ∀ t, (L.filter fun x => k x == t).filter (fun x => k x == s) =
      if t = s then L.filter (fun x => k x == s) else [] := by
    intro t
    rw [List.filter_filter]
    split_ifs with h
    · subst h; congr 1; funext x; simp
    · rw [List.filter_eq_nil_iff]; intro x _; simp only [Bool.and_eq_true, beq_iff_eq, not_and]; omega
  simp only [this, flatMap_range_single]
  split_ifs with h
  · rfl
  · rw [eq_comm, List.filter_eq_nil_iff]; intro x hx; have := hB x hx; simp only [beq_iff_eq]; omega

/-- **A stable sort by `k`, then `find?`, is the search class by class** (smallest `k` first, each class in
`L`'s order). -/
theorem find?_mergeSort_key (L : List α) (B : ℕ) (hB : ∀ x ∈ L, k x < B) (p : α → Bool) :
    (L.mergeSort fun a b => decide (k a ≤ k b)).find? p =
      (List.range B).findSome? fun s => (L.filter fun x => k x == s).find? p := by
  have htrans : ∀ a b c : α, decide (k a ≤ k b) → decide (k b ≤ k c) → decide (k a ≤ k c) := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  have htot : ∀ a b : α, (decide (k a ≤ k b) || decide (k b ≤ k a)) := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hM : (L.mergeSort fun a b => decide (k a ≤ k b)) =
      (List.range B).flatMap fun s => L.filter fun x => k x == s := by
    refine eq_of_pairwise_filters k ?_ (pairwise_flatMap_range k L B) fun s => ?_
    · have := List.pairwise_mergeSort htrans htot L
      exact this.imp fun h => by simpa using h
    · rw [filter_flatMap_range k L B hB s]
      have hsub : List.Sublist (L.filter fun x => k x == s) (L.mergeSort fun a b => decide (k a ≤ k b)) :=
        List.sublist_mergeSort htrans htot
          (List.pairwise_of_forall_mem_list fun a ha b hb => by
            simp only [List.mem_filter, beq_iff_eq] at ha hb; simp [ha.2, hb.2])
          List.filter_sublist
      have hsub' : List.Sublist (L.filter fun x => k x == s)
          ((L.mergeSort fun a b => decide (k a ≤ k b)).filter fun x => k x == s) := by
        have := hsub.filter (fun x => k x == s)
        rwa [List.filter_filter, show (fun x => (k x == s) && (k x == s)) = (fun x => k x == s) by
          funext x; simp] at this
      refine (hsub'.eq_of_length ?_).symm
      exact ((List.mergeSort_perm L _).filter _).length_eq.symm
  rw [hM, List.find?_flatMap]

end SortL

/-! ## The constant-term pre-test -/

section Pre

variable (N : ℕ) [Fact (1 < N)]

private theorem monic_prod_toPoly (l : List (Poly (ZMod N))) (h : ∀ g ∈ l, g.leadingCoeff = 1) :
    (CPolynomial.toPoly l.prod).Monic := by
  rw [Risch.NumField.W1.toPoly_list_prod]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have ha : (CPolynomial.toPoly a).Monic := by
      rw [Polynomial.Monic, ← CPolynomial.leadingCoeff_toPoly]; exact h a (by simp)
    exact ha.mul (ih fun g hg => h g (by simp [hg]))

private theorem coeff_zero_prod_toPoly (l : List (Poly (ZMod N))) :
    l.prod.coeff 0 = (l.map fun g => g.coeff 0).prod := by
  rw [CPolynomial.coeff_toPoly, Risch.NumField.W1.toPoly_list_prod]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.mul_coeff_zero, ih, ← CPolynomial.coeff_toPoly]
    simp

theorem pre_of_divides (ls : List (Poly (ZMod N))) (f : List ℤ) (S : List ℕ)
    (h : (remMonic f (candidate N ls S)).all (· == 0) = true) : preOK N ls f S = true := by
  unfold preOK
  by_cases hm : (S.all fun j => (ls.getD j 0).leadingCoeff == 1) = true
  · rw [hm, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    set G := (S.map fun j => ls.getD j 0).prod with hG
    have hmon : (CPolynomial.toPoly G).Monic := monic_prod_toPoly N _ fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      simpa using List.all_eq_true.1 hm j hj
    have hlc : G.leadingCoeff = 1 := by rw [CPolynomial.leadingCoeff_toPoly]; exact hmon
    have hdvd := (remMonic_eq_zero_iff f _ (candidate_getLast N ls S hlc)).1 h
    obtain ⟨q, hq⟩ := hdvd
    have h0 := congrArg (fun P => Polynomial.coeff P 0) hq
    simp only [Polynomial.mul_coeff_zero, coeff_toPolyZ] at h0
    have hc0 : (candidate N ls S).getD 0 0 = symRep N ((S.map fun j => (ls.getD j 0).coeff 0).prod) := by
      unfold candidate
      simp only
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, ← hG,
        coeff_zero_prod_toPoly, List.map_map]
      rfl
    rw [← hc0, h0]; exact Dvd.intro _ rfl
  · rw [Bool.eq_false_iff.2 hm]; rfl

end Pre

/-! ## The lazy step and loop -/

theorem rstepL_eq (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) (st : List ℤ × List ℕ × List (List ℤ)) :
    rstepL N ls st = rstep N ls st := by
  obtain ⟨f, rem, out⟩ := st
  simp only [rstepL, rstep]
  set ok : List ℕ → Bool := fun S => (!S.isEmpty && S.length < rem.length) &&
    decide (2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ f.length - 1) with hok
  set dv : List ℕ → Bool := fun S => (remMonic f (candidate N ls S)).all (· == 0) with hdv
  set L := (rem.sublists.filter fun S => !S.isEmpty && S.length < rem.length).filter fun S =>
    2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ f.length - 1 with hL
  have hB : ∀ S ∈ L, S.length < rem.length := by
    intro S hS; simp only [hL, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hS; exact hS.1.2.2
  have key : (List.range rem.length).findSome? (fun s => (subsBetween s s rem).find? fun S =>
      ok S && preOK N ls f S && dv S) =
      (L.mergeSort fun a b => decide (a.length ≤ b.length)).find? dv := by
    rw [find?_mergeSort_key List.length L rem.length hB dv]
    congr 1; funext s
    rw [subsBetween_eq, hL]
    simp only [List.filter_filter, List.find?_filter]
    congr 1; funext S
    have hpre : (ok S && preOK N ls f S && dv S) = (ok S && dv S) := by
      by_cases h : dv S = true
      · simp [h, pre_of_divides N ls f S h]
      · simp [Bool.eq_false_iff.2 h]
    rw [hpre]; simp only [hok, List.getD_eq_getElem?_getD]
    by_cases h1 : S.length = s <;> by_cases h2 : S.isEmpty <;>
      by_cases h3 : S.length < rem.length <;>
      by_cases h4 : 2 * (List.map (fun j => (ls[j]?.getD 0).natDegree) S).sum ≤ f.length - 1 <;>
      by_cases h5 : dv S = true <;> simp [h1, h2, h3, h4, h5] <;> omega
  rw [key]
  rfl

theorem goL_eq (N : ℕ) [Fact (1 < N)] (ls : List (Poly (ZMod N))) :
    ∀ k st, goL N ls k st = (rstep N ls)^[k] st
  | 0, _ => rfl
  | k + 1, st => by
    simp only [goL, rstepL_eq, Function.iterate_succ_apply]
    split_ifs with h
    · rw [h]; exact (Function.iterate_fixed h k).symm
    · exact goL_eq N ls k _

private theorem foldl_const_iterate {β γ : Type*} (g : β → β) (l : List γ) (b : β) :
    l.foldl (fun s _ => g s) b = g^[l.length] b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

/-- **`recombineL = recombine`.** -/
theorem recombineL_eq (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) :
    recombineL N fz lifts = recombine N fz lifts := by
  rw [recombine_eq, recombineL, goL_eq, foldl_const_iterate, List.length_range]

end Risch.AlgC
