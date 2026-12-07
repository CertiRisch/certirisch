import Risch.TB.PointFacts

/-!
# ADR 0051 S2b-P1, part P3: `expVecs` succeeds on nonzero rationals

`expVecs qs` refines the numerators and denominators of `qs` to a coprime base (`cbase`, fuel
`Nat.log 2 (Π ns) + 1`), reads each multiplicity (`multB`, fuel `Nat.log 2 n + 1`), and returns
`none` unless every number is rebuilt exactly and the base is checked coprime with elements `> 1`.
Here: for nonzero `qs` it returns `some`.

* Each refinement step replaces `a, b` (with `g = gcd a b > 1`) by `g, a/g, b/g`, dividing the
  product of the list (ones dropped) by `g ≥ 2`, so the fuel suffices (`cbase_spec`).
* No step loses a number: every element of the original list stays in the multiplicative closure
  of the current one.
* Over a pairwise coprime base of numbers `> 1`, an element of the closure is the product of the
  base's powers, and `multB` reads each exponent (`multB_pow_mul`).
-/

namespace Risch.TB.FQOps

open Submonoid

/-! ### `eraseDups` keeps a sublist and every element -/

theorem eraseDupsBy_loop_sublist {α : Type} (r : α → α → Bool) :
    ∀ (as bs : List α), ∃ s, s.Sublist as ∧ List.eraseDupsBy.loop r as bs = bs.reverse ++ s
  | [], bs => ⟨[], List.Sublist.slnil, by simp [List.eraseDupsBy.loop]⟩
  | a :: as, bs => by
    unfold List.eraseDupsBy.loop
    cases h : bs.any (r a) with
    | true =>
      obtain ⟨s, hs, he⟩ := eraseDupsBy_loop_sublist r as bs
      exact ⟨s, hs.cons a, he⟩
    | false =>
      obtain ⟨s, hs, he⟩ := eraseDupsBy_loop_sublist r as (a :: bs)
      exact ⟨a :: s, hs.cons_cons a, by rw [he]; simp⟩

theorem mem_eraseDupsBy_loop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (as bs : List α) (x : α), x ∈ as ∨ x ∈ bs → x ∈ List.eraseDupsBy.loop (· == ·) as bs
  | [], bs, x, h => by
    simp only [List.eraseDupsBy.loop, List.mem_reverse]
    simpa using h
  | a :: as, bs, x, h => by
    unfold List.eraseDupsBy.loop
    cases hb : bs.any (fun y => a == y) with
    | true =>
      apply mem_eraseDupsBy_loop as bs x
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hb
          rw [beq_iff_eq] at hxy
          exact .inr (hxy ▸ hy)
        · exact .inl h
      · exact .inr h
    | false =>
      apply mem_eraseDupsBy_loop as (a :: bs) x
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem eraseDups_sublist (l : List ℕ) : l.eraseDups.Sublist l := by
  obtain ⟨s, hs, he⟩ := eraseDupsBy_loop_sublist (· == ·) l []
  show List.eraseDupsBy.loop _ l [] |>.Sublist l
  rw [he]; simpa using hs

theorem mem_eraseDups_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ∈ l.eraseDups :=
  mem_eraseDupsBy_loop l [] x (.inl h)

/-! ### One refinement step -/

theorem prod_filter_gt_one : ∀ (l : List ℕ), (∀ y ∈ l, y ≠ 0) → (l.filter (· > 1)).prod = l.prod
  | [], _ => rfl
  | y :: l, h => by
    have ih := prod_filter_gt_one l fun z hz => h z (List.mem_cons_of_mem _ hz)
    by_cases hy : 1 < y
    · simp [hy, ih]
    · have : y = 1 := by have := h y List.mem_cons_self; omega
      subst this; simp [ih]

theorem refineStep_none {xs : List ℕ} (h : refineStep xs = none) :
    (xs.filter (· > 1)).Pairwise Nat.Coprime := by
  unfold refineStep at h
  simp only at h
  set F := xs.filter (· > 1) with hF
  have hgt : ∀ y ∈ F, 1 < y := fun y hy => by simpa [hF] using (List.mem_filter.1 hy).2
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.findSome?_eq_none_iff] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 j (List.mem_range.2 hj)
  simp only [hij, ite_true] at h2
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h2
  split_ifs at h2 with hg
  have hi1 := hgt _ (List.getElem_mem hi)
  have hpos : 0 < Nat.gcd F[i] F[j] := Nat.gcd_pos_of_pos_left _ (by omega)
  show Nat.gcd F[i] F[j] = 1
  omega

/-- What one refinement step does: the new list has elements `> 1`, its product times `g ≥ 2` is
the old product, and every old element `> 1` is in the new list's closure. -/
theorem refineStep_some {xs ys : List ℕ} (h : refineStep xs = some ys) :
    (∀ y ∈ ys, 1 < y) ∧ (∃ g, 2 ≤ g ∧ ys.prod * g = (xs.filter (· > 1)).prod) ∧
      ∀ x ∈ xs.filter (· > 1), x ∈ Submonoid.closure {y : ℕ | y ∈ ys} := by
  unfold refineStep at h
  simp only at h
  set F := xs.filter (· > 1) with hF
  have hgt : ∀ y ∈ F, 1 < y := fun y hy => by simpa [hF] using (List.mem_filter.1 hy).2
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, i, l₂, hl, h1, -⟩ := h
  have hi : i < F.length := by
    have : i ∈ List.range F.length := by rw [hl]; simp
    exact List.mem_range.1 this
  rw [List.findSome?_eq_some_iff] at h1
  obtain ⟨m₁, j, m₂, hm, h2, -⟩ := h1
  have hj : j < F.length := by
    have : j ∈ List.range F.length := by rw [hm]; simp
    exact List.mem_range.1 this
  split_ifs at h2 with hij hg
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h2 hg
  simp only [Option.some.injEq] at h2
  subst h2
  set a := F[i]; set b := F[j]; set g := Nat.gcd a b
  have ha : 1 < a := hgt _ (List.getElem_mem hi)
  have hb : 1 < b := hgt _ (List.getElem_mem hj)
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  -- `F` is a permutation of `b :: a :: rest`
  set rest := (F.eraseIdx j).eraseIdx i
  have hij' : i < (F.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have hEi : (F.eraseIdx j)[i] = a := by
    rw [List.getElem_eraseIdx_of_lt]; exact hij
  have hperm : F.Perm (b :: a :: rest) := by
    have p1 := List.getElem_cons_eraseIdx_perm hj
    have p2 := List.getElem_cons_eraseIdx_perm hij'
    rw [hEi] at p2
    exact p1.symm.trans (List.Perm.cons _ p2.symm)
  have hcl : ∀ y ∈ (rest ++ [g, a / g, b / g]).filter (· > 1),
      y ∈ Submonoid.closure {y : ℕ | y ∈ (rest ++ [g, a / g, b / g]).filter (· > 1)} :=
    fun y hy => subset_closure hy
  have hnz : ∀ y ∈ rest ++ [g, a / g, b / g], y ≠ 0 := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · have := hgt y ((List.Perm.subset hperm.symm) (by simp [hy]))
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
      · exact (Nat.div_pos (Nat.le_of_dvd (by omega) hga) (Nat.gcd_pos_of_pos_left _ (by omega))).ne'
      · exact (Nat.div_pos (Nat.le_of_dvd (by omega) hgb) (Nat.gcd_pos_of_pos_left _ (by omega))).ne'
  -- membership of the closure for the list before filtering
  have hmem : ∀ y ∈ rest ++ [g, a / g, b / g],
      y ∈ Submonoid.closure {y : ℕ | y ∈ (rest ++ [g, a / g, b / g]).filter (· > 1)} := by
    intro y hy
    by_cases h1 : 1 < y
    · exact hcl y (List.mem_filter.2 ⟨hy, by simpa using h1⟩)
    · have : y = 1 := by have := hnz y hy; omega
      subst this; exact one_mem _
  refine ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2, ⟨g, by omega, ?_⟩, ?_⟩
  · rw [prod_filter_gt_one _ hnz, hperm.prod_eq]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    have e1 : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
    have e2 : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
    conv_rhs => rw [e1, e2]
    ring
  · intro x hx
    have hx' := (List.Perm.subset hperm) hx
    rcases List.mem_cons.1 hx' with rfl | hx'
    · have := mul_mem (hmem g (by simp)) (hmem (b / g) (by simp))
      rwa [Nat.mul_div_cancel' hgb] at this
    rcases List.mem_cons.1 hx' with rfl | hx'
    · have := mul_mem (hmem g (by simp)) (hmem (a / g) (by simp))
      rwa [Nat.mul_div_cancel' hga] at this
    · exact hmem _ (List.mem_append_left _ hx')


/-! ### `cbase`: the fuel suffices -/

/-- **`cbase` with fuel past `Nat.log 2` of the product** returns a pairwise coprime list of numbers
`> 1` whose closure contains every (nonzero) input. -/
theorem cbase_spec : ∀ (f : ℕ) (xs : List ℕ), (∀ x ∈ xs, x ≠ 0) →
    Nat.log 2 (xs.filter (· > 1)).prod < f →
    (∀ p ∈ cbase f xs, 1 < p) ∧ (cbase f xs).Pairwise Nat.Coprime ∧
      ∀ x ∈ xs, x ∈ Submonoid.closure {y : ℕ | y ∈ cbase f xs}
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, xs, hxs, hf => by
    have hgtF : ∀ y ∈ xs.filter (· > 1), 1 < y := fun y hy => by simpa using (List.mem_filter.1 hy).2
    cases hr : refineStep xs with
    | none =>
      simp only [cbase, hr]
      have hsub := eraseDups_sublist (xs.filter (· > 1))
      refine ⟨fun p hp => hgtF p (hsub.subset hp), (refineStep_none hr).sublist hsub, ?_⟩
      intro x hx
      by_cases h1 : 1 < x
      · exact subset_closure (mem_eraseDups_of_mem (List.mem_filter.2 ⟨hx, by simpa using h1⟩))
      · have : x = 1 := by have := hxs x hx; omega
        subst this; exact one_mem _
    | some ys =>
      simp only [cbase, hr]
      obtain ⟨hys, ⟨g, hg, hprod⟩, hcl⟩ := refineStep_some hr
      have hysF : ys.filter (· > 1) = ys := List.filter_eq_self.2 fun y hy => by simpa using hys y hy
      have hpos : ys.prod ≠ 0 := by
        rw [Ne, List.prod_eq_zero_iff]; intro h0; have := hys 0 h0; omega
      have hlog : Nat.log 2 ys.prod < f := by
        have h2 : ys.prod * 2 ≤ (xs.filter (· > 1)).prod := by
          rw [← hprod]; exact Nat.mul_le_mul_left _ hg
        have := Nat.log_mono_right (b := 2) h2
        rw [Nat.log_mul_base (by norm_num) hpos] at this
        omega
      obtain ⟨h1, h2, h3⟩ := cbase_spec f ys (fun y hy => by have := hys y hy; omega) (by rwa [hysF])
      refine ⟨h1, h2, fun x hx => ?_⟩
      by_cases hx1 : 1 < x
      · have hxc := hcl x (List.mem_filter.2 ⟨hx, by simpa using hx1⟩)
        exact (closure_le.2 fun y hy => h3 y hy) hxc
      · have : x = 1 := by have := hxs x hx; omega
        subst this; exact one_mem _

/-! ### Exponents over a coprime base -/

theorem multB_pow_mul {f R : ℕ} (hf : 1 < f) (hR : 0 < R) (hc : ¬ f ∣ R) :
    ∀ (a fuel : ℕ), a < fuel → multB fuel f (f ^ a * R) = a
  | 0, 0, h => absurd h (Nat.lt_irrefl _)
  | 0, fuel + 1, _ => by
    simp only [multB, pow_zero, one_mul]
    rw [if_neg]; rintro ⟨-, -, h⟩; exact hc (Nat.dvd_of_mod_eq_zero h)
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, fuel + 1, h => by
    have hpos : 0 < f ^ (a + 1) * R := Nat.mul_pos (Nat.pow_pos (by omega)) hR
    simp only [multB]
    rw [if_pos ⟨hf, hpos, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self f (by omega)) R)⟩]
    have : f ^ (a + 1) * R / f = f ^ a * R := by
      rw [pow_succ, mul_comm (f ^ a) f, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [this, multB_pow_mul hf hR hc a fuel (by omega)]

/-- An element of the closure of a duplicate-free list is a product of its powers. -/
theorem exists_exps_of_mem_closure {ps : List ℕ} (hnd : ps.Nodup) {n : ℕ}
    (hn : n ∈ Submonoid.closure {y : ℕ | y ∈ ps}) :
    ∃ e : ℕ → ℕ, n = (ps.map fun p => p ^ e p).prod := by
  induction hn using Submonoid.closure_induction with
  | mem x hx =>
    refine ⟨fun p => if p = x then 1 else 0, ?_⟩
    have hx' : x ∈ ps := hx
    rw [(List.perm_cons_erase hx').map _ |>.prod_eq]
    simp only [List.map_cons, ite_true, pow_one, List.prod_cons]
    have : ((ps.erase x).map fun p => p ^ (if p = x then 1 else 0)) = (ps.erase x).map fun _ => 1 := by
      apply List.map_congr_left
      intro p hp
      rw [if_neg]; · exact pow_zero p
      rintro rfl
      exact (List.Nodup.not_mem_erase hnd) hp
    rw [this]; simp
  | one => exact ⟨fun _ => 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e₁, rfl⟩ := hx
    obtain ⟨e₂, rfl⟩ := hy
    exact ⟨fun p => e₁ p + e₂ p, by rw [← List.prod_map_mul]; simp [pow_add]⟩

/-- Over a pairwise coprime list of numbers `> 1`, `multB` with fuel `Nat.log 2 n + 1` reads the
exponents of an element `n` of its closure, and they rebuild `n`. -/
theorem prod_multB {ps : List ℕ} (hgt : ∀ p ∈ ps, 1 < p) (hcop : ps.Pairwise Nat.Coprime) {n : ℕ}
    (hn : n ∈ Submonoid.closure {y : ℕ | y ∈ ps}) :
    (ps.map fun f => f ^ multB (Nat.log 2 n + 1) f n).prod = n := by
  have hnd : ps.Nodup := hcop.imp_of_mem fun {a b} ha _ hab hne => by
    subst hne; have := hgt a ha; rw [Nat.Coprime, Nat.gcd_self] at hab; omega
  obtain ⟨e, he⟩ := exists_exps_of_mem_closure hnd hn
  have hnpos : 0 < n := by
    rw [Nat.pos_iff_ne_zero, he, Ne, List.prod_eq_zero_iff]
    intro h0
    obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
    exact pow_ne_zero _ (by have := hgt p hp; omega) hp0
  suffices h : ∀ p ∈ ps, multB (Nat.log 2 n + 1) p n = e p by
    rw [List.map_congr_left (fun p hp => by rw [h p hp])]; exact he.symm
  intro p hp
  set R := ((ps.erase p).map fun q => q ^ e q).prod
  have hnR : n = p ^ e p * R := by
    rw [he, ((List.perm_cons_erase hp).map _).prod_eq]; simp [R]
  have hcR : Nat.Coprime p R := by
    rw [Nat.coprime_list_prod_right_iff]
    intro m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    have hqp : q ≠ p := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hq)
    have hq' : q ∈ ps := List.mem_of_mem_erase hq
    have hpq : Nat.Coprime p q :=
      haveI : Std.Symm Nat.Coprime := ⟨fun _ _ h => Nat.Coprime.symm h⟩
      hcop.forall hp hq' hqp.symm
    exact Nat.Coprime.pow_right _ hpq
  have hRpos : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [hnR, h, mul_zero] at hnpos; omega
    · exact h
  have hndvd : ¬ p ∣ R := fun h => by
    have := Nat.Coprime.eq_one_of_dvd hcR h; have := hgt p hp; omega
  rw [hnR, multB_pow_mul (hgt p hp) hRpos hndvd]
  rw [Nat.lt_succ_iff]
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ e p ≤ p ^ e p := Nat.pow_le_pow_left (hgt p hp) _
    _ ≤ p ^ e p * R := Nat.le_mul_of_pos_right _ hRpos

/-! ### `expVecs` succeeds -/

/-- **(P3) `expVecs` returns `some` on nonzero rationals.** -/
theorem expVecs_isSome {qs : List ℚ} (h : ∀ q ∈ qs, q ≠ 0) : (expVecs qs).isSome := by
  unfold expVecs
  dsimp only
  set ns := qs.flatMap fun q => [q.num.natAbs, q.den]
  have hns : ∀ x ∈ ns, x ≠ 0 := by
    intro x hx
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (h q hq))
    · exact q.den_ne_zero
  obtain ⟨hgt, hcop, hcl⟩ := cbase_spec (Nat.log 2 ns.prod + 1) ns hns
    (by rw [prod_filter_gt_one _ hns]; omega)
  set ps := cbase (Nat.log 2 ns.prod + 1) ns
  have hmemN : ∀ q ∈ qs, q.num.natAbs ∈ ns := fun q hq => List.mem_flatMap.2 ⟨q, hq, by simp⟩
  have hmemD : ∀ q ∈ qs, q.den ∈ ns := fun q hq => List.mem_flatMap.2 ⟨q, hq, by simp⟩
  have hok : (qs.all fun q =>
      decide ((ps.map fun f => f ^ multB (Nat.log 2 q.num.natAbs + 1) f q.num.natAbs).prod =
        q.num.natAbs ∧
      (ps.map fun f => f ^ multB (Nat.log 2 q.den + 1) f q.den).prod = q.den)) = true := by
    rw [List.all_eq_true]
    intro q hq
    simp only [decide_eq_true_eq]
    exact ⟨prod_multB hgt hcop (hcl _ (hmemN q hq)), prod_multB hgt hcop (hcl _ (hmemD q hq))⟩
  have hc : (ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun p hp => hgt p hp, hcop⟩
  simp only [hok, hc, Bool.and_self, Bool.not_true]
  simp

end Risch.TB.FQOps
