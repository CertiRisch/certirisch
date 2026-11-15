import Risch.NLM.Coeff

/-!
# ADR 0028 stage X4a (part 2): the chain's recursions, and X-S8

The association-list invariants of the functional chain (ADR §2.4): `topDown` solves each
`E_m` for `v_{m−n}` (`topDown_eq`), `bottomUp` solves each `E_m` by `rdeBase` (`bottomUp_spec`),
the classes `j ≠ 0` combine by residue (`classesNZ_ok`). With the coefficient formula
(`Risch/NLM/Coeff.lean`), every coefficient equation holds (`coeff_eq_of_facts`), so the
certificate satisfies its identity exactly (`chainCore_identity`). With `chainCore` never failing
internally (`rdeBase` has no `undecided`/`err` on `ℚ(x)`; `β ≠ 0`, `n ≥ 2` by X-S5), this gives
**X-S8** (`runG0X_total`, Appendix A's statement verbatim).
-/

namespace Risch.NLM.Core

open Risch Risch.Build Risch.Exp CompPoly

/-! ## Association lists -/

@[simp] lemma look_nil (m : ℤ) : look [] m = 0 := rfl

lemma look_cons (k : ℤ) (c : Lvl 0) (acc : List (ℤ × Lvl 0)) (m : ℤ) :
    look ((k, c) :: acc) m = if k = m then c else look acc m := by
  unfold look
  by_cases h : k = m <;> simp [List.find?_cons, h]

lemma look_eq_zero_of_not_key {l : List (ℤ × Lvl 0)} {m : ℤ} (h : ∀ p ∈ l, p.1 ≠ m) :
    look l m = 0 := by
  unfold look
  rw [List.find?_eq_none.mpr (fun p hp => by simpa using h p hp)]
  rfl

lemma look_append_left {l₁ l₂ : List (ℤ × Lvl 0)} {m : ℤ} (h : ∀ p ∈ l₂, p.1 ≠ m) :
    look (l₁ ++ l₂) m = look l₁ m := by
  unfold look
  rw [List.find?_append]
  cases h1 : l₁.find? (fun p => decide (p.1 = m)) with
  | some p => rfl
  | none =>
    rw [List.find?_eq_none.mpr (fun p hp => by simpa using h p hp)]
    rfl

lemma look_append_right {l₁ l₂ : List (ℤ × Lvl 0)} {m : ℤ} (h : ∀ p ∈ l₁, p.1 ≠ m) :
    look (l₁ ++ l₂) m = look l₂ m := by
  unfold look
  rw [List.find?_append, List.find?_eq_none.mpr (fun p hp => by simpa using h p hp)]
  rfl

lemma look_mem {l : List (ℤ × Lvl 0)} {m : ℤ} (h : look l m ≠ 0) : ∃ p ∈ l, p.1 = m ∧ p.2 = look l m := by
  unfold look at *
  cases hf : l.find? (fun p => decide (p.1 = m)) with
  | none => rw [hf] at h; exact absurd rfl h
  | some p =>
    refine ⟨p, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

/-! ## `classDesc` -/

lemma classDesc_eq (lo hi : ℤ) (n j : ℕ) : classDesc lo hi n j =
    ((List.range (hi - lo + 1).toNat).map (fun i : ℕ => hi - (i : ℤ))).filter
      (fun m => m % (n : ℤ) = j) := by
  have hfm : ∀ l : List ℕ, List.flatMap (fun a : ℕ => [(Nat.cast a : ℤ)]) l =
      List.map (Nat.cast : ℕ → ℤ) l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  unfold classDesc
  simp only [List.map_eq_map, List.bind_eq_flatMap, List.pure_def] at *
  simp [hfm, List.map_map, Function.comp_def]

lemma mem_classDesc {lo hi : ℤ} {n j : ℕ} {m : ℤ} :
    m ∈ classDesc lo hi n j ↔ lo ≤ m ∧ m ≤ hi ∧ m % (n : ℤ) = j := by
  rw [classDesc_eq]
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi', rfl⟩, hj⟩; exact ⟨by omega, by omega, hj⟩
  · rintro ⟨h1, h2, hj⟩; exact ⟨⟨(hi - m).toNat, by omega, by omega⟩, hj⟩

lemma classDesc_desc (lo hi : ℤ) (n j : ℕ) : (classDesc lo hi n j).Pairwise (· > ·) := by
  rw [classDesc_eq]
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp fun {a b} h => ?_
  omega

/-! ## `topDown`: the invariant `look acc m = v_m` -/

section TopDown

variable (α β : Lvl 0) (n : ℕ) (F : Lvl 1)

/-- Keys `topDown` does not write keep their value. -/
lemma topDown_other : ∀ (ms : List ℤ) (acc : List (ℤ × Lvl 0)) (k : ℤ),
    (∀ m ∈ ms, k ≠ m - n) → look (topDown α β n F ms acc) k = look acc k := by
  intro ms
  induction ms with
  | nil => intro acc k _; rfl
  | cons m ms ih =>
    intro acc k hk
    rw [topDown, ih _ k (fun m' hm' => hk m' (List.mem_cons_of_mem _ hm')), look_cons,
      if_neg (fun h => hk m (List.mem_cons_self ..) h.symm)]

/-- **`topDown` solves `E_m` for `v_{m−n}`** at each `m` it visits (strictly descending). -/
lemma topDown_eq (hn : 0 < n) : ∀ (ms : List ℤ) (acc : List (ℤ × Lvl 0)),
    ms.Pairwise (· > ·) → ∀ m ∈ ms,
      look (topDown α β n F ms acc) (m - n) =
        (coeffAt F m - Tower.base.D (look (topDown α β n F ms acc) m) -
          ((m : ℚ) : Lvl 0) * α * look (topDown α β n F ms acc) m) /
          ((((m - n : ℤ) : ℚ) : Lvl 0) * β) := by
  intro ms
  induction ms with
  | nil => intro _ _ m hm; simp at hm
  | cons m ms ih =>
    intro acc hp m' hm'
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm' with rfl | hm'
    · rw [topDown]
      set val := (coeffAt F m' - Tower.base.D (look acc m') -
          ((m' : ℚ) : Lvl 0) * α * look acc m') / ((((m' - n : ℤ) : ℚ) : Lvl 0) * β)
      have h1 := topDown_other α β n F ms ((m' - n, val) :: acc) (m' - n)
        (fun m'' hm'' => by have := hp.1 m'' hm''; omega)
      have h2 := topDown_other α β n F ms ((m' - n, val) :: acc) m'
        (fun m'' hm'' => by have := hp.1 m'' hm''; omega)
      rw [h1, h2, look_cons, if_pos rfl, look_cons, if_neg (by omega)]
    · rw [topDown]; exact ih _ hp.2 m' hm'

end TopDown

/-! ## `bottomUp` -/

section BottomUp

variable (α β : Lvl 0) (n : ℕ) (F : Lvl 1)

lemma bottomUp_spec (hn : 0 < n) : ∀ (ms : List ℤ) (acc R : List (ℤ × Lvl 0)),
    ms.Pairwise (· < ·) → bottomUp α β n F ms acc = .ok R →
    (∀ k, k ∉ ms → look R k = look acc k) ∧
    ∀ m ∈ ms, Tower.base.D (look R m) + ((m : ℚ) : Lvl 0) * α * look R m =
      coeffAt F m - (((m - n : ℤ) : ℚ) : Lvl 0) * β * look R (m - n) := by
  intro ms
  induction ms with
  | nil => intro acc R _ h; simp only [bottomUp, Except.ok.injEq] at h; subst h; simp
  | cons m ms ih =>
    intro acc R hp h
    rw [List.pairwise_cons] at hp
    simp only [bottomUp] at h
    split at h
    · rename_i y hy
      obtain ⟨ha, hb⟩ := ih _ R hp.2 h
      have hsol := (rdeBase_spec.1 _ _).2.1 y hy
      have hRm : look R m = y := by
        rw [ha m (fun hm => by have := hp.1 m hm; omega), look_cons, if_pos rfl]
      have hRmn : look R (m - n) = look acc (m - n) := by
        rw [ha (m - n) (fun hm => by have := hp.1 _ hm; omega), look_cons, if_neg (by omega)]
      refine ⟨fun k hk => ?_, fun m' hm' => ?_⟩
      · rw [ha k (fun h' => hk (List.mem_cons_of_mem _ h')), look_cons,
          if_neg (fun h' => hk (by subst h'; exact List.mem_cons_self ..))]
      · rcases List.mem_cons.mp hm' with rfl | hm'
        · rw [hRm, hRmn]
          change Tower.base.D y + _ * y = _ at hsol
          linear_combination hsol
        · exact hb m' hm'
    · cases h
    · cases h

end BottomUp


/-! ## Keys -/

section Keys

variable (α β : Lvl 0) (n : ℕ) (F : Lvl 1)

lemma topDown_keys : ∀ (ms : List ℤ) (acc : List (ℤ × Lvl 0)),
    (topDown α β n F ms acc).map Prod.fst = (ms.map (· - (n : ℤ))).reverse ++ acc.map Prod.fst := by
  intro ms
  induction ms with
  | nil => intro acc; simp [topDown]
  | cons m ms ih => intro acc; rw [topDown, ih]; simp

lemma bottomUp_keys : ∀ (ms : List ℤ) (acc R : List (ℤ × Lvl 0)),
    bottomUp α β n F ms acc = .ok R → R.map Prod.fst = ms.reverse ++ acc.map Prod.fst := by
  intro ms
  induction ms with
  | nil => intro acc R h; simp only [bottomUp, Except.ok.injEq] at h; subst h; simp
  | cons m ms ih =>
    intro acc R h
    simp only [bottomUp] at h
    split at h
    · rw [ih _ R h]; simp
    · cases h
    · cases h

lemma mem_keys {l : List (ℤ × Lvl 0)} {p : ℤ × Lvl 0} (hp : p ∈ l) : p.1 ∈ l.map Prod.fst :=
  List.mem_map_of_mem hp

lemma nodup_shift {ms : List ℤ} (h : ms.Pairwise (· > ·)) :
    ((ms.map (· - (n : ℤ))).reverse).Nodup := by
  rw [List.nodup_reverse]
  exact List.Pairwise.map _ (fun a b (hab : a > b) => by omega) h

end Keys

/-! ## The classes `j ≠ 0` -/

section Classes

variable (α β : Lvl 0) (n : ℕ) (F : Lvl 1) (lo hi : ℤ)

/-- Class `j`'s top-down list. -/
def tdj (j : ℕ) : List (ℤ × Lvl 0) := topDown α β n F (classDesc lo hi n j) []

lemma classNZ_ok {j : ℕ} {R : List (ℤ × Lvl 0)} (h : classNZ α β n F lo hi j = .ok R) :
    R = (tdj α β n F lo hi j).filter (fun p => decide (lo ≤ p.1)) ∧
      ∀ p ∈ tdj α β n F lo hi j, p.1 < lo → p.2 = 0 := by
  unfold classNZ at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hf
    cases h
    refine ⟨rfl, fun p hp hlt => ?_⟩
    have := List.find?_eq_none.mp hf p hp
    simp only [decide_eq_true_eq, not_and, not_not] at this
    exact this hlt

lemma look_filter_lo {T : List (ℤ × Lvl 0)} (hT : ∀ p ∈ T, p.1 < lo → p.2 = 0) (k : ℤ) :
    look (T.filter (fun p => decide (lo ≤ p.1))) k = look T k := by
  by_cases hk : lo ≤ k
  · induction T with
    | nil => rfl
    | cons p T ih =>
      obtain ⟨a, c⟩ := p
      have ih' := ih (fun q hq => hT q (List.mem_cons_of_mem _ hq))
      by_cases ha : lo ≤ a
      · rw [List.filter_cons_of_pos (by simpa using ha), look_cons, look_cons, ih']
      · rw [List.filter_cons_of_neg (by simpa using ha), ih', look_cons, if_neg (by omega)]
  · rw [look_eq_zero_of_not_key (fun p hp => by
      have := (List.mem_filter.mp hp).2; simp at this; omega)]
    by_contra h0
    obtain ⟨p, hp, hpk, hpv⟩ := look_mem (Ne.symm h0)
    exact h0 (by rw [← hpv, hT p hp (by omega)])

variable {n}

lemma tdj_res (hn : 0 < n) {j : ℕ} : ∀ p ∈ tdj α β n F lo hi j, p.1 % (n : ℤ) = j := by
  intro p hp
  have hk := mem_keys hp
  rw [tdj, topDown_keys] at hk
  simp only [List.map_nil, List.append_nil, List.mem_reverse, List.mem_map] at hk
  obtain ⟨m, hm, hpm⟩ := hk
  rw [← hpm, Int.sub_emod_right]
  exact (mem_classDesc.mp hm).2.2

lemma topDown_key {ms : List ℤ} {acc : List (ℤ × Lvl 0)} {p : ℤ × Lvl 0}
    (hp : p ∈ topDown α β n F ms acc) : (∃ m ∈ ms, p.1 = m - n) ∨ p.1 ∈ acc.map Prod.fst := by
  have hk := mem_keys hp
  rw [topDown_keys, List.mem_append, List.mem_reverse, List.mem_map] at hk
  rcases hk with ⟨m, hm, h⟩ | h
  · exact .inl ⟨m, hm, h.symm⟩
  · exact .inr h

lemma tdj_nodup {j : ℕ} : ((tdj α β n F lo hi j).map Prod.fst).Nodup := by
  rw [tdj, topDown_keys, List.map_nil, List.append_nil]
  exact nodup_shift n (classDesc_desc lo hi n j)

lemma tdj_top {j : ℕ} {k : ℤ} (hk : hi - n < k) : look (tdj α β n F lo hi j) k = 0 := by
  rw [tdj, topDown_other _ _ _ _ _ _ _ (fun m hm => by have := (mem_classDesc.mp hm).2.1; omega)]
  rfl

lemma classesNZ_ok (hn : 0 < n) : ∀ (js : List ℕ) (v : List (ℤ × Lvl 0)), js.Nodup →
    classesNZ α β n F lo hi js = .ok v →
    (∀ p ∈ v, ∃ j ∈ js, p.1 % (n : ℤ) = j) ∧ (v.map Prod.fst).Nodup ∧
    (∀ j ∈ js, ∀ k, k % (n : ℤ) = j → look v k = look (tdj α β n F lo hi j) k) ∧
    (∀ k, (∀ j ∈ js, k % (n : ℤ) ≠ j) → look v k = 0) ∧ (∀ p ∈ v, lo ≤ p.1 ∧ p.1 ≤ hi - n) := by
  intro js
  induction js with
  | nil =>
    intro v _ h
    simp only [classesNZ, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | cons j js ih =>
    intro v hnd h
    rw [List.nodup_cons] at hnd
    cases hc : classNZ α β n F lo hi j with
    | error e => simp [classesNZ, hc, bind, Except.bind] at h
    | ok R =>
      cases hr : classesNZ α β n F lo hi js with
      | error e => simp [classesNZ, hc, hr, bind, Except.bind] at h
      | ok rest =>
        simp only [classesNZ, hc, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hR, hR0⟩ := classNZ_ok α β n F lo hi hc
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih rest hnd.2 hr
        have hRres : ∀ p ∈ R, p.1 % (n : ℤ) = j := fun p hp => by
          rw [hR] at hp; exact tdj_res α β F lo hi hn p (List.mem_filter.mp hp).1
        have hRlook : ∀ k, look R k = look (tdj α β n F lo hi j) k := by
          intro k; rw [hR]; exact look_filter_lo lo hR0 k
        refine ⟨fun p hp => ?_, ?_, fun j' hj' k hk => ?_, fun k hk => ?_, fun p hp => ?_⟩
        · rcases List.mem_append.mp hp with hp | hp
          · exact ⟨j, List.mem_cons_self .., hRres p hp⟩
          · obtain ⟨j', hj', h'⟩ := i1 p hp; exact ⟨j', List.mem_cons_of_mem _ hj', h'⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨?_, i2, ?_⟩
          · rw [hR]; exact (tdj_nodup α β F lo hi).sublist (List.filter_sublist.map _)
          · intro a ha b hb hab
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
            obtain ⟨j', hj', h'⟩ := i1 q hq
            have h1 := hRres p hp
            rw [hab, h'] at h1
            have e : j' = j := by exact_mod_cast h1
            exact hnd.1 (e ▸ hj')
        · rcases List.mem_cons.mp hj' with rfl | hj'
          · rw [look_append_left (fun q hq h' => ?_), hRlook]
            obtain ⟨j'', hj'', h''⟩ := i1 q hq
            rw [h', hk] at h''
            have e : j' = j'' := by exact_mod_cast h''
            exact hnd.1 (e ▸ hj'')
          · rw [look_append_right (fun p hp h' => ?_), i3 j' hj' k hk]
            have := hRres p hp
            rw [h', hk] at this
            have e : j' = j := by exact_mod_cast this
            exact hnd.1 (e ▸ hj')
        · rw [look_append_right (fun p hp h' => hk j (List.mem_cons_self ..) (by rw [← h']; exact hRres p hp)),
            i4 k (fun j' hj' => hk j' (List.mem_cons_of_mem _ hj'))]
        · rcases List.mem_append.mp hp with hp | hp
          · rw [hR] at hp
            refine ⟨by simpa using (List.mem_filter.mp hp).2, ?_⟩
            rcases topDown_key α β F (List.mem_filter.mp hp).1 with ⟨m, hm, h'⟩ | h'
            · have := (mem_classDesc.mp hm).2.1; omega
            · simp at h'
          · exact i5 p hp

end Classes

/-! ## The certificate as a Laurent sum -/

lemma foldl_tsum (l : List (ℤ × Lvl 0)) (a : Lvl 1) :
    l.foldl (fun acc p => acc + Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1) a =
      a + (l.map fun p => Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1).sum := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

lemma tsum_eq_lsum {A B : ℤ} : ∀ l : List (ℤ × Lvl 0), (l.map Prod.fst).Nodup →
    (∀ p ∈ l, p.1 ∈ Finset.Icc A B) →
    (l.map fun p => Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1).sum = lsum (look l) A B := by
  intro l
  induction l with
  | nil => intro _ _; simp [lsum]
  | cons p l ih =>
    intro hnd hin
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨k, c⟩ := p
    have hl0 : look l k = 0 := look_eq_zero_of_not_key (fun q hq h => hnd.1 (show k ∈ l.map Prod.fst by rw [← h]; exact List.mem_map_of_mem hq))
    have hlook : look ((k, c) :: l) = fun m => look l m + if k = m then c else 0 := by
      funext m; rw [look_cons]; split_ifs with h
      · subst h; rw [hl0, zero_add]
      · rw [add_zero]
    rw [List.map_cons, List.sum_cons, ih hnd.2 (fun q hq => hin q (List.mem_cons_of_mem _ hq)),
      hlook, ← lsum_add]
    have hk := hin (k, c) (List.mem_cons_self ..)
    have : lsum (fun m => if k = m then c else 0) A B = Lvl.up c * (Lvl.t 0 : Lvl 1) ^ k := by
      unfold lsum
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd hk h)]
      simp
    rw [this]; ring

lemma lsum_single {A B k : ℤ} (hk : k ∈ Finset.Icc A B) (c : Lvl 0) :
    lsum (fun m => if m = k then c else 0) A B = Lvl.up c * (Lvl.t 0 : Lvl 1) ^ k := by
  unfold lsum
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd hk h)]
  simp

section Assemble

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0Chain : Differential (Lvl 0) := ⟨Tower.base.D⟩

variable (α β : Lvl 0) (n : ℕ)

lemma emod_facts (hn : 0 < n) {m : ℤ} (h : m % (n : ℤ) ≠ 0) : m ≠ 0 ∧ m ≠ n := by
  refine ⟨fun h0 => h (by rw [h0, Int.zero_emod]), fun h0 => h (by rw [h0, Int.emod_self])⟩

lemma two_n_le (hn : 0 < n) {m : ℤ} (h : m % (n : ℤ) = 0) (hm : 0 < m) (hmn : m ≠ n) :
    2 * (n : ℤ) ≤ m := by
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hk : 0 < k := by
    by_contra hk; push_neg at hk; nlinarith
  have hk1 : k ≠ 1 := fun h1 => hmn (by rw [h1, mul_one])
  have : 2 ≤ k := by omega
  nlinarith

/-- **Every coefficient equation holds** given the class-by-class facts (ADR §2.4). -/
lemma coeff_eq_of_facts (hn : 0 < n) (F : Lvl 1) (V : ℤ → Lvl 0) (c₀ w : Lvl 0)
    (V1 : ∀ m, m % (n : ℤ) ≠ 0 → -(tPow F : ℤ) ≤ m → m ≤ (F.1.num.natDegree : ℤ) - tPow F →
      dcoef α β n V m = coeffAt F m)
    (V2 : ∀ k, k % (n : ℤ) ≠ 0 → (k < -(tPow F : ℤ) ∨ (F.1.num.natDegree : ℤ) - tPow F - n < k) →
      V k = 0)
    (V3 : ∀ m, m % (n : ℤ) = 0 → -(tPow F : ℤ) ≤ m → m ≤ -1 → dcoef α β n V m = coeffAt F m)
    (V4 : ∀ m, m % (n : ℤ) = 0 → 2 * (n : ℤ) ≤ m → m ≤ (F.1.num.natDegree : ℤ) - tPow F →
      dcoef α β n V m = coeffAt F m)
    (V5 : ∀ k, k % (n : ℤ) = 0 → (k < -(tPow F : ℤ) ∨ k = 0 ∨
      ((F.1.num.natDegree : ℤ) - tPow F - n < k ∧ 0 < k)) → V k = 0)
    (V6 : dcoef α β n V n + c₀ * β = coeffAt F n)
    (V7 : dcoef α β n V 0 + w + c₀ * α = coeffAt F 0) :
    ∀ m, dcoef α β n V m + (if m = 0 then w + c₀ * α else 0) + (if m = n then c₀ * β else 0) =
      coeffAt F m := by
  intro m
  set lo := -(tPow F : ℤ)
  set hi := (F.1.num.natDegree : ℤ) - tPow F
  have hlo : lo ≤ 0 := by simp [lo]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hout : ∀ k, (k < lo ∨ hi < k) → coeffAt F k = 0 := fun k hk =>
    coeffAt_out (fun h => by obtain ⟨a, b⟩ := Finset.mem_Icc.mp h; omega)
  have hdz : ∀ k, V k = 0 → V (k - n) = 0 → dcoef α β n V k = 0 := fun k h1 h2 => by
    simp [dcoef, h1, h2]
  have hres : (m - n) % (n : ℤ) = m % (n : ℤ) := Int.sub_emod_right m n
  by_cases hm : m % (n : ℤ) = 0
  · by_cases h0 : m = 0
    · subst h0; rw [if_pos rfl, if_neg (by omega), add_zero, ← add_assoc]; exact V7
    by_cases hnn : m = n
    · subst hnn; rw [if_neg h0, if_pos rfl, add_zero]; exact V6
    rw [if_neg h0, if_neg hnn, add_zero, add_zero]
    by_cases hlt : m < lo
    · rw [hout m (.inl hlt), hdz m (V5 m hm (.inl hlt)) (V5 _ (by rw [hres]; exact hm) (.inl (by omega)))]
    by_cases hneg : m < 0
    · exact V3 m hm (by omega) (by omega)
    have hpos : 0 < m := by omega
    have h2n := two_n_le n hn hm hpos hnn
    by_cases hhi : m ≤ hi
    · exact V4 m hm h2n hhi
    · rw [hout m (.inr (by omega)), hdz m (V5 m hm (.inr (.inr ⟨by omega, hpos⟩)))
        (V5 _ (by rw [hres]; exact hm) (.inr (.inr ⟨by omega, by omega⟩)))]
  · obtain ⟨h0, hnn⟩ := emod_facts n hn hm
    rw [if_neg h0, if_neg hnn, add_zero, add_zero]
    by_cases hin : lo ≤ m ∧ m ≤ hi
    · exact V1 m hm hin.1 hin.2
    · have hm' : (m - n) % (n : ℤ) ≠ 0 := by rw [hres]; exact hm
      rcases not_and_or.mp hin with h | h
      · rw [hout m (.inl (by omega)), hdz m (V2 m hm (.inl (by omega))) (V2 _ hm' (.inl (by omega)))]
      · rw [hout m (.inr (by omega)), hdz m (V2 m hm (.inr (by omega))) (V2 _ hm' (.inr (by omega)))]

/-- **The identity from the coefficients.** -/
lemma identity_of_coeffs (hn : 0 < n) {F : Lvl 1} (hFL : IsLaurentB F = true) (V : ℤ → Lvl 0)
    (B : ℤ) (hV : ∀ k, k ∉ Finset.Icc (-(tPow F : ℤ)) B → V k = 0)
    (c₀ : ℚ) (w : Lvl 0)
    (hc : ∀ m, dcoef α β n V m + (if m = 0 then w + (c₀ : Lvl 0) * α else 0) +
      (if m = n then (c₀ : Lvl 0) * β else 0) = coeffAt F m) :
    Dη α β n (lsum V (-(tPow F : ℤ)) B) +
      (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F := by
  set lo := -(tPow F : ℤ)
  set hi := (F.1.num.natDegree : ℤ) - tPow F
  set H := max (max B hi) 0 + n
  have hlo : lo ≤ 0 := by simp [lo]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have ht := t_ne_zero1
  have hdz : ∀ k, k ∉ Finset.Icc lo (B + n) → dcoef α β n V k = 0 := fun k hk => by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have h1 : V k = 0 := hV k (by simp only [Finset.mem_Icc]; omega)
    have h2 : V (k - n) = 0 := hV _ (by simp only [Finset.mem_Icc]; omega)
    simp [dcoef, h1, h2]
  have e1 : Dη α β n (lsum V lo B) = lsum (dcoef α β n V) lo H := by
    rw [Dη_lsum α β n V lo B hV]
    exact (lsum_widen (B := B + n) (B' := H) le_rfl (by omega) hdz).symm
  have e2 : (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w =
      lsum (fun m => if m = 0 then w + (c₀ : Lvl 0) * α else 0) lo H +
      lsum (fun m => if m = n then (c₀ : Lvl 0) * β else 0) lo H := by
    rw [lsum_single (by simp only [Finset.mem_Icc]; omega),
      lsum_single (by simp only [Finset.mem_Icc]; omega), Dη_t]
    field_simp
    simp only [map_add, map_mul, map_ratCast, zpow_zero, zpow_natCast]
    ring
  have e3 : F = lsum (coeffAt F) lo H := by
    conv_lhs => rw [laurent_repr hFL]
    exact (lsum_widen le_rfl (by omega) (fun m hm => coeffAt_out hm)).symm
  rw [add_assoc, e1, e2, lsum_add, lsum_add]
  conv_rhs => rw [e3]
  congr 1
  funext m
  rw [← hc m]
  ring

end Assemble

/-- `chainCore`'s `ok` exit, unfolded. -/
lemma chainCore_ok {α β : Lvl 0} {n : ℕ} {F : Lvl 1} {v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
    (h : chainCore α β n F = .ok (v, c₀, w)) :
    ∃ v₁ vneg, classesNZ α β n F (-(tPow F : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F)
        ((List.range n).drop 1) = .ok v₁ ∧
      bottomUp α β n F (classDesc (-(tPow F : ℤ)) (-1) n 0).reverse [] = .ok vneg ∧
      Build.ratOf ((coeffAt F n - Tower.base.D (look (topDown α β n F
          (classDesc (2 * (n : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) n 0) vneg) n) -
          ((n : ℤ) : Lvl 0) * α * look (topDown α β n F
          (classDesc (2 * (n : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) n 0) vneg) n) / β) =
        some c₀ ∧
      w = coeffAt F 0 + ((n : ℤ) : Lvl 0) * β * look (topDown α β n F
          (classDesc (2 * (n : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) n 0) vneg) (-n) -
          (c₀ : Lvl 0) * α ∧
      v = (v₁ ++ topDown α β n F
          (classDesc (2 * (n : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F) n 0) vneg).foldl
          (fun acc p => acc + Lvl.up p.2 * (Lvl.t 0 : Lvl 1) ^ p.1) 0 := by
  unfold chainCore at h
  by_cases hb : β = 0 ∨ n = 0
  · simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hb, if_false, bind, Except.bind, pure, Except.pure] at h
    cases hc : classesNZ α β n F (-(tPow F : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F)
        ((List.range n).drop 1) with
    | error e => rw [hc] at h; cases h
    | ok v₁ =>
      rw [hc] at h
      cases hb2 : bottomUp α β n F (classDesc (-(tPow F : ℤ)) (-1) n 0).reverse [] with
      | error e => rw [hb2] at h; cases h
      | ok vneg =>
        rw [hb2] at h
        dsimp only at h
        split at h
        · rename_i c hc'
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨v₁, vneg, rfl, rfl, ?_, ?_, rfl⟩
          all_goals first | rfl | rw [← hc'] | (push_cast; rfl)
        · simp [throw, throwThe, MonadExceptOf.throw] at h


section Identity

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance instDifferentialLvl0Chain2 : Differential (Lvl 0) := ⟨Tower.base.D⟩

/-- **The chain's certificate satisfies its identity** (X-S8's core): when `chainCore` returns
`ok`, `F = Dη v + c₀·Dη t / t + w` exactly. -/
theorem chainCore_identity {α β : Lvl 0} {n : ℕ} {F : Lvl 1} (hβ : β ≠ 0) (hn : 0 < n)
    (hFL : IsLaurentB F = true) {v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
    (h : chainCore α β n F = .ok (v, c₀, w)) :
    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F := by
  obtain ⟨v₁, vneg, h1, h2, h3, h4, h5⟩ := chainCore_ok h
  set lo := -(tPow F : ℤ) with hlo_def
  set hi := (F.1.num.natDegree : ℤ) - tPow F with hhi_def
  set ms0 := classDesc (2 * (n : ℤ)) hi n 0 with hms0
  set msneg := (classDesc lo (-1) n 0).reverse with hmsneg
  set T0 := topDown α β n F ms0 vneg with hT0
  set L := v₁ ++ T0 with hL
  have hlo : lo ≤ 0 := by simp [lo]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  -- the classes `j ≠ 0`
  have hjs : ((List.range n).drop 1).Nodup := (List.nodup_range).sublist (List.drop_sublist _ _)
  obtain ⟨c1, c2, c3, c4, c5⟩ := classesNZ_ok α β F lo hi hn _ v₁ hjs h1
  have hjs_mem : ∀ j, j ∈ (List.range n).drop 1 ↔ 1 ≤ j ∧ j < n := by
    intro j
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi', rfl⟩
      simp only [List.getElem_drop, List.getElem_range, List.length_drop, List.length_range] at hi' ⊢
      omega
    · rintro ⟨a, b⟩
      exact ⟨j - 1, by simp; omega, by simp; omega⟩
  -- class 0: `bottomUp` below 0, `topDown` from `2n`
  have hpneg : msneg.Pairwise (· < ·) := by
    rw [hmsneg, List.pairwise_reverse]; exact (classDesc_desc lo (-1) n 0).imp (fun h => h)
  obtain ⟨b1, b2⟩ := bottomUp_spec α β n F hn msneg [] vneg hpneg h2
  have hmsneg_mem : ∀ m, m ∈ msneg ↔ lo ≤ m ∧ m ≤ -1 ∧ m % (n : ℤ) = 0 := by
    intro m; rw [hmsneg, List.mem_reverse, mem_classDesc]; simp
  have hvneg0 : ∀ k, k ∉ msneg → look vneg k = 0 := fun k hk => (b1 k hk).trans rfl
  have hvneg_keys : ∀ p ∈ vneg, p.1 ∈ msneg := by
    intro p hp
    have := mem_keys hp
    rw [bottomUp_keys α β n F msneg [] vneg h2] at this
    simpa using this
  have hT0_other : ∀ k : ℤ, (k < (n : ℤ) ∨ hi - n < k) → look T0 k = look vneg k := fun k hk =>
    topDown_other α β n F ms0 vneg k (fun m hm h' => by
      have := mem_classDesc.mp hm; omega)
  have hT0_key : ∀ p ∈ T0, (n ≤ p.1 ∧ p.1 ≤ hi - n) ∨ p.1 ∈ msneg := by
    intro p hp
    rcases topDown_key α β F hp with ⟨m, hm, h'⟩ | h'
    · have := mem_classDesc.mp hm; exact .inl ⟨by omega, by omega⟩
    · obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h'
      exact .inr (hq' ▸ hvneg_keys q hq)
  have hT0_res : ∀ p ∈ T0, p.1 % (n : ℤ) = 0 := by
    intro p hp
    rcases topDown_key α β F hp with ⟨m, hm, h'⟩ | h'
    · rw [h', Int.sub_emod_right]; exact (mem_classDesc.mp hm).2.2
    · obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h'
      rw [← hq']; exact ((hmsneg_mem _).mp (hvneg_keys q hq)).2.2
  have hv1_res : ∀ p ∈ v₁, p.1 % (n : ℤ) ≠ 0 := by
    intro p hp h0
    obtain ⟨j, hj, hj'⟩ := c1 p hp
    have := (hjs_mem j).mp hj
    rw [h0] at hj'; omega
  -- `V = look L`, class by class
  set V := look L with hV
  have hVnz : ∀ k, k % (n : ℤ) ≠ 0 → V k = look v₁ k := fun k hk =>
    look_append_left (fun p hp h' => hk (h' ▸ hT0_res p hp))
  have hVz : ∀ k, k % (n : ℤ) = 0 → V k = look T0 k := fun k hk =>
    look_append_right (fun p hp h' => hv1_res p hp (h' ▸ hk))
  have hres : ∀ m : ℤ, (m - n) % (n : ℤ) = m % (n : ℤ) := fun m => Int.sub_emod_right m n
  have hjof : ∀ m : ℤ, m % (n : ℤ) ≠ 0 → (m % (n : ℤ)).toNat ∈ (List.range n).drop 1 ∧
      m % (n : ℤ) = (((m % (n : ℤ)).toNat : ℕ) : ℤ) := by
    intro m hm
    have h0 := Int.emod_nonneg m (ne_of_gt hn')
    have h1 := Int.emod_lt_of_pos m hn'
    exact ⟨(hjs_mem _).mpr ⟨by omega, by omega⟩, by omega⟩
  have hβ' : ∀ k : ℤ, k ≠ 0 → ((k : ℚ) : Lvl 0) * β ≠ 0 := fun k hk =>
    mul_ne_zero (by exact_mod_cast hk) hβ
  -- the facts
  have V1 : ∀ m, m % (n : ℤ) ≠ 0 → lo ≤ m → m ≤ hi → dcoef α β n V m = coeffAt F m := by
    intro m hm h1' h2'
    obtain ⟨hj, hjeq⟩ := hjof m hm
    set j := (m % (n : ℤ)).toNat
    have hm' : (m - n) % (n : ℤ) ≠ 0 := by rw [hres]; exact hm
    have e1 : V m = look (tdj α β n F lo hi j) m := by rw [hVnz m hm]; exact c3 j hj m hjeq
    have e2 : V (m - n) = look (tdj α β n F lo hi j) (m - n) := by
      rw [hVnz _ hm']; exact c3 j hj _ (by rw [hres]; exact hjeq)
    have hmc : m ∈ classDesc lo hi n j := mem_classDesc.mpr ⟨h1', h2', hjeq⟩
    have htd := topDown_eq α β n F hn (classDesc lo hi n j) [] (classDesc_desc lo hi n j) m hmc
    rw [← tdj, ← e1, ← e2] at htd
    have hne : m - n ≠ 0 := fun h0 => (emod_facts n hn hm).2 (by omega)
    have hd := hβ' (m - n) hne
    unfold dcoef
    rw [htd]
    field_simp
    push_cast
    ring
  have V2 : ∀ k, k % (n : ℤ) ≠ 0 → (k < lo ∨ hi - n < k) → V k = 0 := by
    intro k hk hk'
    rw [hVnz k hk]
    rcases hk' with hk' | hk'
    · exact look_eq_zero_of_not_key (fun p hp h' => by have := (c5 p hp).1; omega)
    · obtain ⟨hj, hjeq⟩ := hjof k hk
      rw [c3 _ hj k hjeq]; exact tdj_top α β F lo hi hk'
  have V3 : ∀ m, m % (n : ℤ) = 0 → lo ≤ m → m ≤ -1 → dcoef α β n V m = coeffAt F m := by
    intro m hm h1' h2'
    have hmm : m ∈ msneg := (hmsneg_mem m).mpr ⟨h1', h2', hm⟩
    have e1 : V m = look vneg m := by rw [hVz m hm, hT0_other m (.inl (by omega))]
    have e2 : V (m - n) = look vneg (m - n) := by
      rw [hVz _ (by rw [hres]; exact hm), hT0_other _ (.inl (by omega))]
    have hb := b2 m hmm
    unfold dcoef
    rw [e1, e2]
    push_cast at hb ⊢
    linear_combination hb
  have V4 : ∀ m, m % (n : ℤ) = 0 → 2 * (n : ℤ) ≤ m → m ≤ hi → dcoef α β n V m = coeffAt F m := by
    intro m hm h1' h2'
    have hmc : m ∈ ms0 := mem_classDesc.mpr ⟨h1', h2', by simpa using hm⟩
    have htd := topDown_eq α β n F hn ms0 vneg (classDesc_desc _ _ n 0) m hmc
    rw [← hT0] at htd
    rw [← hVz m hm, ← hVz _ (by rw [hres]; exact hm)] at htd
    have hmn : ((m : Lvl 0) - (n : Lvl 0)) ≠ 0 := by
      have : ((m - n : ℤ) : Lvl 0) ≠ 0 := by exact_mod_cast (show m - n ≠ 0 by omega)
      push_cast at this; exact this
    unfold dcoef
    rw [htd]
    push_cast
    field_simp
    ring
  have V5 : ∀ k, k % (n : ℤ) = 0 → (k < lo ∨ k = 0 ∨ (hi - n < k ∧ 0 < k)) → V k = 0 := by
    intro k hk hk'
    rw [hVz k hk]
    rcases hk' with hk' | hk' | ⟨hk1, hk2⟩
    · rw [hT0_other k (.inl (by omega))]
      exact hvneg0 k (fun h' => by have := (hmsneg_mem k).mp h'; omega)
    · rw [hT0_other k (.inl (by omega))]
      exact hvneg0 k (fun h' => by have := (hmsneg_mem k).mp h'; omega)
    · rw [hT0_other k (.inr hk1)]
      exact hvneg0 k (fun h' => by have := (hmsneg_mem k).mp h'; omega)
  have hV0 : V 0 = 0 := V5 0 (Int.zero_emod _) (.inr (.inl rfl))
  have V6 : dcoef α β n V n + (c₀ : Lvl 0) * β = coeffAt F n := by
    have hc := ratOf_spec h3
    have hVn : V n = look T0 n := hVz n (Int.emod_self)
    unfold dcoef
    rw [sub_self, hV0, hVn, ← hc]
    field_simp
    push_cast
    ring
  have V7 : dcoef α β n V 0 + w + (c₀ : Lvl 0) * α = coeffAt F 0 := by
    have hVm : V (0 - n) = look T0 (-n) := by
      rw [zero_sub, hVz _ (by rw [Int.neg_emod_self])]
    unfold dcoef
    rw [hV0, hVm, h4, map_zero]
    push_cast
    ring
  have hc := coeff_eq_of_facts α β n hn F V c₀ w V1 V2 V3 V4 V5 V6 V7
  -- the certificate is the Laurent sum of `V`
  have hkeys : ∀ p ∈ L, p.1 ∈ Finset.Icc lo (max hi 0) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have := c5 p hp; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · rcases hT0_key p hp with ⟨a, b⟩ | h'
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := (hmsneg_mem _).mp h'; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hnodup : (L.map Prod.fst).Nodup := by
    rw [hL, List.map_append, List.nodup_append]
    refine ⟨c2, ?_, ?_⟩
    · rw [hT0, topDown_keys, bottomUp_keys α β n F msneg [] vneg h2, List.nodup_append]
      refine ⟨nodup_shift n (classDesc_desc _ _ n 0), ?_, ?_⟩
      · simp only [List.map_nil, List.append_nil, List.nodup_reverse, hmsneg]
        exact (List.Pairwise.imp (fun h => ne_of_gt h) (classDesc_desc lo (-1) n 0))
      · intro a ha b hb hab
        simp only [List.mem_reverse, List.mem_map, List.map_nil, List.append_nil] at ha hb
        obtain ⟨m, hm, rfl⟩ := ha
        have := (mem_classDesc.mp hm).1
        have := ((hmsneg_mem b).mp hb).2.1
        omega
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      exact hv1_res p hp (hab ▸ hT0_res q hq)
  have hvL : v = lsum V lo (max hi 0) := by
    rw [h5, foldl_tsum, zero_add, tsum_eq_lsum L hnodup hkeys]
  rw [hvL]
  exact identity_of_coeffs α β n hn hFL V (max hi 0)
    (fun k hk => look_eq_zero_of_not_key (fun p hp h' => hk (h' ▸ hkeys p hp))) c₀ w hc

end Identity


/-! ## X-S8: the run never refuses -/

lemma bottomUp_not_failed {α β : Lvl 0} {n : ℕ} {F : Lvl 1} : ∀ (ms : List ℤ) (acc : List (ℤ × Lvl 0))
    (msg : String), bottomUp α β n F ms acc ≠ .error (.failed msg) := by
  intro ms
  induction ms with
  | nil => intro acc msg h; simp [bottomUp] at h
  | cons m ms ih =>
    intro acc msg h
    simp only [bottomUp] at h
    have h1 := (rdeBase_spec.1 (((m : ℚ) : Lvl 0) * α) (coeffAt F m -
      (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n))).1
    have h2 := rdeBase_spec.2 (((m : ℚ) : Lvl 0) * α) (coeffAt F m -
      (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n))
    revert h h1 h2
    generalize rdeBase (((m : ℚ) : Lvl 0) * α) (coeffAt F m -
      (((m - n : ℤ) : ℚ) : Lvl 0) * β * look acc (m - n)) = R
    intro h h1 h2
    cases R with
    | sol y => exact ih _ msg h
    | no => cases h
    | undecided qs => exact h2 qs rfl
    | err => exact h1 rfl

lemma classNZ_not_failed {α β : Lvl 0} {n : ℕ} {F : Lvl 1} {lo hi : ℤ} {j : ℕ} (msg : String) :
    classNZ α β n F lo hi j ≠ .error (.failed msg) := by
  unfold classNZ; dsimp only; split <;> simp

lemma classesNZ_not_failed {α β : Lvl 0} {n : ℕ} {F : Lvl 1} {lo hi : ℤ} :
    ∀ (js : List ℕ) (msg : String), classesNZ α β n F lo hi js ≠ .error (.failed msg) := by
  intro js
  induction js with
  | nil => intro msg h; simp [classesNZ, pure, Except.pure] at h
  | cons j js ih =>
    intro msg h
    cases hc : classNZ α β n F lo hi j with
    | error e =>
      simp only [classesNZ, hc, bind, Except.bind, Except.error.injEq] at h
      subst h; exact classNZ_not_failed msg hc
    | ok vj =>
      cases hr : classesNZ α β n F lo hi js with
      | error e =>
        simp only [classesNZ, hc, hr, bind, Except.bind, Except.error.injEq] at h
        subst h; exact ih msg hr
      | ok r => simp [classesNZ, hc, hr, bind, Except.bind, pure, Except.pure] at h

lemma chainCore_not_failed {α β : Lvl 0} {n : ℕ} {F : Lvl 1} (hβ : β ≠ 0) (hn : n ≠ 0)
    (msg : String) : chainCore α β n F ≠ .error (.failed msg) := by
  intro h
  unfold chainCore at h
  have hb : ¬ (β = 0 ∨ n = 0) := by tauto
  simp only [hb, if_false, bind, Except.bind, pure, Except.pure] at h
  cases hc : classesNZ α β n F (-(tPow F : ℤ)) ((F.1.num.natDegree : ℤ) - tPow F)
      ((List.range n).drop 1) with
  | error e =>
    rw [hc] at h; cases h; exact classesNZ_not_failed _ msg hc
  | ok v₁ =>
    rw [hc] at h
    cases hb2 : bottomUp α β n F (classDesc (-(tPow F : ℤ)) (-1) n 0).reverse [] with
    | error e => rw [hb2] at h; cases h; exact bottomUp_not_failed _ _ msg hb2
    | ok vneg =>
      rw [hb2] at h
      dsimp only at h
      split at h
      · simp at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- `toG0X`'s `F` is Laurent (its own check). -/
lemma toG0X_laurent {e : Expr} {P : G0XProblem} (h : toG0X e = some P) : IsLaurentB P.F = true := by
  simp only [toG0X, Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨q, hq, A, hA, hall, hn, hrest⟩ := h
  split at hrest
  · simp only [Option.bind_eq_some_iff, Option.ite_none_left_eq_some, not_or] at hrest
    obtain ⟨ab, -, -, -, s, -, F, -, hL, hPeq⟩ := hrest
    simp only [pure, Option.some.injEq] at hPeq
    subst hPeq
    simpa using hL
  · cases hrest

end Risch.NLM.Core

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp CompPoly Core

/-- **X-S8. Completeness on the class**: on an input the front end accepts, the run never
refuses (the chain never answers `failed`: `rdeBase` has no `undecided`/`err` on `ℚ(x)`,
`rdeBase_spec`; the identity check passes by X-S3's construction). -/
theorem runG0X_total (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) :
    ∀ msg, runG0X e ≠ .refused msg := by
  intro msg hr
  obtain ⟨-, hβ, -, -, -⟩ := g0x_side e P hP
  have hn : P.n ≠ 0 := by have := (toG0X_spec hP).2.1; omega
  have hFL := toG0X_laurent hP
  unfold runG0X at hr
  split at hr
  · rename_i h; rw [h] at hP; cases hP
  · rename_i P' h
    rw [h] at hP; cases hP
    split at hr
    · cases hr
    · cases hr
    · rename_i msg' hc
      unfold chain at hc
      split at hc
      · rename_i v c₀ w hcc
        split_ifs at hc with hid
        exact hid (chainCore_identity hβ (Nat.pos_of_ne_zero hn) hFL hcc)
      · cases hc
      · rename_i msg'' hcc
        exact chainCore_not_failed hβ hn msg'' hcc

end Risch.NLM
