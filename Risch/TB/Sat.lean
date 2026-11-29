import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Basic
import Risch.TB.ArgI

/-!
# ADR 0055 stage 2b-ii-a′: the saturation invariant (Sat), abstract form

The split radicals are recorded by their root sets (over `ℂ`, after `κ`; level-0 squarefree pieces,
so a radical's order at a root is `0` or `1`). **(Sat)** for a list `R` of root sets: a rational
vector whose point sums `Σᵢ rᵢ·[a ∈ Rᵢ]` are integral at every point is integral (`SatF`).

A new radical `S` keeps (Sat) when it has a **separating functional** (`Sep`): an integral
combination `χ` of point indicators vanishing on every earlier radical and `1` on `S`
(`satF_snoc`). The builder provides `χ = [α]` (an uncovered part) or `[α] − [β]` (a split part of a
covered atom), ADR 0055 "2b-ii-a: L5's purity step needs a new invariant" and its review.
-/

namespace Risch.TB.Sat

variable {α : Type*} [DecidableEq α]

/-- The indicator of `a ∈ S`, as a rational. -/
def ind (S : Finset α) (a : α) : ℚ := if a ∈ S then 1 else 0

/-- An integral combination of point indicators, evaluated on a set. -/
def chi (L : List (α × ℤ)) (S : Finset α) : ℚ := (L.map fun ac => (ac.2 : ℚ) * ind S ac.1).sum

/-- **(Sat)** for a list of root sets. -/
def SatF (R : List (Finset α)) : Prop :=
  ∀ r : Fin R.length → ℚ, (∀ a : α, ∃ z : ℤ, ∑ i, r i * ind (R.get i) a = z) → ∀ i, ∃ z : ℤ, r i = z

/-- A separating functional for a new set `S` against the list `R`. -/
def Sep (R : List (Finset α)) (S : Finset α) : Prop :=
  ∃ L : List (α × ℤ), (∀ T ∈ R, chi L T = 0) ∧ chi L S = 1

theorem satF_nil : SatF ([] : List (Finset α)) := fun _ _ i => Fin.elim0 i

theorem isInt_sum_mul {L : List (α × ℤ)} {f : α → ℚ} (hf : ∀ a, ∃ z : ℤ, f a = z) :
    ∃ z : ℤ, (L.map fun ac => (ac.2 : ℚ) * f ac.1).sum = z := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons ac L ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := hf ac.1
    exact ⟨ac.2 * w + z, by simp [hz, hw]⟩

theorem chi_swap {n : ℕ} (L : List (α × ℤ)) (r : Fin n → ℚ) (R : Fin n → Finset α) :
    (L.map fun ac => (ac.2 : ℚ) * ∑ i, r i * ind (R i) ac.1).sum = ∑ i, r i * chi L (R i) := by
  induction L with
  | nil => simp [chi]
  | cons ac L ih =>
    simp only [chi] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **(Sat) is kept by a separated new radical.** -/
theorem satF_snoc {R : List (Finset α)} {S : Finset α} (hR : SatF R) (hS : Sep R S) :
    SatF (R ++ [S]) := by
  obtain ⟨L, h0, h1⟩ := hS
  intro r hr
  set n := R.length
  have hlen : (R ++ [S]).length = n + 1 := by simp [n]
  -- the last coordinate
  let r' : Fin (n + 1) → ℚ := fun i => r (Fin.cast hlen.symm i)
  have hget : ∀ i : Fin (n + 1), (R ++ [S]).get (Fin.cast hlen.symm i) =
      Fin.lastCases S (fun j => R.get j) i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [List.getElem_append_right, n]
    · simp [List.getElem_append_left, n]
  have hsum : ∀ a, ∑ i, r i * ind ((R ++ [S]).get i) a =
      ∑ i : Fin (n + 1), r' i * ind (Fin.lastCases S (fun j => R.get j) i) a := by
    intro a
    rw [← (Fin.castOrderIso hlen.symm).toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r', RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
    rw [hget]
  have hlast : ∃ z : ℤ, r' (Fin.last n) = z := by
    obtain ⟨z, hz⟩ := isInt_sum_mul (L := L) (f := fun a =>
      ∑ i : Fin (n + 1), r' i * ind (Fin.lastCases S (fun j => R.get j) i) a)
      (fun a => by obtain ⟨z, hz⟩ := hr a; exact ⟨z, by rw [← hsum, hz]⟩)
    refine ⟨z, ?_⟩
    rw [chi_swap, Fin.sum_univ_castSucc] at hz
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, h1, mul_one] at hz
    rw [Finset.sum_eq_zero (fun i _ => by rw [h0 _ (List.get_mem R i), mul_zero]), zero_add] at hz
    exact hz
  obtain ⟨zl, hzl⟩ := hlast
  have hold : ∀ j : Fin n, ∃ z : ℤ, r' j.castSucc = z := by
    refine hR (fun j => r' j.castSucc) fun a => ?_
    obtain ⟨z, hz⟩ := hr a
    refine ⟨z - zl * (if a ∈ S then 1 else 0), ?_⟩
    rw [hsum, Fin.sum_univ_castSucc] at hz
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hz
    rw [hzl] at hz
    push_cast
    rw [← hz]
    simp [ind]
    rfl
  intro i
  have := Fin.lastCases (motive := fun k => ∃ z : ℤ, r' k = z) ⟨zl, hzl⟩ hold (Fin.cast hlen i)
  simpa [r'] using this

/-! ## `insertF` on root sets -/

section InsRS

open CompPoly

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F] [DecidableEq F]

/-- The root-set axioms on a class `Q` of pieces (squarefree, after `κ`): gcd is intersection,
an exact monic division is difference, nonconstant means a root, constant means none. -/
structure RSAx (Q : Poly F → Prop) (rs : Poly F → Finset ℂ) : Prop where
  gcd : ∀ a b, Q a → Q b → (CPolynomial.gcdMonic a b).natDegree ≠ 0 →
    Q (CPolynomial.gcdMonic a b) ∧ rs (CPolynomial.gcdMonic a b) = rs a ∩ rs b
  gcd0 : ∀ a b, Q a → Q b → (CPolynomial.gcdMonic a b).natDegree = 0 → Disjoint (rs a) (rs b)
  div : ∀ a g, Q a → Q g → (tp g).Monic → tp g ∣ tp a →
    (Q (a / g) ∨ (a / g).natDegree = 0) ∧ rs (a / g) = rs a \ rs g
  ne : ∀ a, Q a → a.natDegree ≠ 0 → (rs a).Nonempty
  zero : ∀ a : Poly F, a.natDegree = 0 → rs a = ∅

variable {Q : Poly F → Prop} {rs : Poly F → Finset ℂ}

/-- What one `insertF` does to root sets. -/
def InsRS (rs : Poly F → Finset ℂ) (B : List (Poly F × Bool)) (p : Poly F)
    (r : List (Poly F × Bool) × List (Poly F) × List (Poly F)) : Prop :=
  r.1.Pairwise (fun x y => Disjoint (rs x.1) (rs y.1)) ∧
  (∀ e ∈ r.1, (∃ e' ∈ B, e'.2 = e.2 ∧ rs e.1 ⊆ rs e'.1) ∨
    (e.2 = false ∧ rs e.1 ⊆ rs p ∧ ∀ e' ∈ B, Disjoint (rs e.1) (rs e'.1))) ∧
  (∀ e' ∈ B, ∀ a ∈ rs e'.1, ∃ e ∈ r.1, e.2 = e'.2 ∧ a ∈ rs e.1) ∧
  (∀ x ∈ r.2.2, rs x ⊆ rs p ∧ (∃ e ∈ r.1, e.1 = x)) ∧
  (∀ a ∈ rs p, ∃ x ∈ r.2.2, a ∈ rs x) ∧
  (∀ g ∈ r.2.1, g ∈ r.2.2 ∧ (g, true) ∈ r.1 ∧ ∃ e ∈ B, e.2 = true ∧
    ∃ α β, α ∈ rs g ∧ α ∈ rs e.1 ∧ β ∈ rs e.1 ∧ β ∉ rs p) ∧
  r.2.2.Pairwise (fun x y => Disjoint (rs x) (rs y)) ∧ r.2.1.Sublist r.2.2

theorem insertF_rs (h : RSAx Q rs) : ∀ (B : List (Poly F × Bool)) (p : Poly F),
    (∀ e ∈ B, Q e.1 ∧ e.1.natDegree ≠ 0) → B.Pairwise (fun x y => Disjoint (rs x.1) (rs y.1)) →
    (Q p ∨ p.natDegree = 0) → InsRS rs B p (insertF B p)
  | [], p, _, _, hp => by
    unfold insertF
    split_ifs with h0
    · refine ⟨List.Pairwise.nil, by simp, by simp, by simp, fun a ha => ?_, by simp,
        List.Pairwise.nil, List.Sublist.slnil⟩
      rw [h.zero p h0] at ha; simp at ha
    · refine ⟨List.pairwise_singleton _ _, ?_, by simp, ?_, ?_, by simp, List.pairwise_singleton _ _,
        List.nil_sublist _⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he
        exact Or.inr ⟨rfl, subset_rfl, by simp⟩
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact ⟨subset_rfl, _, List.mem_singleton_self _, rfl⟩
      · intro a ha; exact ⟨p, List.mem_singleton_self _, ha⟩
  | (q, cv) :: B, p, hB, hpw, hp => by
    have hq := hB _ (List.mem_cons_self ..)
    have hB' : ∀ e ∈ B, Q e.1 ∧ e.1.natDegree ≠ 0 := fun e he => hB e (List.mem_cons_of_mem _ he)
    obtain ⟨hqB, hpw'⟩ := List.pairwise_cons.mp hpw
    unfold insertF
    dsimp only
    by_cases h0 : p.natDegree = 0
    · rw [if_pos h0]
      have hz := h.zero p h0
      refine ⟨hpw, fun e he => Or.inl ⟨e, he, rfl, subset_rfl⟩,
        fun e' he' a ha => ⟨e', he', rfl, ha⟩, by simp, fun a ha => by rw [hz] at ha; simp at ha,
        by simp, List.Pairwise.nil, List.Sublist.slnil⟩
    rw [if_neg h0]
    have hpQ := hp.resolve_right h0
    by_cases h1 : (CPolynomial.gcdMonic q p).natDegree = 0
    · rw [if_pos h1]
      have hdj := h.gcd0 q p hq.1 hpQ h1
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := insertF_rs h B p hB' hpw' hp
      refine ⟨?_, ?_, ?_, ?_, r5, ?_, r7, r8⟩
      · refine List.pairwise_cons.mpr ⟨fun e he => ?_, r1⟩
        rcases r2 e he with ⟨e', he', -, hs⟩ | ⟨-, hs, -⟩
        · exact (hqB e' he').mono_right hs
        · exact hdj.mono_right hs
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inl ⟨_, List.mem_cons_self .., rfl, subset_rfl⟩
        rcases r2 e he with ⟨e', he', h2, hs⟩ | ⟨h2, hs, hd⟩
        · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h2, hs⟩
        · refine Or.inr ⟨h2, hs, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact (hdj.mono_right hs).symm
          · exact hd e' he'
      · intro e' he' a ha
        rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨_, List.mem_cons_self .., rfl, ha⟩
        · obtain ⟨e, he, h2, ha'⟩ := r3 e' he' a ha
          exact ⟨e, List.mem_cons_of_mem _ he, h2, ha'⟩
      · intro x hx
        obtain ⟨hs, e, he, hex⟩ := r4 x hx
        exact ⟨hs, e, List.mem_cons_of_mem _ he, hex⟩
      · intro g hg
        obtain ⟨g1, g2, e, he, h2, α, β, h3⟩ := r6 g hg
        exact ⟨g1, List.mem_cons_of_mem _ g2, e, List.mem_cons_of_mem _ he, h2, α, β, h3⟩
    rw [if_neg h1]
    set g := CPolynomial.gcdMonic q p with hgdef
    obtain ⟨hgQ, hgrs⟩ := h.gcd q p hq.1 hpQ h1
    obtain ⟨gm, gq, gp⟩ := Risch.TB.AI.gcd_facts q p h1
    obtain ⟨hpgQ, hpgrs⟩ := h.div p g hpQ hgQ gm gp
    obtain ⟨hqgQ, hqgrs⟩ := h.div q g hq.1 hgQ gm gq
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := insertF_rs h B (p / g) hB' hpw' hpgQ
    have hsub : ∀ e ∈ (insertF B (p / g)).1, (∃ e' ∈ B, e'.2 = e.2 ∧ rs e.1 ⊆ rs e'.1) ∨
        (e.2 = false ∧ rs e.1 ⊆ rs p \ rs g ∧ ∀ e' ∈ B, Disjoint (rs e.1) (rs e'.1)) := by
      intro e he; rw [← hpgrs]; exact r2 e he
    -- the new atoms g and q/g
    have hgq : rs g ⊆ rs q := by rw [hgrs]; exact Finset.inter_subset_left
    have hgp : rs g ⊆ rs p := by rw [hgrs]; exact Finset.inter_subset_right
    have hdisjB : ∀ e ∈ (insertF B (p / g)).1, Disjoint (rs q) (rs e.1) := by
      intro e he
      rcases hsub e he with ⟨e', he', -, hs⟩ | ⟨-, hs, -⟩
      · exact (hqB e' he').mono_right hs
      · refine Finset.disjoint_left.mpr fun a haq hae => ?_
        have := hs hae
        simp only [Finset.mem_sdiff] at this
        exact this.2 (by rw [hgrs]; exact Finset.mem_inter.mpr ⟨haq, this.1⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- pairwise disjointness
      have hgqd : Disjoint (rs g) (rs (q / g)) := by rw [hqgrs]; exact Finset.disjoint_sdiff
      simp only [List.cons_append]
      refine List.pairwise_cons.mpr ⟨fun e he => ?_, ?_⟩
      · rcases List.mem_append.mp he with he | he
        · split_ifs at he
          · simp at he
          · simp only [List.mem_singleton] at he; subst he; exact hgqd
        · exact (hdisjB e he).mono_left hgq
      · split_ifs
        · exact r1
        · refine List.pairwise_cons.mpr ⟨fun e he => ?_, r1⟩
          have : rs (q / g) ⊆ rs q := by rw [hqgrs]; exact Finset.sdiff_subset
          exact (hdisjB e he).mono_left this
    · intro e he
      simp only [List.cons_append, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact Or.inl ⟨_, List.mem_cons_self .., rfl, hgq⟩
      · split_ifs at he
        · simp at he
        · simp only [List.mem_singleton] at he; subst he
          exact Or.inl ⟨_, List.mem_cons_self .., rfl, by rw [hqgrs]; exact Finset.sdiff_subset⟩
      · rcases hsub e he with ⟨e', he', h2, hs⟩ | ⟨h2, hs, hd⟩
        · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h2, hs⟩
        · refine Or.inr ⟨h2, hs.trans Finset.sdiff_subset, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact (hdisjB e he).symm
          · exact hd e' he'
    · intro e' he' a ha
      rcases List.mem_cons.mp he' with rfl | he'
      · by_cases hag : a ∈ rs g
        · exact ⟨(g, cv), List.mem_cons_self .., rfl, hag⟩
        · have haq : a ∈ rs (q / g) := by rw [hqgrs]; exact Finset.mem_sdiff.mpr ⟨ha, hag⟩
          have hq0 : (q / g).natDegree ≠ 0 := fun h0' => by
            rw [h.zero _ h0'] at haq; simp at haq
          refine ⟨(q / g, cv), ?_, rfl, haq⟩
          simp only [List.cons_append, List.mem_cons, List.mem_append]
          refine Or.inr (Or.inl ?_)
          rw [if_neg hq0]; exact List.mem_singleton_self _
      · obtain ⟨e, he, h2, ha'⟩ := r3 e' he' a ha
        exact ⟨e, by simp only [List.cons_append, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr he),
          h2, ha'⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hgp, _, List.mem_cons_self .., rfl⟩
      · obtain ⟨hs, e, he, hex⟩ := r4 x hx
        refine ⟨hs.trans (by rw [hpgrs]; exact Finset.sdiff_subset), e, ?_, hex⟩
        simp only [List.cons_append, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr he)
    · intro a ha
      by_cases hag : a ∈ rs g
      · exact ⟨g, List.mem_cons_self .., hag⟩
      · obtain ⟨x, hx, hax⟩ := r5 a (by rw [hpgrs]; exact Finset.mem_sdiff.mpr ⟨ha, hag⟩)
        exact ⟨x, List.mem_cons_of_mem _ hx, hax⟩
    · intro g' hg'
      simp only [List.mem_append] at hg'
      rcases hg' with hg' | hg'
      · split_ifs at hg' with hc
        · simp only [List.mem_singleton] at hg'; subst hg'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨hcv, hq'⟩ := hc
          subst hcv
          have hq0 : (q / g).natDegree ≠ 0 := Nat.pos_iff_ne_zero.mp hq'
          obtain ⟨β, hβ⟩ := h.ne _ (hqgQ.resolve_right hq0) hq0
          obtain ⟨α, hα⟩ := h.ne _ hgQ h1
          rw [hqgrs] at hβ
          simp only [Finset.mem_sdiff] at hβ
          refine ⟨List.mem_cons_self .., List.mem_cons_self .., _, List.mem_cons_self .., rfl, α, β, hα,
            hgq hα, hβ.1, fun hβp => hβ.2 (by rw [hgrs]; exact Finset.mem_inter.mpr ⟨hβ.1, hβp⟩)⟩
        · simp at hg'
      · obtain ⟨g1, g2, e, he, h2, α, β, hα, hαe, hβe, hβp⟩ := r6 g' hg'
        refine ⟨List.mem_cons_of_mem _ g1, ?_, e, List.mem_cons_of_mem _ he, h2, α, β, hα, hαe, hβe,
          fun hβp' => ?_⟩
        · simp only [List.cons_append, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr g2)
        · apply hβp; rw [hpgrs]
          refine Finset.mem_sdiff.mpr ⟨hβp', fun hβg => ?_⟩
          exact Finset.disjoint_left.mp (hqB e he) (hgq hβg) hβe
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, r7⟩
      have hs := (r4 x hx).1
      rw [hpgrs] at hs
      exact Finset.disjoint_left.mpr fun a hag hax => (Finset.mem_sdiff.mp (hs hax)).2 hag
    · split_ifs <;> first | exact r8.cons₂ _ | exact r8.cons _

end InsRS

end Risch.TB.Sat
