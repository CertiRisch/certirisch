import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Basic
import Risch.TB.ArgI

/-!
# ADR 0055 stage 2b-ii-a′: the saturation invariant (Sat), abstract form

The split radicals are recorded by their root sets (abstract points `α`: roots over `ℂ` after `κ` for
`sfIn`; irreducible factors per level for ADR 0063; level-0 squarefree pieces,
so a radical's order at a root is `0` or `1`). **(Sat)** for a list `R` of root sets: a rational
vector whose point sums `Σᵢ rᵢ·[a ∈ Rᵢ]` are integral at every point is integral (`SatF`).

A new radical `S` keeps (Sat) when it has a **separating functional** (`Sep`): an integral
combination `χ` of point indicators vanishing on every earlier radical and `1` on `S`
(`satF_snoc`). The builder provides `χ = [α]` (an uncovered part) or `[α] − [β]` (a split part of a
covered atom), ADR 0055 "2b-ii-a: L5's purity step needs a new invariant" and its review.
-/

namespace Risch.TB.Sat

set_option linter.unusedSectionVars false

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
structure RSAx (Q : Poly F → Prop) (rs : Poly F → Finset α) : Prop where
  gcd : ∀ a b, Q a → Q b → (CPolynomial.gcdMonic a b).natDegree ≠ 0 →
    Q (CPolynomial.gcdMonic a b) ∧ rs (CPolynomial.gcdMonic a b) = rs a ∩ rs b
  gcd0 : ∀ a b, Q a → Q b → (CPolynomial.gcdMonic a b).natDegree = 0 → Disjoint (rs a) (rs b)
  div : ∀ a g, Q a → Q g → (tp g).Monic → tp g ∣ tp a →
    (Q (a / g) ∨ (a / g).natDegree = 0) ∧ rs (a / g) = rs a \ rs g
  ne : ∀ a, Q a → a.natDegree ≠ 0 → (rs a).Nonempty
  zero : ∀ a : Poly F, a.natDegree = 0 → rs a = ∅

variable {Q : Poly F → Prop} {rs : Poly F → Finset α}

/-- What one `insertF` does to root sets. -/
def InsRS (rs : Poly F → Finset α) (B : List (Poly F × Bool)) (p : Poly F)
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

/-! ## One level-0 piece of `splitIn` -/

section SplitStep

open CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {Q : Poly K → Prop} {rs : Poly K → Finset α}

/-- A radical's root set is a union of covered atoms of the level-0 base (review P1: one way only). -/
def UC (rs : Poly K → Finset α) (L : List (Poly K × Bool)) (R : Finset α) : Prop :=
  (∀ e ∈ L, e.2 = true → rs e.1 ⊆ R ∨ Disjoint (rs e.1) R) ∧ (∀ a ∈ R, ∃ e ∈ L, e.2 = true ∧ a ∈ rs e.1)

/-- The level-0 base in class: pieces in `Q`, nonconstant, pairwise disjoint root sets. -/
def BasOK (Q : Poly K → Prop) (rs : Poly K → Finset α) (L : List (Poly K × Bool)) : Prop :=
  (∀ e ∈ L, Q e.1 ∧ e.1.natDegree ≠ 0) ∧ L.Pairwise (fun x y => Disjoint (rs x.1) (rs y.1))

/-- A witness's separating data against the radicals `R`: a root `α` of it, outside every `T ∈ R`,
or paired with a root `β` outside it that every `T ∈ R` contains exactly when it contains `α`. -/
def ChiD (rs : Poly K → Finset α) (R : List (Finset α)) (a : Poly K) : Prop :=
  ∃ α ∈ rs a, (∀ T ∈ R, α ∉ T) ∨ ∃ β, β ∉ rs a ∧ ∀ T ∈ R, (α ∈ T ↔ β ∈ T)

theorem ChiD.sep {R : List (Finset α)} {a : Poly K} (h : ChiD rs R a) : Sep R (rs a) := by
  obtain ⟨α, hα, h1 | ⟨β, hβ, h2⟩⟩ := h
  · refine ⟨[(α, 1)], fun T hT => ?_, ?_⟩
    · simp [chi, ind, h1 T hT]
    · simp [chi, ind, hα]
  · refine ⟨[(α, 1), (β, -1)], fun T hT => ?_, ?_⟩
    · simp only [chi, ind, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases hαT : α ∈ T
      · simp [hαT, (h2 T hT).mp hαT]
      · simp [hαT, show β ∉ T from fun h' => hαT ((h2 T hT).mpr h')]
    · simp [chi, ind, hα, hβ]

theorem ChiD.mono {R R' : List (Finset α)} (hR : ∀ T ∈ R', T ∈ R) {a : Poly K} (h : ChiD rs R a) :
    ChiD rs R' a := by
  obtain ⟨α, hα, h1 | ⟨β, hβ, h2⟩⟩ := h
  · exact ⟨α, hα, Or.inl fun T hT => h1 T (hR T hT)⟩
  · exact ⟨α, hα, Or.inr ⟨β, hβ, fun T hT => h2 T (hR T hT)⟩⟩

/-- The separating data along a list of level-0 witnesses, each against the radicals and the earlier
witnesses. -/
def ChiL (rs : Poly K → Finset α) : List (Finset α) → List (Poly K) → Prop
  | _, [] => True
  | R, a :: t => ChiD rs R a ∧ ChiL rs (R ++ [rs a]) t

theorem ChiL.mono : ∀ {R R' : List (Finset α)} {ws : List (Poly K)}, (∀ T ∈ R', T ∈ R) →
    ChiL rs R ws → ChiL rs R' ws
  | _, _, [], _, _ => trivial
  | _, _, a :: t, hR, ⟨h1, h2⟩ =>
    ⟨h1.mono hR, ChiL.mono (fun T hT => by
      rcases List.mem_append.mp hT with hT | hT
      · exact List.mem_append_left _ (hR T hT)
      · exact List.mem_append_right _ hT) h2⟩

/-- Separating data for a pairwise-disjoint list of witnesses from per-witness data against `R`
(the `β`s outside every witness). -/
theorem chiL_of (R : List (Finset α)) : ∀ (ws : List (Poly K)),
    ws.Pairwise (fun x y => Disjoint (rs x) (rs y)) →
    (∀ w ∈ ws, ∃ α ∈ rs w, (∀ T ∈ R, α ∉ T) ∨ ∃ β, (∀ w' ∈ ws, β ∉ rs w') ∧ ∀ T ∈ R, (α ∈ T ↔ β ∈ T)) →
    ChiL rs R ws
  | [], _, _ => trivial
  | w :: t, hpw, hd => by
    obtain ⟨hw, ht⟩ := List.pairwise_cons.mp hpw
    refine ⟨?_, chiL_of (R ++ [rs w]) t ht fun w' hw' => ?_⟩
    · obtain ⟨α, hα, h1 | ⟨β, hβ, h2⟩⟩ := hd w (List.mem_cons_self ..)
      · exact ⟨α, hα, Or.inl h1⟩
      · exact ⟨α, hα, Or.inr ⟨β, hβ w (List.mem_cons_self ..), h2⟩⟩
    · obtain ⟨α, hα, h1 | ⟨β, hβ, h2⟩⟩ := hd w' (List.mem_cons_of_mem _ hw')
      · refine ⟨α, hα, Or.inl fun T hT => ?_⟩
        rcases List.mem_append.mp hT with hT | hT
        · exact h1 T hT
        · rw [List.mem_singleton] at hT; subst hT
          exact fun h' => Finset.disjoint_left.mp (hw w' hw') h' hα
      · refine ⟨α, hα, Or.inr ⟨β, fun w'' hw'' => hβ w'' (List.mem_cons_of_mem _ hw''), fun T hT => ?_⟩⟩
        rcases List.mem_append.mp hT with hT | hT
        · exact h2 T hT
        · rw [List.mem_singleton] at hT; subst hT
          refine ⟨fun h' => (Finset.disjoint_left.mp (hw w' hw') h' hα).elim,
            fun h' => (hβ w (List.mem_cons_self ..) h').elim⟩

/-- In a pairwise-disjoint list of entries, a nonempty entry's piece names only itself. -/
theorem entry_unique {L : List (Poly K × Bool)} (hL : L.Pairwise (fun x y => Disjoint (rs x.1) (rs y.1)))
    {y : Poly K} {f : Bool} (hy : (y, f) ∈ L) (hne : (rs y).Nonempty) :
    ∀ e ∈ L, e.1 = y → e = (y, f) := by
  intro e he hey
  by_contra hne'
  haveI : Std.Symm (fun x y : Poly K × Bool => Disjoint (rs x.1) (rs y.1)) := ⟨fun _ _ h => h.symm⟩
  have := hL.forall he hy hne'
  rw [hey] at this
  exact (Finset.disjoint_self_iff_empty _).mp this ▸ hne |> fun h => by simp at h

end SplitStep

section SplitStep2

open CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {Q : Poly K → Prop} {rs : Poly K → Finset α}

theorem uncov_disj {L : List (Poly K × Bool)} (hL : L.Pairwise (fun x y => Disjoint (rs x.1) (rs y.1)))
    {T : Finset α} (hT : UC rs L T) {e0 : Poly K × Bool} (he0 : e0 ∈ L) (hf : e0.2 = false) :
    Disjoint (rs e0.1) T := by
  have : Std.Symm (fun x y : Poly K × Bool => Disjoint (rs x.1) (rs y.1)) := ⟨fun _ _ h => h.symm⟩
  refine Finset.disjoint_left.mpr fun a ha haT => ?_
  obtain ⟨e1, he1, hc, ha1⟩ := hT.2 a haT
  have hne : e0 ≠ e1 := fun h' => by rw [h'] at hf; rw [hf] at hc; cases hc
  exact Finset.disjoint_left.mp (hL.forall he0 he1 hne) ha ha1

theorem new_disj {L : List (Poly K × Bool)} {T X : Finset α} (hT : UC rs L T)
    (hd : ∀ e ∈ L, Disjoint X (rs e.1)) : Disjoint X T := by
  refine Finset.disjoint_left.mpr fun a ha haT => ?_
  obtain ⟨e1, he1, -, ha1⟩ := hT.2 a haT
  exact Finset.disjoint_left.mp (hd e1 he1) ha ha1

/-- **One level-0 piece of `splitIn`** keeps the base in class, keeps the radicals unions of covered
atoms, makes every witness a covered atom, and gives the witnesses separating data in order. -/
theorem step0 (h : RSAx Q rs) (L : List (Poly K × Bool)) (hL : BasOK Q rs L) (a : Poly K) (ha : Q a)
    (R : List (Finset α)) (hR : ∀ T ∈ R, UC rs L T) :
    BasOK Q rs ((insertF L a).1.map fun bc => if ((insertF L a).2.2.any fun q => decide (bc.1 = q)) ||
        ((insertF L a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc) ∧
      (∀ T ∈ R, UC rs ((insertF L a).1.map fun bc =>
        if ((insertF L a).2.2.any fun q => decide (bc.1 = q)) ||
          ((insertF L a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc) T) ∧
      (∀ w ∈ (insertF L a).2.1 ++ (insertF L a).2.2.filter (fun q =>
          ((insertF L a).1.find? fun bc => decide (bc.1 = q)).any (!·.2)),
        UC rs ((insertF L a).1.map fun bc =>
          if ((insertF L a).2.2.any fun q => decide (bc.1 = q)) ||
            ((insertF L a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc) (rs w)) ∧
      ChiL rs R ((insertF L a).2.1 ++ (insertF L a).2.2.filter (fun q =>
          ((insertF L a).1.find? fun bc => decide (bc.1 = q)).any (!·.2))) ∧
      (∀ w ∈ (insertF L a).2.1 ++ (insertF L a).2.2.filter (fun q =>
          ((insertF L a).1.find? fun bc => decide (bc.1 = q)).any (!·.2)), Q w) := by
  have : Std.Symm (fun x y : Poly K => Disjoint (rs x) (rs y)) := ⟨fun _ _ h => h.symm⟩
  have : Std.Symm (fun x y : Poly K × Bool => Disjoint (rs x.1) (rs y.1)) := ⟨fun _ _ h => h.symm⟩
  generalize hr : insertF L a = r
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hr ▸ insertF_rs h L a hL.1 hL.2 (Or.inl ha)
  obtain ⟨c1, c2, c3⟩ := hr ▸ Risch.TB.AI.insertF_closed' (F := K) Q
    (fun x y hx hy hn => (h.gcd x y hx hy hn).1) (fun x g hx hg hm hd => (h.div x g hx hg hm hd).1)
    L a hL.1 (Or.inl ha)
  have hbeq : ∀ x y : Poly K, decide (x = y) = true ↔ x = y := fun x y => decide_eq_true_iff
  set upd : Poly K × Bool → Poly K × Bool := fun bc =>
    if (r.2.2.any fun q => decide (bc.1 = q)) || (r.2.1.any fun q => decide (bc.1 = q))
    then (bc.1, true) else bc with hupd
  have upd1 : ∀ bc, (upd bc).1 = bc.1 := fun bc => by simp only [hupd]; split_ifs <;> rfl
  have upd2 : ∀ bc, bc.2 = true → (upd bc).2 = true := fun bc hb => by
    simp only [hupd]; split_ifs <;> simp [hb]
  have upd3 : ∀ bc, bc.1 ∈ r.2.2 → upd bc = (bc.1, true) := fun bc hb => by
    simp only [hupd]
    rw [if_pos]
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨bc.1, hb, (hbeq _ _).mpr rfl⟩
  have upd4 : ∀ bc, (upd bc).2 = true → bc.2 = true ∨ bc.1 ∈ r.2.2 := fun bc hb => by
    simp only [hupd] at hb
    split_ifs at hb with hc
    · simp only [Bool.or_eq_true, List.any_eq_true] at hc
      rcases hc with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
      · exact Or.inr ((hbeq _ _).mp he ▸ hq)
      · exact Or.inr ((hbeq _ _).mp he ▸ (r6 q hq).1)
    · exact Or.inl hb
  have hne : ∀ x ∈ r.2.2, (rs x).Nonempty := fun x hx => h.ne x (c3 x hx).1 (c3 x hx).2
  -- the unc filter
  set unc := r.2.2.filter fun q => (r.1.find? fun bc => decide (bc.1 = q)).any (!·.2) with hunc
  have hunc1 : ∀ x ∈ unc, x ∈ r.2.2 ∧ (x, false) ∈ r.1 := by
    intro x hx
    rw [hunc, List.mem_filter] at hx
    refine ⟨hx.1, ?_⟩
    obtain ⟨e, hfe, he⟩ := (Option.any_eq_true _ _).mp hx.2
    have hq := List.find?_some hfe
    have hmem := List.mem_of_find?_eq_some hfe
    have hx1 : e.1 = x := (hbeq _ _).mp hq
    have hx2 : e.2 = false := by simpa using he
    rw [← hx1, ← hx2]; exact hmem
  have hentry : ∀ x ∈ r.2.2, ∃ f, (x, f) ∈ r.1 := by
    intro x hx; obtain ⟨-, e, he, hex⟩ := r4 x hx; exact ⟨e.2, hex ▸ he⟩
  have hU : ∀ x ∈ r.2.2, ∀ f, (x, f) ∈ r.1 → ∀ e ∈ r.1, e.1 = x → e = (x, f) :=
    fun x hx f hf => entry_unique r1 hf (hne x hx)
  have hcross : ∀ x ∈ r.2.1, x ∉ unc := by
    intro x hx hxu
    have h1 := (r6 x hx).2.1
    have h2 := (hunc1 x hxu).2
    have := hU x (r6 x hx).1 true h1 _ h2 rfl
    simp at this
  have hws_pw : (r.2.1 ++ unc).Pairwise (fun x y => Disjoint (rs x) (rs y)) := by
    refine List.pairwise_append.mpr ⟨r7.sublist r8, r7.sublist List.filter_sublist, fun x hx y hy => ?_⟩
    refine r7.forall (r6 x hx).1 (hunc1 y hy).1 fun hxy => hcross x hx (hxy ▸ hy)
  have hws_mem : ∀ w ∈ r.2.1 ++ unc, w ∈ r.2.2 := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact (r6 w hw).1
    · exact (hunc1 w hw).1
  refine ⟨⟨fun e he => ?_, ?_⟩, fun T hT => ⟨fun e he hc => ?_, fun x hx => ?_⟩,
    fun w hw => ⟨fun e he hc => ?_, fun x hx => ?_⟩, ?_, fun w hw => (c3 w (hws_mem w hw)).1⟩
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rw [upd1]; exact c1 e0 he0
  · exact List.pairwise_map.mpr (r1.imp fun {x y} hxy => by rw [upd1, upd1]; exact hxy)
  · -- an old radical is a union of covered atoms of the new base
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rw [upd1]
    have hTu := hR T hT
    rcases r2 e0 he0 with ⟨e', he', hf, hs⟩ | ⟨hf, -, hd⟩
    · by_cases hc0 : e0.2 = true
      · rcases hTu.1 e' he' (hf ▸ hc0) with h1 | h1
        · exact Or.inl (hs.trans h1)
        · exact Or.inr (h1.mono_left hs)
      · exact Or.inr ((uncov_disj hL.2 hTu he' (by simpa [hf] using hc0)).mono_left hs)
    · exact Or.inr (new_disj hTu hd)
  · obtain ⟨e0, he0, hc0, hx0⟩ := (hR T hT).2 x hx
    obtain ⟨e, he, hf, hxe⟩ := r3 e0 he0 x hx0
    exact ⟨upd e, List.mem_map_of_mem he, upd2 e (hf.trans hc0), by rw [upd1]; exact hxe⟩
  · -- a witness is a covered atom
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rw [upd1]
    obtain ⟨f, hf⟩ := hentry w (hws_mem w hw)
    by_cases hew : e0.1 = w
    · rw [hew]; exact Or.inl subset_rfl
    · refine Or.inr (r1.forall he0 hf fun h' => hew (by rw [h']))
  · obtain ⟨f, hf⟩ := hentry w (hws_mem w hw)
    refine ⟨upd (w, f), List.mem_map_of_mem hf, ?_, by rw [upd1]; exact hx⟩
    rw [upd3 (w, f) (hws_mem w hw)]
  · -- the separating data
    refine chiL_of R _ hws_pw fun w hw => ?_
    rcases List.mem_append.mp hw with hw' | hw'
    · obtain ⟨-, -, e0, he0, hc0, α, β, hα, hαe, hβe, hβa⟩ := r6 w hw'
      refine ⟨α, hα, Or.inr ⟨β, fun w' hw'' => fun hβ => hβa ((r4 w' (hws_mem w' hw'')).1 hβ),
        fun T hT => ?_⟩⟩
      rcases (hR T hT).1 e0 he0 hc0 with h1 | h1
      · exact ⟨fun _ => h1 hβe, fun _ => h1 hαe⟩
      · exact ⟨fun h' => (Finset.disjoint_left.mp h1 hαe h').elim,
          fun h' => (Finset.disjoint_left.mp h1 hβe h').elim⟩
    · obtain ⟨α, hα⟩ := hne w (hws_mem w hw)
      refine ⟨α, hα, Or.inl fun T hT hαT => ?_⟩
      have hT := hR T hT
      rcases r2 _ (hunc1 w hw').2 with ⟨e', he', hf, hs⟩ | ⟨-, -, hd⟩
      · exact Finset.disjoint_left.mp ((uncov_disj hL.2 hT he' hf).mono_left hs) hα hαT
      · exact Finset.disjoint_left.mp (new_disj hT hd) hα hαT

/-- **The single-piece split**: the argument's own root set is separated from the radicals (by its
one witness's functional: `β` lies outside the whole argument) and becomes a union of covered atoms. -/
theorem single_sep (h : RSAx Q rs) (L : List (Poly K × Bool)) (hL : BasOK Q rs L) (a : Poly K)
    (ha : Q a) (R : List (Finset α)) (hR : ∀ T ∈ R, UC rs L T)
    (hws : (insertF L a).2.1 ++ (insertF L a).2.2.filter (fun q =>
          ((insertF L a).1.find? fun bc => decide (bc.1 = q)).any (!·.2)) ≠ []) :
    Sep R (rs a) ∧ UC rs ((insertF L a).1.map fun bc =>
        if ((insertF L a).2.2.any fun q => decide (bc.1 = q)) ||
          ((insertF L a).2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc) (rs a) := by
  have : Std.Symm (fun x y : Poly K × Bool => Disjoint (rs x.1) (rs y.1)) := ⟨fun _ _ h => h.symm⟩
  generalize hr : insertF L a = r at hws ⊢
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hr ▸ insertF_rs h L a hL.1 hL.2 (Or.inl ha)
  obtain ⟨c1, c2, c3⟩ := hr ▸ Risch.TB.AI.insertF_closed' (F := K) Q
    (fun x y hx hy hn => (h.gcd x y hx hy hn).1) (fun x g hx hg hm hd => (h.div x g hx hg hm hd).1)
    L a hL.1 (Or.inl ha)
  have hne : ∀ x ∈ r.2.2, (rs x).Nonempty := fun x hx => h.ne x (c3 x hx).1 (c3 x hx).2
  refine ⟨?_, ⟨fun e he hc => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hws
    rcases List.mem_append.mp hw with hw' | hw'
    · obtain ⟨hw2, -, e0, he0, hc0, α, β, hα, hαe, hβe, hβa⟩ := r6 w hw'
      refine ChiD.sep (rs := rs) (a := a) ⟨α, (r4 w hw2).1 hα, Or.inr ⟨β, hβa, fun T hT => ?_⟩⟩
      rcases (hR T hT).1 e0 he0 hc0 with h1 | h1
      · exact ⟨fun _ => h1 hβe, fun _ => h1 hαe⟩
      · exact ⟨fun h' => (Finset.disjoint_left.mp h1 hαe h').elim,
          fun h' => (Finset.disjoint_left.mp h1 hβe h').elim⟩
    · rw [List.mem_filter] at hw'
      obtain ⟨e, hfe, hef⟩ := (Option.any_eq_true _ _).mp hw'.2
      have hq := List.find?_some hfe
      have hmem := List.mem_of_find?_eq_some hfe
      have hx1 : e.1 = w := decide_eq_true_iff.mp hq
      have hx2 : e.2 = false := by simpa using hef
      obtain ⟨α, hα⟩ := hne w hw'.1
      refine ChiD.sep (rs := rs) (a := a) ⟨α, (r4 w hw'.1).1 hα, Or.inl fun T hT hαT => ?_⟩
      have hT := hR T hT
      rcases r2 e hmem with ⟨e', he', hf, hs⟩ | ⟨-, -, hd⟩
      · exact Finset.disjoint_left.mp ((uncov_disj hL.2 hT he' (hf ▸ hx2)).mono_left hs)
          (hx1 ▸ hα) hαT
      · exact Finset.disjoint_left.mp (new_disj hT hd) (hx1 ▸ hα) hαT
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    have he1 : (if (r.2.2.any fun q => decide (e0.1 = q)) || (r.2.1.any fun q => decide (e0.1 = q))
        then (e0.1, true) else e0).1 = e0.1 := by split_ifs <;> rfl
    rw [he1]
    by_cases hp : e0.1 ∈ r.2.2
    · exact Or.inl (r4 _ hp).1
    · refine Or.inr (Finset.disjoint_left.mpr fun α hα hαa => ?_)
      obtain ⟨x, hx, hαx⟩ := r5 α hαa
      obtain ⟨-, ex, hex, hexx⟩ := r4 x hx
      have hne' : e0 ≠ ex := fun h' => hp (by rw [h', hexx]; exact hx)
      exact Finset.disjoint_left.mp (r1.forall he0 hex hne') hα (hexx ▸ hαx)
  · obtain ⟨y, hy, hxy⟩ := r5 x hx
    obtain ⟨-, ey, hey, heyy⟩ := r4 y hy
    have hc : ((r.2.2.any fun q => decide (ey.1 = q)) || (r.2.1.any fun q => decide (ey.1 = q))) = true := by
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨y, hy, heyy⟩
    refine ⟨_, List.mem_map_of_mem hey, ?_, ?_⟩
    · rw [if_pos hc]
    · rw [if_pos hc]; show x ∈ rs ey.1; rw [heyy]; exact hxy

end SplitStep2

section SplitAll

open CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.S2.ConstSpan K]
variable {Q : Poly K → Prop} {rs : Poly K → Finset α}

/-- The level-0 pieces of a list of pieces. -/
def lev0 : List (Piece K) → List (Poly K)
  | [] => []
  | ⟨0, a⟩ :: t => a :: lev0 t
  | ⟨_ + 1, _⟩ :: t => lev0 t

theorem lev0_append (A C : List (Piece K)) : lev0 (A ++ C) = lev0 A ++ lev0 C := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rcases x with ⟨_ | j, a⟩
    · show a :: lev0 (A ++ C) = a :: (lev0 A ++ lev0 C); rw [ih]
    · show lev0 (A ++ C) = lev0 A ++ lev0 C; exact ih

theorem map_pieceLW0 : ∀ l : List (Poly K), l.map (pieceLW 0) =
    (l.map fun w => (⟨0, w⟩ : Piece K)).map (fun pc => pieceLW pc.1 pc.2)
  | [] => rfl
  | x :: xs => by
    show pieceLW 0 x :: xs.map (pieceLW 0) = pieceLW 0 x :: _
    rw [map_pieceLW0 xs]

theorem map_pieceLWS (j : ℕ) : ∀ l : List (PolyLv K (j + 1)), l.map (pieceLW (j + 1)) =
    (l.map fun w => (⟨j + 1, w⟩ : Piece K)).map (fun pc => pieceLW pc.1 pc.2)
  | [] => rfl
  | x :: xs => by
    show pieceLW (j + 1) x :: xs.map (pieceLW (j + 1)) = pieceLW (j + 1) x :: _
    rw [map_pieceLWS j xs]

theorem lev0_map0 : ∀ l : List (Poly K), lev0 (l.map fun w => (⟨0, w⟩ : Piece K)) = l
  | [] => rfl
  | x :: xs => by show x :: lev0 _ = _; rw [lev0_map0 xs]

theorem lev0_mapS (j : ℕ) : ∀ l : List (PolyLv K (j + 1)), lev0 (l.map fun w => (⟨j + 1, w⟩ : Piece K)) = []
  | [] => rfl
  | x :: xs => by show lev0 _ = _; exact lev0_mapS j xs

theorem chiL_append : ∀ {R : List (Finset α)} {A C : List (Poly K)}, ChiL rs R A →
    ChiL rs (R ++ A.map rs) C → ChiL rs R (A ++ C)
  | _, [], _, _, h => by simpa using h
  | R, a :: A, C, ⟨h1, h2⟩, h => ⟨h1, chiL_append h2 (by simpa using h)⟩

/-- **`splitIn` on the level-0 base**: the base stays in class, the radicals stay unions of covered
atoms, the level-0 witnesses become covered atoms with separating data in order. -/
theorem splitIn_sat (h : RSAx Q rs) (Qh : (j : ℕ) → PolyLv K (j + 1) → Prop)
    (hins : ∀ j (L : List (PolyLv K (j + 1) × Bool)) (a : PolyLv K (j + 1)), (∀ e ∈ L, Qh j e.1) → Qh j a →
      (∀ e ∈ (insertLv (j + 1) L a).1, Qh j e.1) ∧ (∀ x ∈ (insertLv (j + 1) L a).2.1, Qh j x) ∧
        (∀ x ∈ (insertLv (j + 1) L a).2.2, Qh j x)) :
    ∀ (ps : List (Piece K × ℤ)) (B : List (Piece K × Bool))
    (R : List (Finset α)), BasOK Q rs (baseAt B 0) → (∀ T ∈ R, UC rs (baseAt B 0) T) →
    (∀ x ∈ ps, ∀ a : Poly K, x.1 = ⟨0, a⟩ → Q a) →
    (∀ j, ∀ e ∈ baseAt B (j + 1), Qh j e.1) → (∀ x ∈ ps, ∀ j (a : PolyLv K (j + 1)), x.1 = ⟨j + 1, a⟩ → Qh j a) →
    BasOK Q rs (baseAt (splitIn B ps).1 0) ∧ (∀ T ∈ R, UC rs (baseAt (splitIn B ps).1 0) T) ∧
      ∃ wsP : List (Piece K), (splitIn B ps).2 = wsP.map (fun pc => pieceLW pc.1 pc.2) ∧
        (∀ w ∈ lev0 wsP, UC rs (baseAt (splitIn B ps).1 0) (rs w)) ∧ ChiL rs R (lev0 wsP) ∧
        (∀ w ∈ lev0 wsP, Q w) ∧ (∀ pc ∈ wsP, ∀ j (a : PolyLv K (j + 1)), pc = ⟨j + 1, a⟩ → Qh j a)
  | [], B, R, hB, hR, _, _, _ => ⟨hB, hR, [], rfl, by simp [lev0], trivial, by simp [lev0], by simp⟩
  | (⟨j, a⟩, e) :: ps, B, R, hB, hR, hps, hBh, hpsh => by
    have hps' : ∀ x ∈ ps, ∀ a : Poly K, x.1 = ⟨0, a⟩ → Q a :=
      fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hpsh' : ∀ x ∈ ps, ∀ j (a : PolyLv K (j + 1)), x.1 = ⟨j + 1, a⟩ → Qh j a :=
      fun x hx => hpsh x (List.mem_cons_of_mem _ hx)
    cases j with
    | zero =>
      have ha : Q a := hps _ (List.mem_cons_self ..) a rfl
      obtain ⟨s1, s2, s3, s4, s5⟩ := step0 h (baseAt B 0) hB a ha R hR
      set r := insertF (baseAt B 0) a with hrdef
      set ws : List (Poly K) := r.2.1 ++ r.2.2.filter (fun q =>
          (r.1.find? fun bc => decide (bc.1 = q)).any (!·.2)) with hwsdef
      set Bj : List (Poly K × Bool) := r.1.map fun bc => if (r.2.2.any fun q => decide (bc.1 = q)) ||
          (r.2.1.any fun q => decide (bc.1 = q)) then (bc.1, true) else bc with hBjdef
      have hsplit : splitIn B ((⟨0, a⟩, e) :: ps) =
          ((splitIn (setAt B 0 Bj) ps).1, ws.map (pieceLW 0) ++ (splitIn (setAt B 0 Bj) ps).2) := rfl
      have hB0 : baseAt (setAt B 0 Bj) 0 = Bj := baseAt_setAt_self B 0 Bj
      obtain ⟨t1, t2, wsP, t3, t4, t5, t6, t7⟩ := splitIn_sat h Qh hins ps (setAt B 0 Bj) (R ++ ws.map rs)
        (by rw [hB0]; exact s1) (fun T hT => by
          rw [hB0]
          rcases List.mem_append.mp hT with hT | hT
          · exact s2 T hT
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT; exact s3 w hw) hps'
        (fun j' e' he' => by erw [baseAt_setAt_ne (by omega)] at he'; exact hBh j' e' he') hpsh'
      rw [hsplit]
      refine ⟨t1, fun T hT => t2 T (List.mem_append_left _ hT),
        ws.map (fun w => (⟨0, w⟩ : Piece K)) ++ wsP, ?_, ?_, ?_, ?_, ?_⟩
      · rw [t3, List.map_append, ← map_pieceLW0]
      · intro w hw
        rw [lev0_append, lev0_map0] at hw
        rcases List.mem_append.mp hw with hw | hw
        · -- an earlier witness stays a union of covered atoms through the later pieces
          exact t2 _ (List.mem_append_right _ (List.mem_map_of_mem hw))
        · exact t4 w hw
      · rw [lev0_append, lev0_map0]
        exact chiL_append s4 t5
      · intro w hw
        rw [lev0_append, lev0_map0] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact s5 w hw
        · exact t6 w hw
      · intro pc hpc j' a' hpa
        rcases List.mem_append.mp hpc with hpc | hpc
        · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hpc; cases hpa
        · exact t7 pc hpc j' a' hpa
    | succ j =>
      set r := insertLv (j + 1) (baseAt B (j + 1)) a
      set Bj := r.1.map fun bc => if (r.2.2.any fun q => PolyLv.beq (j + 1) bc.1 q) ||
          (r.2.1.any fun q => PolyLv.beq (j + 1) bc.1 q) then (bc.1, true) else bc
      set ws := r.2.1 ++ r.2.2.filter (fun q =>
          (r.1.find? fun bc => PolyLv.beq (j + 1) bc.1 q).any (!·.2))
      have hsplit : splitIn B ((⟨j + 1, a⟩, e) :: ps) =
          ((splitIn (setAt B (j + 1) Bj) ps).1, ws.map (pieceLW (j + 1)) ++
            (splitIn (setAt B (j + 1) Bj) ps).2) := rfl
      have hB0 : baseAt (setAt B (j + 1) Bj) 0 = baseAt B 0 := baseAt_setAt_ne (by omega) B Bj
      have hins' := hins j (baseAt B (j + 1)) a (hBh j) (hpsh _ (List.mem_cons_self ..) j a rfl)
      obtain ⟨t1, t2, wsP, t3, t4, t5, t6, t7⟩ := splitIn_sat h Qh hins ps (setAt B (j + 1) Bj) R
        (by rw [hB0]; exact hB) (fun T hT => by rw [hB0]; exact hR T hT) hps'
        (fun j' e' he' => by
          by_cases hj : j' = j
          · subst hj
            rw [baseAt_setAt_self] at he'
            obtain ⟨bc, hbc, rfl⟩ := List.mem_map.mp he'
            have := hins'.1 bc hbc
            split_ifs <;> exact this
          · rw [baseAt_setAt_ne (by omega)] at he'; exact hBh j' e' he') hpsh'
      rw [hsplit]
      refine ⟨t1, t2, ws.map (fun w => (⟨j + 1, w⟩ : Piece K)) ++ wsP, ?_, ?_, ?_, ?_, ?_⟩
      · rw [t3, List.map_append (f := fun pc : Piece K => pieceLW pc.1 pc.2), ← map_pieceLWS]
      · rw [lev0_append, lev0_mapS, List.nil_append]; exact t4
      · rw [lev0_append, lev0_mapS, List.nil_append]; exact t5
      · rw [lev0_append, lev0_mapS, List.nil_append]; exact t6
      · intro pc hpc j' a' hpa
        rcases List.mem_append.mp hpc with hpc | hpc
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hpc
          obtain ⟨hj, hwa⟩ := Sigma.mk.inj_iff.mp hpa
          obtain rfl : j = j' := by omega
          rw [heq_iff_eq] at hwa; subst hwa
          rcases List.mem_append.mp hw with hw | hw
          · exact hins'.2.1 w hw
          · exact hins'.2.2 w (List.mem_of_mem_filter hw)
        · exact t7 pc hpc j' a' hpa

end SplitAll

end Risch.TB.Sat
