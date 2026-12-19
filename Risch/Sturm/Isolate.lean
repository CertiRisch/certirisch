import Risch.Sturm.Computable
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# ADR 0071: verified real root isolation (D-CELL, D-ISOI, D-ISO; F3-II, F3-I, F3-I′)

`isolateIcc p a b` lists the real roots of a rational polynomial `p` in `[a, b]`, each in its own cell: a point cell
`pt r` for a rational root found exactly (at `a`, at `b` or at a bisection midpoint), an open cell `ivl l u` with
rational ends that are not roots, holding exactly one root. It bisects with the squarefree part
`sqfr p = p / last(sturmSeqC p p')`, whose Sturm count is valid at any ends, to the least sufficient fuel.
-/

namespace Risch.Sturm

open CompPoly Polynomial

/-! ## Transport to `ℝ` -/

theorem toR_eval (q : QP) (x : ℚ) : (toR q).eval (x : ℝ) = ((q.eval x : ℚ) : ℝ) := by
  rw [toR, eval_map, ← eq_ratCast (algebraMap ℚ ℝ) x, eval₂_at_apply, CPolynomial.eval_toPoly]
  rfl

theorem toR_eq_zero_iff (q : QP) : toR q = 0 ↔ q = 0 := by
  rw [toR, Polynomial.map_eq_zero_iff (algebraMap ℚ ℝ).injective, CPolynomial.toPoly_eq_zero_iff]

theorem toR_derivative (q : QP) : toR (CPolynomial.derivative q) = derivative (toR q) := by
  rw [toR, toR, CPolynomial.derivative_toPoly, derivative_map]

theorem toR_div (p q : QP) : toR (p / q) = toR p / toR q := by
  rw [toR, toR, toR, show p / q = p.div q from rfl, CPolynomial.div_toPoly_eq_div, Polynomial.map_div]

theorem sign_ratCast (x : ℚ) : SignType.sign (x : ℝ) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
  · simp [h]
  · rw [sign_pos h, sign_pos (by exact_mod_cast h)]

/-! ## Cells -/

/-- **D-CELL.** A point cell `pt r` or an open cell `ivl l u`. -/
inductive Cell
  | pt (r : ℚ)
  | ivl (l u : ℚ)
  deriving DecidableEq, Repr

/-- The real points of a cell. -/
def Cell.set : Cell → Set ℝ
  | .pt r => {(r : ℝ)}
  | .ivl l u => Set.Ioo (l : ℝ) u

/-! ## Counting with the squarefree part -/

/-- Sign variations of the computable sequence at a rational point. -/
def varC (l : List QP) (x : ℚ) : ℕ := (l.map fun q => q.eval x).signVariations

theorem varC_eq (l : List QP) (x : ℚ) : varC l x = sturmVar (l.map toR) x := by
  rw [varC, sturmVar, List.map_map, ← List.signVariations_map sign_ratCast, List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => (toR_eval q x).symm

/-- The squarefree part `p / last(sturmSeq p p')`. -/
def sqfr (p : QP) : QP := p / ((sturmSeqC p (CPolynomial.derivative p)).getLast?.getD 1)

/-- Roots of a squarefree `r` in `(l, u)`, valid at any ends. -/
def cntC (r : QP) (l u : ℚ) : ℤ :=
  let s := sturmSeqC r (CPolynomial.derivative r)
  (varC s l : ℤ) - varC s u - (if r.eval u = 0 then 1 else 0)

/-- The squarefree part is the reduced polynomial of `exists_sturm_reduction`. -/
theorem toR_sqfr {p : QP} (hp : p ≠ 0) :
    ∃ g p₁ q₁ : ℝ[X], toR (sqfr p) = p₁ ∧ toR p = g * p₁ ∧ derivative (toR p) = g * q₁ ∧
      ∀ h, (sturmSeq (toR p) (derivative (toR p))).getLast h = g := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  obtain ⟨g, p₁, q₁, hg0, hp₁, hq₁, -, -, hgl⟩ := exists_sturm_reduction hP
  refine ⟨g, p₁, q₁, ?_, hp₁, hq₁, hgl⟩
  have hS := sturmSeqC_toR p (CPolynomial.derivative p)
  rw [toR_derivative] at hS
  have hne : sturmSeqC p (CPolynomial.derivative p) ≠ [] := by
    intro h; rw [h] at hS; simp at hS; exact hP hS
  have hlast : toR ((sturmSeqC p (CPolynomial.derivative p)).getLast hne) = g := by
    rw [← hgl (by rw [← hS]; simpa using hne)]
    have := List.getLast_map (f := toR) (l := sturmSeqC p (CPolynomial.derivative p)) (by simpa using hne)
    rw [← this]
    congr 1
  rw [sqfr, List.getLast?_eq_some_getLast hne, Option.getD_some, toR_div, hlast, hp₁,
    mul_div_cancel_left₀ _ hg0]

/-- The roots of the squarefree part are those of `p`. -/
theorem eval_sqfr_eq_zero_iff {p : QP} (hp : p ≠ 0) (x : ℝ) :
    (toR (sqfr p)).eval x = 0 ↔ (toR p).eval x = 0 := by
  obtain ⟨g, p₁, q₁, h1, hp₁, hq₁, -⟩ := toR_sqfr hp
  rw [h1]
  exact eval_eq_zero_iff_of_reduction ((toR_eq_zero_iff p).not.2 hp) hp₁ hq₁ x

/-- The number of distinct real roots of `P` in `(l, u)`. -/
noncomputable def nroots (P : ℝ[X]) (l u : ℝ) : ℕ := (P.roots.toFinset.filter fun x => l < x ∧ x < u).card

/-- **The count.** `cntC (sqfr p) l u` is the number of distinct real roots of `p` in `(l, u)`. -/
theorem cntC_sqfr {p : QP} (hp : p ≠ 0) {l u : ℚ} (hlu : l < u) :
    cntC (sqfr p) l u = nroots (toR p) l u := by
  obtain ⟨g, p₁, q₁, h1, hp₁, hq₁, hgl⟩ := toR_sqfr hp
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  have hp₁0 : p₁ ≠ 0 := by rintro rfl; simp at hp₁; exact hP hp₁
  have hc := card_roots_Ioc_eq_sturmVar_of_reduction hP hp₁ hq₁ hgl (a := l) (b := u) (by exact_mod_cast hlu)
  have hS := sturmSeqC_toR (sqfr p) (CPolynomial.derivative (sqfr p))
  rw [toR_derivative, h1] at hS
  simp only [cntC, varC_eq, hS]
  rw [← hc]
  -- the roots of `p₁` and of `toR p` in `(l, u]`
  have hr : ∀ x : ℝ, x ∈ p₁.roots.toFinset ↔ x ∈ (toR p).roots.toFinset := fun x => by
    simp only [Multiset.mem_toFinset, mem_roots hp₁0, mem_roots hP, IsRoot.def]
    exact eval_eq_zero_iff_of_reduction hP hp₁ hq₁ x
  have hu : (sqfr p).eval u = 0 ↔ (toR p).eval (u : ℝ) = 0 := by
    rw [← eval_sqfr_eq_zero_iff hp, toR_eval]; exact_mod_cast Iff.rfl
  have split : (p₁.roots.toFinset.filter fun x => (l : ℝ) < x ∧ x ≤ u) =
      ((toR p).roots.toFinset.filter fun x => (l : ℝ) < x ∧ x < u) ∪
        (if (toR p).eval (u : ℝ) = 0 then {(u : ℝ)} else ∅) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, hr]
    split_ifs with hu0
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hlx, hxu⟩
        rcases hxu.lt_or_eq with h | h
        · exact Or.inl ⟨hx, hlx, h⟩
        · exact Or.inr h
      · rintro (⟨hx, hlx, hxu⟩ | rfl)
        · exact ⟨hx, hlx, hxu.le⟩
        · refine ⟨?_, by exact_mod_cast hlu, le_rfl⟩
          simp [mem_roots hP, hu0]
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hx, hlx, hxu⟩
        refine ⟨hx, hlx, lt_of_le_of_ne hxu fun h => hu0 ?_⟩
        rw [← h]; simpa [mem_roots hP] using hx
      · rintro ⟨hx, hlx, hxu⟩
        exact ⟨hx, hlx, hxu.le⟩
  rw [split, nroots]
  by_cases hu0 : (toR p).eval (u : ℝ) = 0
  · have hu1 := hu.2 hu0
    rw [ite_eq_left hu0, ite_eq_left hu1, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 (by simp)),
      Finset.card_singleton]
    push_cast
    ring
  · rw [ite_eq_right hu0, ite_eq_right (fun h => hu0 (hu.1 h)), Finset.union_empty]
    ring

/-! ## Bisection -/

/-- Adaptive bisection with fuel (`none`: out of fuel). -/
def bisectF (r : QP) : ℕ → ℚ → ℚ → Option (List Cell)
  | n, l, u =>
    let k := cntC r l u
    if k = 0 then some []
    else if k = 1 ∧ r.eval l ≠ 0 ∧ r.eval u ≠ 0 then some [.ivl l u]
    else match n with
      | 0 => none
      | n + 1 =>
        let m := (l + u) / 2
        match bisectF r n l m, bisectF r n m u with
        | some A, some B => some (A ++ (if r.eval m = 0 then [.pt m] else []) ++ B)
        | _, _ => none

/-- What a list of cells must satisfy on an open interval `(l, u)`. -/
def OpenSpec (P : ℝ[X]) (l u : ℚ) (cs : List Cell) : Prop :=
  (∀ c ∈ cs, c.set ⊆ Set.Ioo (l : ℝ) u) ∧ (∀ c ∈ cs, ∃! x, x ∈ c.set ∧ P.eval x = 0) ∧
    (∀ x ∈ Set.Ioo (l : ℝ) u, P.eval x = 0 → ∃ c ∈ cs, x ∈ c.set) ∧
    cs.Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∧
    (∀ l' u', Cell.ivl l' u' ∈ cs → l' < u' ∧ P.eval (l' : ℝ) ≠ 0 ∧ P.eval (u' : ℝ) ≠ 0)

theorem eval_sqfr_rat_eq_zero_iff {p : QP} (hp : p ≠ 0) (x : ℚ) :
    (sqfr p).eval x = 0 ↔ (toR p).eval (x : ℝ) = 0 := by
  rw [← eval_sqfr_eq_zero_iff hp, toR_eval]; exact_mod_cast Iff.rfl

theorem mem_roots_toFinset_iff {P : ℝ[X]} (hP : P ≠ 0) (x : ℝ) : x ∈ P.roots.toFinset ↔ P.eval x = 0 := by
  simp [mem_roots hP]

theorem openSpec_nil {p : QP} (hp : p ≠ 0) {l u : ℚ} (hlu : l < u) (hk : cntC (sqfr p) l u = 0) :
    OpenSpec (toR p) l u [] := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  refine ⟨by simp, by simp, fun x hx hx0 => ?_, by simp, by simp⟩
  rw [cntC_sqfr hp hlu, nroots] at hk
  have : x ∈ (toR p).roots.toFinset.filter fun x => (l : ℝ) < x ∧ x < u :=
    Finset.mem_filter.2 ⟨(mem_roots_toFinset_iff hP x).2 hx0, hx⟩
  have h0 : ((toR p).roots.toFinset.filter fun x => (l : ℝ) < x ∧ x < u).card = 0 := by exact_mod_cast hk
  rw [Finset.card_eq_zero.1 h0] at this
  simp at this

theorem openSpec_single {p : QP} (hp : p ≠ 0) {l u : ℚ} (hlu : l < u) (hk : cntC (sqfr p) l u = 1)
    (hl : (sqfr p).eval l ≠ 0) (hu : (sqfr p).eval u ≠ 0) : OpenSpec (toR p) l u [.ivl l u] := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  rw [cntC_sqfr hp hlu, nroots] at hk
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by exact_mod_cast hk)
  have hmem : ∀ x, x ∈ Set.Ioo (l : ℝ) u ∧ (toR p).eval x = 0 ↔ x = a := fun x => by
    have := Finset.ext_iff.1 ha x
    rw [Finset.mem_filter, mem_roots_toFinset_iff hP, Finset.mem_singleton] at this
    exact ⟨fun h => this.1 ⟨h.2, h.1⟩, fun h => ⟨(this.2 h).2, (this.2 h).1⟩⟩
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · simp [Cell.set]
  · simp only [List.mem_singleton, forall_eq, Cell.set]
    exact ⟨a, (hmem a).2 rfl, fun y hy => (hmem y).1 hy⟩
  · intro x hx hx0
    exact ⟨.ivl l u, List.mem_singleton_self _, hx⟩
  · intro l' u' h
    simp only [List.mem_singleton, Cell.ivl.injEq] at h
    rw [h.1, h.2]
    exact ⟨hlu, (eval_sqfr_rat_eq_zero_iff hp l).not.1 hl, (eval_sqfr_rat_eq_zero_iff hp u).not.1 hu⟩

theorem openSpec_split {p : QP} (hp : p ≠ 0) {l u : ℚ} (hlu : l < u) {A B : List Cell}
    (hA : OpenSpec (toR p) l ((l + u) / 2) A) (hB : OpenSpec (toR p) ((l + u) / 2) u B) :
    OpenSpec (toR p) l u (A ++ (if (sqfr p).eval ((l + u) / 2) = 0 then [.pt ((l + u) / 2)] else []) ++ B) := by
  set m := (l + u) / 2 with hm
  have hlm' : l < m := by rw [hm]; linarith
  have hmu' : m < u := by rw [hm]; linarith
  have hlm : (l : ℝ) < m := by exact_mod_cast hlm'
  have hmu : (m : ℝ) < u := by exact_mod_cast hmu'
  have hmr := eval_sqfr_rat_eq_zero_iff hp m
  obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ := hA
  obtain ⟨hB0, hB1, hB2, hB3, hB4⟩ := hB
  set M : List Cell := if (sqfr p).eval m = 0 then [.pt m] else []
  have hM : ∀ c ∈ M, c = .pt m ∧ (toR p).eval (m : ℝ) = 0 := fun c hc => by
    simp only [M] at hc
    split_ifs at hc with h
    · exact ⟨List.mem_singleton.1 hc, hmr.1 h⟩
    · simp at hc
  have hsub : ∀ c ∈ A ++ M ++ B, c.set ⊆ Set.Ioo (l : ℝ) u := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact (hA0 c hc).trans (Set.Ioo_subset_Ioo le_rfl hmu.le)
    · obtain ⟨rfl, -⟩ := hM c hc
      simp [Cell.set, hlm, hmu]
    · exact (hB0 c hc).trans (Set.Ioo_subset_Ioo hlm.le le_rfl)
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hA1 c hc
    · obtain ⟨rfl, h0⟩ := hM c hc
      exact ⟨m, ⟨rfl, h0⟩, fun y hy => hy.1⟩
    · exact hB1 c hc
  · intro x hx hx0
    rcases lt_trichotomy x m with h | h | h
    · obtain ⟨c, hc, hxc⟩ := hA2 x ⟨hx.1, h⟩ hx0
      exact ⟨c, by simp [hc], hxc⟩
    · have : (sqfr p).eval m = 0 := hmr.2 (h ▸ hx0)
      exact ⟨.pt m, by simp [M, this], h⟩
    · obtain ⟨c, hc, hxc⟩ := hB2 x ⟨h, hx.2⟩ hx0
      exact ⟨c, by simp [hc], hxc⟩
  · have hMp : M.Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) := by
      simp only [M]; split_ifs <;> simp
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hA3, hMp, ?_⟩, hB3, ?_⟩
    · intro c hc d hd x hx y hy
      obtain ⟨rfl, -⟩ := hM d hd
      simp only [Cell.set, Set.mem_singleton_iff] at hy
      rw [hy]; exact ((hA0 c hc) hx).2
    · intro c hc d hd x hx y hy
      have hy' := (hB0 d hd) hy
      simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · exact ((hA0 c hc) hx).2.trans hy'.1
      · obtain ⟨rfl, -⟩ := hM c hc
        simp only [Cell.set, Set.mem_singleton_iff] at hx
        rw [hx]; exact hy'.1
  · intro l' u' h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact hA4 l' u' h
    · exact absurd (hM _ h).1 (by simp)
    · exact hB4 l' u' h

/-- **Bisection is correct.** -/
theorem bisectF_spec {p : QP} (hp : p ≠ 0) :
    ∀ n (l u : ℚ) cs, l < u → bisectF (sqfr p) n l u = some cs → OpenSpec (toR p) l u cs := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  intro n
  induction n with
  | zero =>
    intro l u cs hlu h
    unfold bisectF at h
    dsimp only at h
    split_ifs at h with h0 h1
    · cases h; exact openSpec_nil hp hlu h0
    · cases h; exact openSpec_single hp hlu h1.1 h1.2.1 h1.2.2
  | succ n ih =>
    intro l u cs hlu h
    unfold bisectF at h
    dsimp only at h
    split_ifs at h with h0 h1 hm
    · cases h; exact openSpec_nil hp hlu h0
    · cases h; exact openSpec_single hp hlu h1.1 h1.2.1 h1.2.2
    all_goals
      have hlm : l < (l + u) / 2 := by linarith
      have hmu : (l + u) / 2 < u := by linarith
      split at h
      · rename_i A B hA hB
        cases h
        have := openSpec_split hp hlu (ih l _ A hlm hA) (ih _ u B hmu hB)
        simpa [hm] using this
      · cases h

/-! ## Enough fuel -/

/-- Distinct real roots are at least `δ > 0` apart. -/
theorem exists_root_sep {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ δ > 0, ∀ x y, P.eval x = 0 → P.eval y = 0 → x ≠ y → δ ≤ |x - y| := by
  set S := P.roots.toFinset
  by_cases hne : (S.offDiag).Nonempty
  · set D := S.offDiag.image fun q => |q.1 - q.2|
    have hD : D.Nonempty := hne.image _
    refine ⟨D.min' hD, ?_, fun x y hx hy hxy => D.min'_le _ ?_⟩
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 (D.min'_mem hD)
      rw [← hqe]
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hq).2.2)
    · exact Finset.mem_image.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨(mem_roots_toFinset_iff hP x).2 hx,
        (mem_roots_toFinset_iff hP y).2 hy, hxy⟩, rfl⟩
  · refine ⟨1, one_pos, fun x y hx hy hxy => absurd ⟨(x, y), ?_⟩ hne⟩
    exact Finset.mem_offDiag.2 ⟨(mem_roots_toFinset_iff hP x).2 hx, (mem_roots_toFinset_iff hP y).2 hy, hxy⟩

/-- On an interval shorter than the root separation, the bisection stops at once. -/
theorem bisectF_isSome_of_short {p : QP} (hp : p ≠ 0) {δ : ℝ}
    (hδ : ∀ x y, (toR p).eval x = 0 → (toR p).eval y = 0 → x ≠ y → δ ≤ |x - y|) :
    ∀ n (l u : ℚ), l < u → ((u : ℝ) - l) < δ * 2 ^ n → (bisectF (sqfr p) n l u).isSome := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  intro n
  induction n with
  | zero =>
    intro l u hlu hw
    rw [pow_zero, mul_one] at hw
    -- at most one root inside, and none at an end if there is one inside
    have hk := cntC_sqfr hp hlu
    unfold bisectF
    dsimp only
    by_cases h0 : cntC (sqfr p) l u = 0
    · simp [h0]
    · have hpos : 0 < nroots (toR p) l u := by
        rw [hk] at h0; exact Nat.pos_of_ne_zero (by exact_mod_cast h0)
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter, mem_roots_toFinset_iff hP] at hx
      have hone : nroots (toR p) l u = 1 := by
        refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) hpos
        rw [Finset.mem_filter, mem_roots_toFinset_iff hP] at ha hb
        by_contra hab
        have := hδ a b ha.1 hb.1 hab
        have : |a - b| < δ := by
          rw [abs_lt]; constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
        linarith
      have hl : (sqfr p).eval l ≠ 0 := fun h => by
        have h1 := hδ x l hx.1 ((eval_sqfr_rat_eq_zero_iff hp l).1 h) (ne_of_gt hx.2.1)
        have h2 : |x - l| < δ := by rw [abs_lt]; constructor <;> linarith [hx.2.1, hx.2.2]
        linarith
      have hu : (sqfr p).eval u ≠ 0 := fun h => by
        have h1 := hδ x u hx.1 ((eval_sqfr_rat_eq_zero_iff hp u).1 h) (ne_of_lt hx.2.2)
        have h2 : |x - u| < δ := by rw [abs_lt]; constructor <;> linarith [hx.2.1, hx.2.2]
        linarith
      have hk1 : cntC (sqfr p) l u = 1 := by rw [hk, hone]; rfl
      simp [h0, hk1, hl, hu]
  | succ n ih =>
    intro l u hlu hw
    have hlm : l < (l + u) / 2 := by linarith
    have hmu : (l + u) / 2 < u := by linarith
    have hw1 : (((l + u) / 2 : ℚ) : ℝ) - l < δ * 2 ^ n := by push_cast; rw [pow_succ] at hw; linarith
    have hw2 : (u : ℝ) - ((l + u) / 2 : ℚ) < δ * 2 ^ n := by push_cast; rw [pow_succ] at hw; linarith
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 (ih l _ hlm hw1)
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (ih _ u hmu hw2)
    unfold bisectF
    dsimp only
    split_ifs <;> simp [hA, hB]

/-- **Fuel exists.** -/
theorem exists_fuel {p : QP} (hp : p ≠ 0) {a b : ℚ} (hab : a < b) :
    ∃ n, (bisectF (sqfr p) n a b).isSome := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  obtain ⟨δ, hδ0, hδ⟩ := exists_root_sep hP
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((b : ℝ) - a) / δ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, bisectF_isSome_of_short hp hδ n a b hab ?_⟩
  rw [div_lt_iff₀ hδ0] at hn
  linarith

/-! ## `isolateIcc` and `isolate` -/

/-- **D-ISOI.** The real roots of `p` in `[a, b]`: a point cell for a root at `a` or `b`, and the bisection's cells
on `(a, b)`, with the least sufficient fuel. -/
def isolateIcc (p : QP) (a b : ℚ) : List Cell :=
  if h : p = 0 ∨ b < a then []
  else
    (if p.eval a = 0 then [.pt a] else []) ++
      (if hab : a = b then []
       else ((bisectF (sqfr p) (Nat.find (exists_fuel (not_or.1 h).1
          (lt_of_le_of_ne (not_lt.1 (not_or.1 h).2) hab))) a b).getD [])) ++
      (if a ≠ b ∧ p.eval b = 0 then [.pt b] else [])

/-- Cauchy's bound `1 + max |aᵢ / aₙ|`. -/
def rootBound (p : QP) : ℚ :=
  1 + ((List.range p.natDegree).map fun i => |p.coeff i / p.leadingCoeff|).foldr max 0

/-- **D-ISO.** -/
def isolate (p : QP) : List Cell := isolateIcc p (-rootBound p) (rootBound p)

/-- The closed form of `OpenSpec`. -/
def ClosedSpec (P : ℝ[X]) (a b : ℚ) (cs : List Cell) : Prop :=
  (∀ c ∈ cs, c.set ⊆ Set.Icc (a : ℝ) b) ∧ (∀ c ∈ cs, ∃! x, x ∈ c.set ∧ P.eval x = 0) ∧
    (∀ x : ℝ, x ∈ Set.Icc (a : ℝ) b → P.eval x = 0 → ∃ c ∈ cs, x ∈ c.set) ∧
    cs.Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∧
    (∀ l u, Cell.ivl l u ∈ cs → l < u ∧ P.eval (l : ℝ) ≠ 0 ∧ P.eval (u : ℝ) ≠ 0)

theorem toR_eval_eq_zero_iff (p : QP) (x : ℚ) : (toR p).eval (x : ℝ) = 0 ↔ p.eval x = 0 := by
  rw [toR_eval]; exact_mod_cast Iff.rfl

theorem isolateIcc_closedSpec {p : QP} (hp : p ≠ 0) (a b : ℚ) : ClosedSpec (toR p) a b (isolateIcc p a b) := by
  set P := toR p
  unfold isolateIcc
  by_cases hba : b < a
  · rw [dite_eq_left (Or.inr hba)]
    refine ⟨by simp, by simp, fun x hx => absurd (hx.1.trans hx.2) ?_, by simp, by simp⟩
    exact not_le.2 (by exact_mod_cast hba)
  rw [dite_eq_right (not_or.2 ⟨hp, hba⟩)]
  have hab : a ≤ b := not_lt.1 hba
  -- the middle part
  set mid := if hab' : a = b then []
       else ((bisectF (sqfr p) (Nat.find (exists_fuel (not_or.1 (not_or.2 ⟨hp, hba⟩)).1
          (lt_of_le_of_ne (not_lt.1 (not_or.1 (not_or.2 ⟨hp, hba⟩)).2) hab'))) a b).getD []) with hmid
  have hmidS : a = b ∧ mid = [] ∨ a < b ∧ OpenSpec P a b mid := by
    by_cases hab' : a = b
    · exact Or.inl ⟨hab', by rw [hmid, dite_eq_left hab']⟩
    · have hlt : a < b := lt_of_le_of_ne hab hab'
      right
      refine ⟨hlt, ?_⟩
      rw [hmid, dite_eq_right hab']
      have hs := Nat.find_spec (exists_fuel hp hlt)
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hs
      rw [hcs, Option.getD_some]
      exact bisectF_spec hp _ a b cs hlt hcs
  set PA : List Cell := if p.eval a = 0 then [.pt a] else []
  set PB : List Cell := if a ≠ b ∧ p.eval b = 0 then [.pt b] else []
  have hPA : ∀ c ∈ PA, c = .pt a ∧ p.eval a = 0 := fun c hc => by
    simp only [PA] at hc; split_ifs at hc with h
    · exact ⟨List.mem_singleton.1 hc, h⟩
    · simp at hc
  have hPB : ∀ c ∈ PB, c = .pt b ∧ a ≠ b ∧ p.eval b = 0 := fun c hc => by
    simp only [PB] at hc; split_ifs at hc with h
    · exact ⟨List.mem_singleton.1 hc, h⟩
    · simp at hc
  have hmid0 : ∀ c ∈ mid, c.set ⊆ Set.Ioo (a : ℝ) b := fun c hc => by
    rcases hmidS with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hc; simp at hc
    · exact h.1 c hc
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · obtain ⟨rfl, -⟩ := hPA c hc; simp [Cell.set, hab']
    · exact (hmid0 c hc).trans Set.Ioo_subset_Icc_self
    · obtain ⟨rfl, -⟩ := hPB c hc; simp [Cell.set, hab']
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · obtain ⟨rfl, h0⟩ := hPA c hc
      exact ⟨a, ⟨rfl, (toR_eval_eq_zero_iff p a).2 h0⟩, fun y hy => hy.1⟩
    · rcases hmidS with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h] at hc; simp at hc
      · exact h.2.1 c hc
    · obtain ⟨rfl, -, h0⟩ := hPB c hc
      exact ⟨b, ⟨rfl, (toR_eval_eq_zero_iff p b).2 h0⟩, fun y hy => hy.1⟩
  · intro x hx hx0
    rcases hx.1.lt_or_eq with hxa | hxa
    · rcases hx.2.lt_or_eq with hxb | hxb
      · rcases hmidS with ⟨h1, -⟩ | ⟨-, h⟩
        · rw [h1] at hxa; exact absurd (hxa.trans hxb) (lt_irrefl _)
        · obtain ⟨c, hc, hxc⟩ := h.2.2.1 x ⟨hxa, hxb⟩ hx0
          exact ⟨c, by simp [hc], hxc⟩
      · have hb0 : p.eval b = 0 := (toR_eval_eq_zero_iff p b).1 (hxb ▸ hx0)
        have hne : a ≠ b := fun h => by rw [h] at hxa; rw [hxb] at hxa; exact lt_irrefl _ hxa
        exact ⟨.pt b, by simp [PB, hne, hb0], hxb⟩
    · have ha0 : p.eval a = 0 := (toR_eval_eq_zero_iff p a).1 (hxa ▸ hx0)
      exact ⟨.pt a, by simp [PA, ha0], hxa.symm⟩
  · rw [List.pairwise_append, List.pairwise_append]
    have hPAp : PA.Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) := by
      simp only [PA]; split_ifs <;> simp
    have hPBp : PB.Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) := by
      simp only [PB]; split_ifs <;> simp
    have hmidp : mid.Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) := by
      rcases hmidS with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h]; simp
      · exact h.2.2.2.1
    refine ⟨⟨hPAp, hmidp, ?_⟩, hPBp, ?_⟩
    · intro c hc d hd x hx y hy
      obtain ⟨rfl, -⟩ := hPA c hc
      simp only [Cell.set, Set.mem_singleton_iff] at hx
      rw [hx]; exact ((hmid0 d hd) hy).1
    · intro c hc d hd x hx y hy
      obtain ⟨rfl, hne, -⟩ := hPB d hd
      simp only [Cell.set, Set.mem_singleton_iff] at hy
      rw [hy]
      simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨rfl, -⟩ := hPA c hc
        simp only [Cell.set, Set.mem_singleton_iff] at hx
        rw [hx]; exact_mod_cast lt_of_le_of_ne hab hne
      · exact ((hmid0 c hc) hx).2
  · intro l u h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact absurd (hPA _ h).1 (by simp)
    · rcases hmidS with ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [h'] at h; simp at h
      · exact h'.2.2.2.2 l u h
    · exact absurd (hPB _ h).1 (by simp)

/-- **F3-II.** -/
theorem isolateIcc_spec {p : QP} (hp : p ≠ 0) (a b : ℚ) :
    (∀ c ∈ isolateIcc p a b, c.set ⊆ Set.Icc (a : ℝ) b) ∧
    (∀ c ∈ isolateIcc p a b, ∃! x, x ∈ c.set ∧ (toR p).eval x = 0) ∧
    (∀ x : ℝ, x ∈ Set.Icc (a : ℝ) b → (toR p).eval x = 0 → ∃ c ∈ isolateIcc p a b, x ∈ c.set) ∧
    (isolateIcc p a b).Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∧
    (∀ l u, Cell.ivl l u ∈ isolateIcc p a b → l < u ∧ (toR p).eval (l : ℝ) ≠ 0 ∧ (toR p).eval (u : ℝ) ≠ 0) :=
  isolateIcc_closedSpec hp a b

theorem le_foldr_max {l : List ℚ} {x : ℚ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem foldr_max_nonneg (l : List ℚ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.foldr_cons]; exact ih.trans (le_max_right _ _)

/-- Every real root lies strictly inside `(-rootBound p, rootBound p)`. -/
theorem abs_lt_rootBound {p : QP} (hp : p ≠ 0) {x : ℝ} (hx : (toR p).eval x = 0) : |x| < rootBound p := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  have h1 := IsRoot.norm_lt_cauchyBound hP hx
  have hdeg : (toR p).natDegree = p.natDegree := by
    rw [toR, natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, CPolynomial.natDegree_toPoly]
  have hcoeff : ∀ i, (toR p).coeff i = (p.coeff i : ℝ) := fun i => by
    rw [toR, coeff_map, CPolynomial.coeff_toPoly]; rfl
  have hlc : (toR p).leadingCoeff = (p.leadingCoeff : ℝ) := by
    rw [leadingCoeff, hdeg, hcoeff, CPolynomial.leadingCoeff_toPoly, Polynomial.leadingCoeff,
      CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]
  have hlc0 : p.leadingCoeff ≠ 0 := by
    intro h0
    have : (toR p).leadingCoeff = 0 := by rw [hlc, h0]; simp
    exact hP (leadingCoeff_eq_zero.1 this)
  set M := ((List.range p.natDegree).map fun i => |p.coeff i / p.leadingCoeff|).foldr max 0
  have h2 : (cauchyBound (toR p) : ℝ) ≤ 1 + M := by
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_one, add_comm]
    gcongr
    rw [NNReal.coe_div, div_le_iff₀ (by simpa [hlc] using hlc0), hdeg]
    have hM0 : (0 : ℝ) ≤ M := by exact_mod_cast foldr_max_nonneg _
    have hs : ∀ i ∈ Finset.range p.natDegree, (‖(toR p).coeff i‖₊ : ℝ) ≤ M * ‖(toR p).leadingCoeff‖₊ :=
      fun i hi => by
        have hmem : |p.coeff i / p.leadingCoeff| ∈
            (List.range p.natDegree).map fun i => |p.coeff i / p.leadingCoeff| :=
          List.mem_map.2 ⟨i, List.mem_range.2 (Finset.mem_range.1 hi), rfl⟩
        have hle : ((|p.coeff i / p.leadingCoeff| : ℚ) : ℝ) ≤ M := by exact_mod_cast le_foldr_max hmem
        rw [coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs, hcoeff, hlc]
        have hlcR : (p.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast hlc0
        have e : |(p.coeff i : ℝ)| = |((p.coeff i / p.leadingCoeff : ℚ) : ℝ)| * |(p.leadingCoeff : ℝ)| := by
          rw [← abs_mul]; push_cast; rw [div_mul_cancel₀ _ hlcR]
        rw [e]
        push_cast at hle ⊢
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    have hK : (Finset.range p.natDegree).sup (fun i => ‖(toR p).coeff i‖₊) ≤
        ⟨M * ‖(toR p).leadingCoeff‖₊, mul_nonneg hM0 (NNReal.coe_nonneg _)⟩ :=
      Finset.sup_le fun i hi => by
        show (‖(toR p).coeff i‖₊ : ℝ) ≤ M * ‖(toR p).leadingCoeff‖₊
        exact hs i hi
    exact_mod_cast hK
  have h3 : |x| = (‖x‖₊ : ℝ) := by simp [Real.norm_eq_abs]
  rw [h3]
  calc (‖x‖₊ : ℝ) < cauchyBound (toR p) := by exact_mod_cast h1
    _ ≤ 1 + M := h2
    _ = (rootBound p : ℝ) := by rw [rootBound]; push_cast; rfl

/-- **F3-I.** -/
theorem isolate_spec {p : QP} (hp : p ≠ 0) :
    (∀ c ∈ isolate p, ∃! x, x ∈ c.set ∧ (toR p).eval x = 0) ∧
    (∀ x : ℝ, (toR p).eval x = 0 → ∃ c ∈ isolate p, x ∈ c.set) ∧
    (isolate p).Pairwise (fun c d => ∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∧
    (∀ l u, Cell.ivl l u ∈ isolate p → l < u ∧ (toR p).eval (l : ℝ) ≠ 0 ∧ (toR p).eval (u : ℝ) ≠ 0) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := isolateIcc_spec hp (-rootBound p) (rootBound p)
  refine ⟨h1, fun x hx => h2 x ?_ hx, h3, h4⟩
  have := abs_lt_rootBound hp hx
  rw [abs_lt] at this
  push_cast
  exact ⟨this.1.le, this.2.le⟩

/-- **F3-I′.** One cell per distinct real root. -/
theorem isolate_length {p : QP} (hp : p ≠ 0) : (isolate p).length = (toR p).roots.toFinset.card := by
  have hP : toR p ≠ 0 := (toR_eq_zero_iff p).not.2 hp
  obtain ⟨h1, h2, h3, -⟩ := isolate_spec hp
  -- the root of a cell
  choose f hf using fun c (hc : c ∈ isolate p) => (h1 c hc).exists
  have hnodup : (isolate p).Nodup := by
    refine h3.imp_of_mem fun {c d} hc _ h hcd => ?_
    subst hcd
    obtain ⟨hx, -⟩ := hf c hc
    exact lt_irrefl _ (h _ hx _ hx)
  classical
  set F : Cell → ℝ := fun c => if hc : c ∈ isolate p then f c hc else 0
  have hF : ∀ c (hc : c ∈ isolate p), F c = f c hc := fun c hc => by simp [F, hc]
  have himage : (isolate p).toFinset.image F = (toR p).roots.toFinset := by
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, mem_roots_toFinset_iff hP]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hF c hc]; exact (hf c hc).2
    · intro hx
      obtain ⟨c, hc, hxc⟩ := h2 x hx
      exact ⟨c, hc, by rw [hF c hc]; exact ((h1 c hc).unique (hf c hc) ⟨hxc, hx⟩)⟩
  have hinj : Set.InjOn F (isolate p).toFinset := by
    intro c hc d hd hcd
    rw [Finset.mem_coe, List.mem_toFinset] at hc hd
    by_contra hne
    rw [hF c hc, hF d hd] at hcd
    obtain ⟨hxc, -⟩ := hf c hc
    obtain ⟨hxd, -⟩ := hf d hd
    rw [hcd] at hxc
    -- `c` and `d` are distinct cells sharing a point: impossible for a strictly ordered list
    let S : Cell → Cell → Prop := fun c d => (∀ x ∈ c.set, ∀ y ∈ d.set, x < y) ∨ (∀ x ∈ d.set, ∀ y ∈ c.set, x < y)
    haveI : Std.Symm S := ⟨fun _ _ h => h.symm⟩
    have hS : (isolate p).Pairwise S := h3.imp Or.inl
    rcases hS.forall hc hd hne with h | h
    · exact lt_irrefl _ (h _ hxc _ hxd)
    · exact lt_irrefl _ (h _ hxd _ hxc)
  rw [← himage, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]

end Risch.Sturm
