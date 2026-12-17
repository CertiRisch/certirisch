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
    rw [if_pos hu0, if_pos hu1, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 (by simp)),
      Finset.card_singleton]
    push_cast
    ring
  · rw [if_neg hu0, if_neg (fun h => hu0 (hu.1 h)), Finset.union_empty]
    ring

end Risch.Sturm
