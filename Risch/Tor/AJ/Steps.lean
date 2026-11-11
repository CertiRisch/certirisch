import Risch.Tor.AJ.Div

/-!
# Abel–Jacobi, route (B): the group law as divisor relations (ADR 0020, U6)

For points `A, B` of the model over `C` (Mathlib's `Point`), some `g ∈ L` has divisor
`[A] + [B] − [A + B] − [O]` (`step`): `1` when one is `O`; the vertical `X − X_A` when
`B = −A`; else the line through `A, B` over the vertical through `A + B`. By induction,
`[A] − [O] + Σ nᵢ([Qᵢ] − [O]) = [A + Σ nᵢQᵢ] − [O] + div G` (`sum_rel`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor.AJ

open Risch Risch.Hyp Polynomial Laurent HahnSeries Classical WeierstrassCurve

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : HypInput} {c : HypCert} {hc : checkCurve inp c = true}
  {R : HypRealization inp C L}

/-- The model over `C`. -/
noncomputable abbrev WC (inp : HypInput) (C : Type u) [Field C] [CharZero C] : WeierstrassCurve C :=
  (model inp.P).toW.baseChange C

/-- Coordinates of a point (`none` for `O`). -/
def cd {inp : HypInput} : (WC inp C).toAffine.Point → Option (C × C)
  | .zero => none
  | .some x y _ => some (x, y)

lemma cd_zero : cd (0 : (WC inp C).toAffine.Point) = none := by
  rw [Affine.Point.zero_def]; rfl

lemma WC_a₁ : (WC inp C).a₁ = 0 := by simp [WC, WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW]
lemma WC_a₃ : (WC inp C).a₃ = 0 := by simp [WC, WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW]
lemma WC_a₂ : (WC inp C).a₂ = A2 inp := by simp [WC, WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW, A2]
lemma WC_a₄ : (WC inp C).a₄ = A4 inp := by simp [WC, WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW, A4]
lemma WC_a₆ : (WC inp C).a₆ = A6 inp := by simp [WC, WeierstrassCurve.baseChange, WeierstrassCurve.map, Model.toW, A6]

lemma WC_eqn {x y : C} (h : (WC inp C).toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + A2 inp * x ^ 2 + A4 inp * x + A6 inp := by
  rw [Affine.equation_iff] at h
  simp only [WC_a₁, WC_a₃, WC_a₂, WC_a₄, WC_a₆] at h
  linear_combination h

lemma WC_negY (x y : C) : (WC inp C).toAffine.negY x y = -y := by
  simp only [Affine.negY, WC_a₁, WC_a₃]; ring

variable (hc R) in
/-- **One step of the group law:** `[A] + [B] − [A + B] − [O]` is principal. -/
theorem step (h3 : pdeg inp.P = 3) (A B : (WC inp C).toAffine.Point) :
    ∃ g : L, HasDiv hc R g (δ (cd A) + δ (cd B) - δ (cd (A + B)) - δ none) := by
  rcases A with _ | ⟨x₁, y₁, h₁⟩
  · refine ⟨1, hasDiv_congr hasDiv_one ?_⟩
    rw [← Affine.Point.zero_def, zero_add, cd_zero]; funext r; simp
  rcases B with _ | ⟨x₂, y₂, h₂⟩
  · refine ⟨1, hasDiv_congr hasDiv_one ?_⟩
    rw [← Affine.Point.zero_def, add_zero, cd_zero]; funext r; simp
  have e₁ := WC_eqn h₁.1
  by_cases hxy : x₁ = x₂ ∧ y₁ = (WC inp C).toAffine.negY x₂ y₂
  · -- `B = −A`: the vertical
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, cd_zero]
    obtain ⟨rfl, hy⟩ := hxy
    rw [WC_negY] at hy
    refine ⟨_, hasDiv_congr (hasDiv_vert (hc := hc) (R := R) h3 e₁) ?_⟩
    have : y₂ = -y₁ := by rw [hy]; ring
    funext r; simp only [cd, this, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
  -- the line through `A, B` over the vertical through `A + B`
  rw [Affine.Point.add_some hxy]
  have he₃ := WC_eqn (Affine.nonsingular_add h₁ h₂ hxy).1
  set l := (WC inp C).toAffine.slope x₁ x₂ y₁ y₂ with hld
  set x₃ := (WC inp C).toAffine.addX x₁ x₂ l with hx₃
  set ν := y₁ - l * x₁
  have hy₃ : (WC inp C).toAffine.addY x₁ x₂ y₁ l = -(l * x₃ + ν) := by
    simp only [Affine.addY, Affine.negY, Affine.negAddY, WC_a₁, WC_a₃]
    rw [← hx₃]; simp only [ν]; ring
  rw [hy₃] at he₃
  have hcd : ∀ h, cd (Affine.Point.some (W' := (WC inp C).toAffine) x₃
      ((WC inp C).toAffine.addY x₁ x₂ y₁ l) h) = some (x₃, -(l * x₃ + ν)) := fun h => by
    rw [← hy₃]; rfl
  rw [hcd]
  -- `B` is on the line
  have hl₂ : y₂ = l * x₂ + ν := by
    by_cases hx : x₁ = x₂
    · have hny : y₁ ≠ (WC inp C).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hny
      subst hx this; simp only [ν]; ring
    · rw [hld, Affine.slope_of_X_ne hx]
      have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      simp only [ν]; rw [hld, Affine.slope_of_X_ne hx]; field_simp; ring
  -- Vieta from Mathlib's factorization
  have hv := (WC inp C).toAffine.addPolynomial_slope h₁.1 h₂.1 hxy
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hv
  simp only [Cubic.mk.injEq] at hv
  obtain ⟨-, hb, hc', hd⟩ := hv
  rw [← hld, ← hx₃] at hb hc' hd
  simp only [WC_a₁, WC_a₃, WC_a₂, WC_a₄, WC_a₆] at hb hc' hd
  have e1 : x₁ + x₂ + x₃ = l ^ 2 - A2 inp := by linear_combination hb
  have e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A4 inp - 2 * l * ν := by
    simp only [ν]; linear_combination -hc'
  have e3 : x₁ * x₂ * x₃ = ν ^ 2 - A6 inp := by simp only [ν]; linear_combination hd
  have hL := hasDiv_line (hc := hc) (R := R) h3 e1 e2 e3
  have hV := hasDiv_vert (hc := hc) (R := R) h3 he₃
  refine ⟨_, hasDiv_congr (hasDiv_div hL hV) ?_⟩
  have h1 : l * x₁ + ν = y₁ := by simp only [ν]; ring
  rw [h1, ← hl₂, neg_neg]
  funext r; simp only [cd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring

variable (hc R) in
/-- `[A] − [O] + n([Q] − [O]) = [A + nQ] − [O] + div g`. -/
theorem zsmul_rel (h3 : pdeg inp.P = 3) (A Q : (WC inp C).toAffine.Point) (n : ℤ) :
    ∃ g : L, HasDiv hc R g (δ (cd A) - δ none + n • (δ (cd Q) - δ none) -
      (δ (cd (A + n • Q)) - δ none)) := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, hasDiv_congr hasDiv_one (by funext r; simp)⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := step hc R h3 (A + (n : ℤ) • Q) Q
    refine ⟨g * g', hasDiv_congr (hasDiv_mul hg hg') ?_⟩
    rw [show A + ((n : ℤ) + 1) • Q = A + (n : ℤ) • Q + Q by rw [add_zsmul, one_zsmul, add_assoc]]
    funext r; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | pred n ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := step hc R h3 (A + (-(n : ℤ) - 1) • Q) Q
    refine ⟨g / g', hasDiv_congr (hasDiv_div hg hg') ?_⟩
    have e : A + (-(n : ℤ) - 1) • Q + Q = A + (-(n : ℤ)) • Q := by
      rw [sub_zsmul, one_zsmul]; abel
    rw [e]
    funext r; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

variable (hc R) in
/-- `[A] − [O] + Σ nᵢ([Qᵢ] − [O]) = [A + Σ nᵢQᵢ] − [O] + div G`. -/
theorem list_rel (h3 : pdeg inp.P = 3) (Ls : List ((WC inp C).toAffine.Point × ℤ)) :
    ∀ A : (WC inp C).toAffine.Point, ∃ G : L, HasDiv hc R G
      (δ (cd A) - δ none + (Ls.map fun p => p.2 • (δ (cd p.1) - δ none)).sum -
        (δ (cd (A + (Ls.map fun p => p.2 • p.1).sum)) - δ none)) := by
  induction Ls with
  | nil => intro A; exact ⟨1, hasDiv_congr hasDiv_one (by funext r; simp)⟩
  | cons p Ls ih =>
    intro A
    obtain ⟨g, hg⟩ := zsmul_rel hc R h3 A p.1 p.2
    obtain ⟨G, hG⟩ := ih (A + p.2 • p.1)
    refine ⟨g * G, hasDiv_congr (hasDiv_mul hg hG) ?_⟩
    simp only [List.map_cons, List.sum_cons, ← add_assoc]
    funext r; simp only [Pi.add_apply, Pi.sub_apply]; ring

end Risch.Tor.AJ
