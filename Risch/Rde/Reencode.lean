import Risch.Rde.Liouvillian
import Risch.Rde.Bound

/-!
# Re-encoding, `W`, the constant-field answer, the base bound (ADR 0005, P9; signed off 2026-11-02)

* `findW_spec`: `W` is computed by P6's `solve` on `Aᵀ·W = vec`; an `.inr` result is a vector in
  `ker A` with `vec·y ≠ 0` (review 2, M-2).
* `reencode_spans`: the re-encoding (block (7.18), p.234) of a pipeline's output satisfies the
  spanning contract.
* `constFieldAns`, `constFieldAns_spec`, `paramRde_constField`: the bottom of the recursion. With
  the zero derivation, `Dy + b·y = Σ cᵢgᵢ` is `b·y = Σ cᵢgᵢ`; the answer `f = (1)`, one row
  `(−g; b)`, `W = (1)` is computed, and both `Check` and `Spans` are proved. `constFieldAns` is
  the definition the end-to-end path tests execute.
* `boundBase_param_sound`: the parametric base-case bound (ParamRdeBoundDegreeBase, p.227).
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

/-! ## Computing `W` -/

/-- **Computing `W`**: `solve` either returns `W` with `Aᵀ·W = vec`, or a vector in `ker A` with
`vec·y ≠ 0`. -/
theorem findW_spec {k : Type*} [Field k] [DecidableEq k] {s n : ℕ}
    (A : Matrix (Fin s) (Fin n) k) (vec : Fin n → k) :
    match Risch.Linear.solve n s A.transpose vec with
    | .inl W => ∀ j, ∑ l, W l * A l j = vec j
    | .inr y => Matrix.mulVec A y = 0 ∧ dotProduct y vec ≠ 0 := by
  have h := Risch.Linear.solve_spec n s A.transpose vec
  split
  next W hW =>
    rw [hW] at h
    intro j
    have := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  next y hy =>
    rw [hy] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [← Matrix.vecMul_transpose]; exact h1, h2⟩

variable {k : Type*} [Field k] [Differential k]

/-! ## Re-encoding -/

/-- **The re-encoding stage**: from a pipeline whose solution set is `PSound` over
`T (c, d) = (c, (Σ cᵢ Rᵢ + Σ dⱼ Hⱼ)/h)` with constraint rows `A`, every solution is
`y = Σ d′ᵢ (Rᵢ/h) + Σ dⱼ (Hⱼ/h)` with `d′ = c` (block (7.18)) and the rows `A` on `(c, d)`. -/
theorem reencode_spans (b : k) {m r s : ℕ} (g : Fin m → k) (R : Fin m → k) (H : Fin r → k)
    (h : k) (_hh : h ≠ 0) (A : Fin s → Fin (m + r) → k) (_hA : ∀ l j, (A l j)′ = 0)
    (hsound : PSound (fun x : (Fin m → k) × k => IsConstVec x.1 ∧ x.2′ + b * x.2 = ∑ i, x.1 i * g i)
      (fun x : (Fin m → k) × (Fin r → k) => IsConstVec x.1 ∧ IsConstVec x.2 ∧
        ∀ l, ∑ j, A l j * Fin.append x.1 x.2 j = 0)
      (fun x => (x.1, (∑ i, x.1 i * R i + ∑ j, x.2 j * H j) / h))) :
    ∀ (c : Fin m → k) (y : k), IsConstVec c → y′ + b * y = ∑ i, c i * g i →
      ∃ (d' : Fin m → k) (d : Fin r → k), IsConstVec d' ∧ IsConstVec d ∧ d' = c ∧
        (∀ l, ∑ j, A l j * Fin.append c d j = 0) ∧
        y = ∑ i, d' i * (R i / h) + ∑ j, d j * (H j / h) := by
  intro c y hc hy
  obtain ⟨⟨c', d⟩, ⟨-, hd, hA⟩, hT⟩ := (hsound (c, y)).mp ⟨hc, hy⟩
  simp only [Prod.mk.injEq] at hT
  obtain ⟨rfl, rfl⟩ := hT
  refine ⟨c', d, hc, hd, rfl, hA, ?_⟩
  rw [add_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _

/-! ## The constant field -/

/-- **The constant-field answer** (computed): `f = (1)`, one row `(−g; b)`, `W = (1)`. -/
def constFieldAns {m : ℕ} (b : k) (g : Fin m → k) : ParamRdeAns k m :=
  ⟨1, ![1], 1, fun _ => Fin.addCases (motive := fun _ => k) (fun i => -g i) (fun _ => b), ![1]⟩

/-- **With the zero derivation, `constFieldAns` passes `Check` and spans.** -/
theorem constFieldAns_spec (h0 : ∀ x : k, x′ = 0) {m : ℕ} (b : k) (g : Fin m → k) :
    (constFieldAns b g).Check b g ∧ (constFieldAns b g).Spans b g := by
  constructor
  · refine ⟨fun _ _ => h0 _, ?_⟩
    show ∀ j : Fin (m + 1), ∑ l : Fin 1, (![1] : Fin 1 → k) l *
        Fin.addCases (motive := fun _ => k) (fun i => -g i) (fun _ => b) j =
      Fin.addCases (motive := fun _ => k) (fun i => -g i)
        (fun j' => ((![1] : Fin 1 → k) j')′ + b * (![1] : Fin 1 → k) j') j
    intro j
    refine Fin.addCases (fun i => ?_) (fun x => ?_) j
    · simp
    · simp [h0]
  · show ∀ (c : Fin m → k) (y : k), IsConstVec c → y′ + b * y = ∑ i, c i * g i →
      ∃ d : Fin 1 → k, IsConstVec d ∧ (∀ _l : Fin 1, ∑ j : Fin (m + 1),
        Fin.addCases (motive := fun _ => k) (fun i => -g i) (fun _ => b) j * Fin.append c d j = 0) ∧
        y = ∑ j : Fin 1, d j * (![1] : Fin 1 → k) j
    intro c y _ hy
    rw [h0, zero_add] at hy
    refine ⟨![y], fun _ => h0 _, fun _ => ?_, by simp⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
      Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, Finset.sum_neg_distrib, hy]
    rw [neg_add_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The parametric RDE over the constant field** (the bottom of the recursion), as signed off:
the answer is `constFieldAns`. -/
theorem paramRde_constField (b : ℚ) {m : ℕ} (g : Fin m → ℚ) :
    ∃ ans : ParamRdeAns ℚ m, (letI : Differential ℚ := ⟨0⟩; ans.Check b g ∧ ans.Spans b g) :=
  letI : Differential ℚ := ⟨0⟩
  ⟨constFieldAns b g, constFieldAns_spec (fun _ => rfl) b g⟩

/-! ## The parametric base-case bound (p.227) -/

theorem boundBaseN_mono (a b : ℚ[X]) {c₁ c₂ : ℚ[X]} (h : c₁.natDegree ≤ c₂.natDegree) :
    boundBaseN a b c₁ ≤ boundBaseN a b c₂ := by
  unfold boundBaseN
  exact max_le_max le_rfl (by omega)

theorem boundBase_mono (a b : ℚ[X]) {c₁ c₂ : ℚ[X]} (h : c₁.natDegree ≤ c₂.natDegree) :
    boundBase a b c₁ ≤ boundBase a b c₂ := by
  unfold boundBase
  split_ifs
  · exact max_le_max (boundBaseN_mono a b h) (max_le_max le_rfl (by omega))
  · exact boundBaseN_mono a b h

/-- **The parametric base-case bound** (ParamRdeBoundDegreeBase, p.227): `D = d/dt` over `ℚ`,
`dc = max deg qᵢ`, all computed (P8's `boundBase` with `dc`). -/
theorem boundBase_param_sound (a b : ℚ[X]) (ha : a ≠ 0) {m : ℕ} (q : Fin m → ℚ[X]) (dc : ℕ)
    (hdc : ∀ i, (q i).natDegree ≤ dc) (c : Fin m → ℚ) (p : ℚ[X])
    (hp : a * derivative p + b * p = ∑ i, C (c i) * q i) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ boundBase a b (X ^ dc) := by
  rcases boundBase_sound a b _ p ha hp with h | h
  · exact Or.inl h
  · right
    refine h.trans (boundBase_mono a b ?_)
    rw [natDegree_X_pow]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hdc i)

end Risch.Rde
