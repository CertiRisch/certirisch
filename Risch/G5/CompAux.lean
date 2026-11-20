import Risch.G5.CompExtRep
import Risch.G5.CompDeg

/-!
# G5c milestone 4 (C5a, ADR 0038 amendment F): small facts for F-S2's assembly

* `exists_hint_bound`: for all large primes the support's witnesses are `p`-integral (E-S4/E-S5's
  `hint`; C5's obligation, amendment E: choose `p` past the bound).
* `redDiv_zsmul`, `degK_nonneg`.
* `inDisc_default`: the default witness is never in a disc (`e = 0`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly

/-- The sum of the denominators of `a`'s coefficients. -/
def denSum (a : PQ) : ℕ := ((List.range (a.natDegree + 1)).map fun i => (a.coeff i).den).sum

lemma pInt_of_den_lt (p : ℕ) (q : ℚ) (h : q.den < p) : pInt p q = true := by
  simp only [pInt, bne_iff_ne, ne_eq]
  rw [Nat.mod_eq_of_lt h]; exact q.den_nz

lemma polyInt_of_denSum_lt (p : ℕ) (a : PQ) (h : denSum a < p) : polyInt p a = true := by
  simp only [polyInt, List.all_eq_true, List.mem_range]
  intro i hi
  refine pInt_of_den_lt p _ (lt_of_le_of_lt ?_ h)
  exact List.le_sum_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- **The `hint` bound.** -/
lemma exists_hint_bound (s : WSupp) : ∃ B : ℕ, ∀ p, B < p → ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
    polyInt p w.μ = true ∧ polyInt p w.α = true ∧ polyInt p (lget w.ys 0) = true := by
  refine ⟨(s.fins.map fun fw => (fw.places.map fun w =>
      denSum w.μ + denSum w.α + denSum (lget w.ys 0)).sum).sum, fun p hp fw hfw w hw => ?_⟩
  have h1 : denSum w.μ + denSum w.α + denSum (lget w.ys 0) ≤
      (fw.places.map fun w => denSum w.μ + denSum w.α + denSum (lget w.ys 0)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)
  have h2 : (fw.places.map fun w => denSum w.μ + denSum w.α + denSum (lget w.ys 0)).sum ≤
      (s.fins.map fun fw => (fw.places.map fun w =>
        denSum w.μ + denSum w.α + denSum (lget w.ys 0)).sum).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨fw, hfw, rfl⟩)
  exact ⟨polyInt_of_denSum_lt p _ (by omega), polyInt_of_denSum_lt p _ (by omega),
    polyInt_of_denSum_lt p _ (by omega)⟩

lemma inDisc_default (p : ℕ) (xA yA : ℚ) : inDisc p xA yA (default : PlaceW) = false := by
  simp only [inDisc, Bool.and_eq_false_iff]
  left; left; decide

lemma degK_nonneg {K : Type*} (A : PtK K →₀ ℤ) (h : 0 ≤ A) : 0 ≤ degK A :=
  Finset.sum_nonneg fun P _ => h P

section Red

variable {p : ℕ} [hp : Fact p.Prime]

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma redDiv_zsmul (f : PQ) (r : ℤ) (D : Divisor C) :
    redDiv (p := p) C f (r • D) = r • redDiv (p := p) C f D := by
  unfold redDiv
  rw [Finsupp.sum_of_support_subset (r • D) Finsupp.support_smul
    (fun v m => m • ptsRed (p := p) C f v) (fun _ _ => zero_smul _ _), Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

end Red

end Risch.G5
