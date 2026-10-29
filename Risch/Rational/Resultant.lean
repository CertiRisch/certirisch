import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Risch.Rational.HermiteReduce

/-!
# Executable resultants (task 8)

`Poly.resultant f g` computes Mathlib's `Polynomial.resultant` (the
determinant of the Sylvester matrix) by the Euclidean remainder sequence, and
`Poly.resultantMN f g m n` its version with explicit sizes `m ≥ deg f`,
`n ≥ deg g`. Both are proved equal to Mathlib's (`toPoly_resultant`,
`toPoly_resultantMN`) using `resultant_add_mul_left`, `resultant_add_left_deg`,
`resultant_comm` and `resultant_C_zero_right`.
-/

namespace Risch.Poly

open CompPoly CPolynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The Euclidean resultant `res(f, g)` at sizes `(deg f, deg g)`; `fuel`
bounds the number of steps. -/
def resAux : ℕ → Poly K → Poly K → K
  | 0, _, _ => 0
  | fuel + 1, f, g =>
    if g.natDegree = 0 then g.coeff 0 ^ f.natDegree
    else if f.natDegree < g.natDegree then
      (-1) ^ (f.natDegree * g.natDegree) * resAux fuel g f
    else
      let r := f - g * (f / g)
      (-1) ^ (g.natDegree * (f.natDegree - r.natDegree)) *
        g.leadingCoeff ^ (f.natDegree - r.natDegree) *
        (-1) ^ (r.natDegree * g.natDegree) * resAux fuel g r

/-- The resultant `res(f, g)` at sizes `(deg f, deg g)`. -/
def resultant (f g : Poly K) : K :=
  resAux (2 * (f.natDegree + g.natDegree) + 2) f g

/-- The resultant at sizes `m ≥ deg f`, `n ≥ deg g`. -/
def resultantMN (f g : Poly K) (m n : ℕ) : K :=
  (-1) ^ (n * (m - f.natDegree)) * g.coeff n ^ (m - f.natDegree) *
    f.coeff f.natDegree ^ (n - g.natDegree) * resultant f g

/-! ## Correctness -/

lemma toPoly_mod_eq (f g : Poly K) :
    toPoly (f - g * (f / g)) = toPoly f % toPoly g := by
  rw [toPoly_sub, toPoly_mul, toPoly_div', EuclideanDomain.mod_eq_sub_mul_div]

omit [DecidableEq K] in
/-- `deg (f / g) + deg g ≤ deg f` for `g ≠ 0` with `deg g ≤ deg f`. -/
lemma natDegree_div_add_le (F G : Polynomial K) (hG : G ≠ 0)
    (hle : G.natDegree ≤ F.natDegree) : (F / G).natDegree + G.natDegree ≤ F.natDegree := by
  by_cases hq : F / G = 0
  · rw [hq, Polynomial.natDegree_zero, zero_add]
    exact hle
  by_cases hG0 : G.natDegree = 0
  · rw [hG0, add_zero, Polynomial.eq_C_of_natDegree_eq_zero hG0, Polynomial.div_C]
    exact Polynomial.natDegree_mul_C_le _ _
  have hF : F = G * (F / G) + F % G := (EuclideanDomain.div_add_mod F G).symm
  have hlt : (F % G).natDegree < (G * (F / G)).natDegree := by
    rw [Polynomial.natDegree_mul hG hq]
    exact (Polynomial.natDegree_mod_lt F hG0).trans_le (Nat.le_add_right _ _)
  conv_rhs => rw [hF, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
  rw [Polynomial.natDegree_mul hG hq]
  omega

/-- `resAux` computes Mathlib's resultant at sizes `(deg f, deg g)`, given
enough fuel. -/
theorem resAux_eq : ∀ (fuel : ℕ) (f g : Poly K),
    2 * (f.natDegree + g.natDegree) + (if f.natDegree < g.natDegree then 2 else 1) ≤ fuel →
    resAux fuel f g = Polynomial.resultant (toPoly f) (toPoly g) := by
  intro fuel
  induction fuel with
  | zero => intro f g h; split_ifs at h <;> omega
  | succ fuel ih =>
    intro f g hfuel
    simp only [natDegree_toPoly] at hfuel ⊢
    by_cases h0 : (toPoly g).natDegree = 0
    · obtain ⟨c, hc⟩ : ∃ c, toPoly g = Polynomial.C c :=
        ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
      have hg0 : g.natDegree = 0 := by rw [natDegree_toPoly]; exact h0
      simp only [resAux, hg0, ↓reduceIte]
      rw [coeff_toPoly, hc, Polynomial.coeff_C_zero, natDegree_toPoly,
        show (Polynomial.C c).natDegree = 0 from Polynomial.natDegree_C c,
        Polynomial.resultant_C_zero_right]
    have hg0 : ¬ g.natDegree = 0 := by rw [natDegree_toPoly]; exact h0
    by_cases hlt : (toPoly f).natDegree < (toPoly g).natDegree
    · have hlt' : f.natDegree < g.natDegree := by rw [natDegree_toPoly, natDegree_toPoly]; exact hlt
      simp only [resAux, hg0, hlt', ↓reduceIte]
      rw [ih g f (by simp only [natDegree_toPoly] at *; split_ifs at hfuel ⊢ <;> omega),
        Polynomial.resultant_comm (toPoly f), natDegree_toPoly, natDegree_toPoly]
    · have hlt' : ¬ f.natDegree < g.natDegree := by
        rw [natDegree_toPoly, natDegree_toPoly]; exact hlt
      have hG : toPoly g ≠ 0 := fun h => h0 (by rw [h, Polynomial.natDegree_zero])
      set r := f - g * (f / g) with hr
      have hrp : toPoly r = toPoly f % toPoly g := toPoly_mod_eq f g
      have hdr : (toPoly r).natDegree < (toPoly g).natDegree := by
        rw [hrp]; exact Polynomial.natDegree_mod_lt _ h0
      simp only [resAux, hg0, hlt', ↓reduceIte, ← hr]
      rw [ih g r (by simp only [natDegree_toPoly] at *; split_ifs at hfuel ⊢ <;> omega)]
      simp only [natDegree_toPoly, leadingCoeff_toPoly]
      -- `res(f, g) = res(r, g)` at sizes `(deg f, deg g)`
      have hf : toPoly f = toPoly r + toPoly g * (toPoly f / toPoly g) := by
        rw [hrp, add_comm, EuclideanDomain.div_add_mod]
      have hstep : Polynomial.resultant (toPoly f) (toPoly g) =
          Polynomial.resultant (toPoly r) (toPoly g) (toPoly f).natDegree (toPoly g).natDegree := by
        set mF := (toPoly f).natDegree
        set nG := (toPoly g).natDegree
        have h := Polynomial.resultant_add_mul_left (toPoly r) (toPoly g) (toPoly f / toPoly g)
          mF nG (natDegree_div_add_le _ _ hG (by omega)) le_rfl
        rw [← hf] at h
        exact h
      rw [hstep]
      have hk : (toPoly f).natDegree = (toPoly r).natDegree +
          ((toPoly f).natDegree - (toPoly r).natDegree) := by omega
      rw [hk, Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl, ← hk,
        Polynomial.resultant_comm (toPoly r), Polynomial.leadingCoeff]
      ring

theorem toPoly_resultant (f g : Poly K) :
    resultant f g = Polynomial.resultant (toPoly f) (toPoly g) :=
  resAux_eq _ f g (by split_ifs <;> omega)

/-- `resultantMN` computes Mathlib's resultant at sizes `m ≥ deg f`, `n ≥ deg g`. -/
theorem toPoly_resultantMN (f g : Poly K) {m n : ℕ} (hm : f.natDegree ≤ m)
    (hn : g.natDegree ≤ n) :
    resultantMN f g m n = Polynomial.resultant (toPoly f) (toPoly g) m n := by
  rw [natDegree_toPoly] at hm hn
  have hm' : m = (toPoly f).natDegree + (m - (toPoly f).natDegree) := by omega
  have hn' : n = (toPoly g).natDegree + (n - (toPoly g).natDegree) := by omega
  rw [hm', Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl, ← hm', hn',
    Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, ← hn', resultantMN, toPoly_resultant,
    coeff_toPoly, coeff_toPoly, natDegree_toPoly, natDegree_toPoly]
  ring

end Risch.Poly
