import Risch.GC.C5c.RedRank

/-!
# ADR 0065 C5c-3, S5: `deg redPlace P ≤ deg P` (§19.24, review H-2), part (a): coordinates on `L(m·x_∞)`

`L(m·x_∞)` has the basis `x^a·wⱼ` (`a + δⱼ ≤ m`, `spanFam`). A coefficient vector `e` gives `Σ e_k·(x^a wⱼ) = LamF (uOf e)`,
and when `e` is `p`-integral its reduction is `LamK (uOf e) = Σ ē_k·(x̄^a w̄ⱼ)` (`LamF_uOf`, `LamK_uOf`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

variable (C) in
/-- The coordinate vector `e` read as polynomial coefficients: `uⱼ = Σ_a e_{(j,a)}·X^a`. -/
noncomputable def uOf (δ : List ℤ) (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) : Fin C.n → ℚ[X] :=
  fun j => ∑ a : Fin (lenN C δ m j), Polynomial.C (e ⟨j, a⟩) * X ^ (a : ℕ)

lemma IntP_uOf (m : ℕ) {e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ} (he : ∀ k, e k ∈ Zq q) (j : Fin C.n) :
    IntP q (uOf C δ m e j) :=
  IntP_sum _ _ fun a _ => fun i => by
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact he _
    · exact (Zq q).zero_mem

/-- `Σ e_k·(x^a wⱼ) = LamF (uOf e)`. -/
lemma LamF_uOf (m : ℕ) (e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ) :
    ∑ k, e k • spanFam C B δ m k = LamF C B (uOf C δ m e) := by
  rw [LamF, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [uOf, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [spanFam, Algebra.smul_def, map_mul, map_pow, ← xF_eq_algebraMap (C := C),
    show algebraMap ℚ[X] (FF C) (Polynomial.C (e ⟨j, a⟩)) = algebraMap ℚ (FF C) (e ⟨j, a⟩) from
      (IsScalarTower.algebraMap_apply ℚ ℚ[X] (FF C) _).symm, mul_assoc]

variable (C) in
/-- The reduced family `x̄^a·w̄ⱼ`, on `C`'s index set. -/
noncomputable def famK (hn : (redCurve q C).n = C.n) (m : ℕ) :
    (Σ j : Fin C.n, Fin (lenN C δ m j)) → FF Cb :=
  fun p => xF Cb ^ (p.2 : ℕ) * (redBasis q B).elemR Cb (finCongr hn.symm p.1)

lemma redK_C_mul_X_pow (r : ℚ) (a : ℕ) :
    redK q (Polynomial.C r * X ^ a) = Polynomial.C (algebraMap (ZMod q) (Kbar q) ((r : ℚ) : ZMod q)) * X ^ a := by
  ext i
  rw [coeff_redK, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- `LamK (uOf e) = Σ ē_k·(x̄^a w̄ⱼ)` for `p`-integral `e`. -/
lemma LamK_uOf (hn : (redCurve q C).n = C.n) (m : ℕ) {e : (Σ j : Fin C.n, Fin (lenN C δ m j)) → ℚ}
    (he : ∀ k, e k ∈ Zq q) :
    LamK C Cb (redBasis q B) (uOf C δ m e) =
      ∑ k, algebraMap (ZMod q) (Kbar q) ((e k : ℚ) : ZMod q) • famK q C (B := B) hn m k := by
  rw [LamK_eq hn, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmono : ∀ a : Fin (lenN C δ m j), IntP q (Polynomial.C (e ⟨j, a⟩) * X ^ (a : ℕ)) := fun a i => by
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact he _
    · exact (Zq q).zero_mem
  rw [uOf, redK_sum _ _ fun a _ => hmono a, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [redK_C_mul_X_pow, famK, Algebra.smul_def, map_mul, map_pow, ← xF_eq_algebraMap (C := Cb),
    show algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C (algebraMap (ZMod q) (Kbar q) ((e ⟨j, a⟩ : ℚ) : ZMod q))) =
      algebraMap (Kbar q) (FF Cb) (algebraMap (ZMod q) (Kbar q) ((e ⟨j, a⟩ : ℚ) : ZMod q)) from
    (IsScalarTower.algebraMap_apply (Kbar q) (Kbar q)[X] (FF Cb) _).symm, mul_assoc]

end Risch.GC.C5c
