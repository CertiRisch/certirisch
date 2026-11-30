import Risch.AlgC.M1.DPlaceEx
import Risch.Rational.RothsteinTrager

/-!
# ADR 0054 stage P5 (M1⁰): residue polynomials as products (for M1-S13⁰)

`isMono_prod_iff`: `c·∏ (aᵢ − bᵢ·Z)` (`c ≠ 0`, `bᵢ ≠ 0`) is a monomial iff every `aᵢ = 0`.
`rtResultantMath_map`: over an algebraically closed field, the Rothstein–Trager polynomial is
`lc(D)^{d−1}·∏_{D(α)=0} (A(α) − D′(α)·Z)` (Mathlib's `resultant_eq_prod_eval`).
-/

namespace Risch.AlgC.M1

open Polynomial

section Mono

variable {K : Type*} [Field K]

/-- A polynomial is a nonzero monomial. -/
def IsMono (P : K[X]) : Prop := P ≠ 0 ∧ ∀ j < P.natDegree, P.coeff j = 0

lemma IsMono.eq {P : K[X]} (h : IsMono P) : P = Polynomial.C P.leadingCoeff * X ^ P.natDegree := by
  ext j
  rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj; rfl
  · rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact h.2 j hlt
    · exact coeff_eq_zero_of_natDegree_lt hgt

lemma isMono_map_iff {L : Type*} [Field L] (f : K →+* L) (P : K[X]) : IsMono (P.map f) ↔ IsMono P := by
  simp only [IsMono, Polynomial.map_ne_zero_iff f.injective, natDegree_map, coeff_map,
    map_eq_zero_iff f f.injective]

lemma prod_C_mul_X (s : Multiset (K × K)) :
    (s.map fun ab => Polynomial.C (-ab.2) * X).prod =
      Polynomial.C (s.map fun ab => -ab.2).prod * X ^ (Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, map_mul]; ring

/-- **Monomials among products of linear factors.** -/
lemma isMono_prod_iff (c : K) (hc : c ≠ 0) (s : Multiset (K × K)) (hb : ∀ ab ∈ s, ab.2 ≠ 0) :
    IsMono (Polynomial.C c * (s.map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2).prod) ↔
      ∀ ab ∈ s, ab.1 = 0 := by
  have hfac : ∀ ab ∈ s, Polynomial.C ab.1 - X * Polynomial.C ab.2 ≠ 0 := fun ab hab h0 => by
    have := congrArg (fun p => p.coeff 1) h0
    simp [coeff_C] at this
    exact hb ab hab this
  have hP0 : Polynomial.C c * (s.map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2).prod ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.2 hc) (Multiset.prod_ne_zero (by
      rw [Multiset.mem_map]; rintro ⟨ab, hab, h0⟩; exact hfac ab hab h0))
  constructor
  · intro hm ab hab
    by_contra ha
    have hroot : (Polynomial.C c * (s.map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2).prod).eval
        (ab.1 / ab.2) = 0 := by
      rw [eval_mul, eval_multiset_prod]
      apply mul_eq_zero_of_right
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      refine ⟨_, Multiset.mem_map_of_mem _ hab, ?_⟩
      simp only [eval_sub, eval_C, eval_mul, eval_X]
      rw [div_mul_cancel₀ _ (hb ab hab), sub_self]
    rw [hm.eq, eval_mul, eval_C, eval_pow, eval_X] at hroot
    rcases mul_eq_zero.1 hroot with h | h
    · exact (leadingCoeff_ne_zero.2 hm.1) h
    · exact div_ne_zero ha (hb ab hab) (pow_eq_zero_iff'.1 h).1
  · intro h0
    have heq : (s.map fun ab => Polynomial.C ab.1 - X * Polynomial.C ab.2) =
        s.map fun ab => Polynomial.C (-ab.2) * X := by
      refine Multiset.map_congr rfl fun ab hab => ?_
      rw [h0 ab hab, map_zero, map_neg]; ring
    refine ⟨hP0, fun j hj => ?_⟩
    rw [heq, prod_C_mul_X, ← mul_assoc, ← map_mul] at hj ⊢
    have hc' : c * (s.map fun ab => -ab.2).prod ≠ 0 := mul_ne_zero hc (Multiset.prod_ne_zero (by
      rw [Multiset.mem_map]; rintro ⟨ab, hab, h⟩; exact hb ab hab (neg_eq_zero.1 h)))
    rw [natDegree_C_mul_X_pow _ _ hc'] at hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

end Mono

section RT

variable {K Ck : Type*} [Field K] [Field Ck] [IsAlgClosed Ck] (φ : K →+* Ck)

lemma eval_C_map_C (p : K[X]) (α : Ck) :
    ((p.map φ).map (Polynomial.C : Ck →+* Ck[X])).eval (Polynomial.C α) = Polynomial.C ((p.map φ).eval α) := by
  rw [eval_map, eval₂_hom]

/-- **The Rothstein–Trager polynomial as a product** over the roots of `D` in `Ck`. -/
lemma rtResultantMath_map (A D : K[X]) (hAD : A.natDegree < D.natDegree) :
    (Risch.rtResultantMath A D).map φ = Polynomial.C ((D.map φ).leadingCoeff ^ (D.natDegree - 1)) *
      ((D.map φ).roots.map fun α => Polynomial.C ((A.map φ).eval α) -
        X * Polynomial.C ((derivative (D.map φ)).eval α)).prod := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hAD
  set ψ : K[X] →+* Ck[X] := mapRingHom φ
  rw [show (Risch.rtResultantMath A D).map φ = ψ (Risch.rtResultantMath A D) from rfl, Risch.rtResultantMath,
    ← resultant_map_map]
  have hf : (D.map Polynomial.C).map ψ = (D.map φ).map Polynomial.C := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; ext <;> simp [ψ]
  have hg : (A.map Polynomial.C - Polynomial.C X * (derivative D).map Polynomial.C).map ψ =
      (A.map φ).map Polynomial.C - Polynomial.C X * (derivative (D.map φ)).map Polynomial.C := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, map_C,
      derivative_map, Polynomial.map_map, Polynomial.map_map]
    congr 2 <;> [skip; (congr 1; simp [ψ]); skip] <;> (congr 1; ext <;> simp [ψ])
  rw [hf, hg]
  have hdeg : ((D.map φ).map (Polynomial.C : Ck →+* Ck[X])).natDegree = D.natDegree := by
    rw [natDegree_map_eq_of_injective (Polynomial.C_injective), natDegree_map]
  have hsplit : ((D.map φ).map (Polynomial.C : Ck →+* Ck[X])).Splits := (IsAlgClosed.splits _).map _
  rw [← hdeg, resultant_eq_prod_eval _ _ _ ?_ hsplit, hdeg, leadingCoeff_map_of_injective Polynomial.C_injective,
    (IsAlgClosed.splits (D.map φ)).roots_map_of_injective Polynomial.C_injective, Multiset.map_map]
  · rw [map_pow]
    congr 2
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp, eval_sub, eval_mul, eval_C, eval_C_map_C]
    rw [show eval (Polynomial.C α) (map Polynomial.C (derivative (map φ D))) =
      Polynomial.C (eval α (derivative (map φ D))) from by rw [eval_map, eval₂_hom]]
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_map_eq_of_injective Polynomial.C_injective, natDegree_map]; omega
    · refine (natDegree_C_mul_le _ _).trans ?_
      simp only [natDegree_map_eq_of_injective Polynomial.C_injective]
      exact natDegree_derivative_le _

end RT

end Risch.AlgC.M1
