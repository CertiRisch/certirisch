import Risch.Roots.FQ.Lucky
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# ADR 0059 stage 59-F4: the degree bound (R-S8)

A root `ρ ∈ FQ k` of `S` is a root of the cleared polynomial `P` over `ℤ[c]` in the fraction field.
By the rational root theorem over the UFD `ℤ[c]`, in lowest terms `ρ = num/den` with
`den ∣ lc(P)` and `num ∣ P_j`, the first nonzero coefficient (`ρ ≠ 0` is a root of `P / zʲ`). So
`lc·ρ = num·(lc/den) ∈ ℤ[c]`, of total degree `≤ totdeg lc + totdeg P_j`.
-/

set_option autoImplicit false

namespace Risch.Roots

open CompPoly Risch.FF Risch.FF.FQ

section PolyOf
variable {R : Type*} [CommRing R]

theorem polyOf_nil : polyOf ([] : List R) = 0 := by simp [polyOf]

theorem polyOf_cons (a : R) (l : List R) :
    polyOf (a :: l) = Polynomial.C a + Polynomial.X * polyOf l := by
  ext i
  rw [coeff_polyOf, Polynomial.coeff_add, Polynomial.coeff_C]
  cases i with
  | zero => simp
  | succ i => rw [Polynomial.coeff_X_mul, coeff_polyOf]; simp

/-- The first nonzero entry of a list is the trailing coefficient of its polynomial. -/
theorem find_ne_zero_getD [IsDomain R] [DecidableEq R] (l : List R) :
    (l.find? fun s => decide (s ≠ 0)).getD 0 = (polyOf l).trailingCoeff := by
  induction l with
  | nil => simp [polyOf_nil]
  | cons a l ih =>
    rw [List.find?_cons, polyOf_cons]
    by_cases ha : a = 0
    · simp only [ha, ne_eq, not_true_eq_false, decide_false, map_zero, zero_add]
      rw [ih, Polynomial.trailingCoeff_mul, show (Polynomial.X : Polynomial R).trailingCoeff = 1 by
        rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_X, Polynomial.coeff_X_one], one_mul]
    · simp only [ne_eq, ha, not_false_eq_true, decide_true, Option.getD_some]
      have h0 : (Polynomial.C a + Polynomial.X * polyOf l).coeff 0 = a := by simp
      rw [Polynomial.trailingCoeff, (Polynomial.natTrailingDegree_eq_zero.2 (Or.inr (by rw [h0]; exact ha))),
        h0]

end PolyOf

section FQ
variable {k : ℕ}

/-- The leading coefficient of the cleared polynomial (`clearZ`'s last entry). -/
noncomputable def lcZ (ps : List (FQpair k)) : MvPolynomial (Fin (k + 1)) ℤ := (clearZ ps).getLastD 0

/-- Its first nonzero coefficient. -/
noncomputable def lowZ (ps : List (FQpair k)) : MvPolynomial (Fin (k + 1)) ℤ :=
  ((clearZ ps).find? fun s => decide (s ≠ 0)).getD 0

theorem lowZ_eq (ps : List (FQpair k)) : lowZ ps = (polyZ ps).trailingCoeff := by
  rw [polyZ, ← find_ne_zero_getD, lowZ]

theorem lcZ_eq (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) :
    lcZ ps = (polyZ ps).leadingCoeff := by
  have hlen : (clearZ ps).length = S.natDegree + 1 := by rw [length_clearZ, hps.1]
  rw [lcZ, Polynomial.leadingCoeff, natDegree_polyZ S ps hps, polyZ, coeff_polyOf,
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen, List.getD_eq_getElem?_getD]
  simp

/-- A root of `S` is a root of the cleared polynomial in the fraction field. -/
theorem aeval_polyZ (S : Poly (FQ k)) (ps : List (FQpair k)) (hps : repsOfSpec S ps) (ρ : FQ k)
    (hρ : (CPolynomial.toPoly S).eval ρ = 0) : Polynomial.aeval (toFracHom ρ) (polyZ ps) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, polyZ_map_frac S ps hps,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_hom, hρ,
    map_zero, mul_zero]

/-- **R-S8 (the degree bound).** For checked representatives `ps` of a nonzero `S` and a root `ρ`,
`lc·ρ` is a polynomial over `ℤ[c]` of total degree `≤ totdeg lc + totdeg P_j`. -/
theorem lcRoot_poly (ps : List (FQpair k)) (S : Poly (FQ k)) (hps : repsOfSpec S ps) (hS : S ≠ 0)
    (ρ : FQ k) (hρ : (CPolynomial.toPoly S).eval ρ = 0) :
    ∃ P : MvPolynomial (Fin (k + 1)) ℤ,
      algebraMap _ (FQpair.Fk k) P = toFracHom ρ * algebraMap _ (FQpair.Fk k) (lcZ ps) ∧
      P.totalDegree ≤ (lcZ ps).totalDegree + (lowZ ps).totalDegree := by
  set A := MvPolynomial (Fin (k + 1)) ℤ
  set r := toFracHom ρ
  by_cases hr : r = 0
  · exact ⟨0, by rw [hr, map_zero, zero_mul], by simp⟩
  set p := polyZ ps with hpdef
  have hp0 : p ≠ 0 := polyZ_ne_zero S ps hps hS
  have hroot : Polynomial.aeval r p = 0 := aeval_polyZ S ps hps ρ hρ
  -- divide out the trailing power of `z`
  set n := p.natTrailingDegree with hn
  obtain ⟨q, hq⟩ : Polynomial.X ^ n ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hp0 hq
  have hqroot : Polynomial.aeval r q = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at hroot
    exact (mul_eq_zero.1 hroot).resolve_left (pow_ne_zero _ hr)
  have hpq : p.coeff n = q.coeff 0 := by
    calc p.coeff n = (Polynomial.X ^ n * q).coeff (0 + n) := by rw [zero_add, ← hq]
      _ = q.coeff 0 := Polynomial.coeff_X_pow_mul q n 0
  have hq0c : q.coeff 0 = lowZ ps := by
    rw [lowZ_eq, ← hpdef, Polynomial.trailingCoeff, ← hpq]
  have hqlc : q.leadingCoeff = lcZ ps := by
    rw [lcZ_eq S ps hps, ← hpdef, hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow,
      one_mul]
  have hnum := num_dvd_of_is_root (A := A) hqroot
  have hden := den_dvd_of_is_root (A := A) hqroot
  rw [hq0c] at hnum
  rw [hqlc] at hden
  obtain ⟨c, hc⟩ := hden
  have hlc0 : lcZ ps ≠ 0 := by
    rw [lcZ_eq S ps hps, ← hpdef]; exact Polynomial.leadingCoeff_ne_zero.2 hp0
  have hlow0 : lowZ ps ≠ 0 := by
    rw [lowZ_eq, ← hpdef]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp0
  refine ⟨IsFractionRing.num A r * c, ?_, ?_⟩
  · have hr' := IsFractionRing.mk'_num_den' A r
    have hd : algebraMap A (FQpair.Fk k) (IsFractionRing.den A r : A) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den A r).2
    rw [hc]
    generalize IsFractionRing.num A r = N at hr' ⊢
    generalize (IsFractionRing.den A r : A) = D at hr' hd ⊢
    rw [← hr', map_mul, map_mul]
    field_simp
    change _ = _ * algebraMap A (FQpair.Fk k) N * algebraMap A (FQpair.Fk k) D
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [add_comm]
    refine Nat.add_le_add ?_ (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hnum hlow0)
    exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain ⟨_, (hc.trans (mul_comm _ _))⟩ hlc0

end FQ

end Risch.Roots
