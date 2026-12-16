import Risch.GC.C5c.RedS5c

/-!
# ADR 0065 C5c-3, S5 part (d): elements of `redIdeal` / `redIdealInf` from polynomials, and `redPlace ≥ 0`
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable (q : ℕ) [Fact q.Prime] {C : Curve ℚ} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis ℚ}
  {mc mci : MaxCert ℚ} {δ : List ℤ}
  [Fact (Irreducible (redCurve q C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar q)) (FF (redCurve q C))]

local notation "Cb" => redCurve q C

lemma factorsFin_nonneg {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D)) : 0 ≤ factorsFin D J := by
  classical
  intro P
  rcases P with w | w
  · rw [factorsFin_inl_apply]; exact Nat.cast_nonneg _
  · rw [factorsFin_inr]; exact le_rfl

lemma factorsInf_nonneg {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (K.OC D.atInf)) : 0 ≤ factorsInf D J := by
  classical
  intro P
  rcases P with w | w
  · rw [factorsInf_inl]; exact le_rfl
  · rw [factorsInf_inr_apply]; exact Nat.cast_nonneg _

lemma redPlace_nonneg (P : K.Place C) : 0 ≤ redPlace q C B Bi P := by
  rcases P with v | w
  · simp only [redPlace]
    split_ifs
    · rw [add_zero]; exact factorsFin_nonneg _
    · exact add_nonneg (factorsFin_nonneg _) (factorsInf_nonneg _)
  · exact factorsInf_nonneg _

/-- A polynomial in `x` vanishing at a finite place gives an element of `redIdeal` (up to a unit constant). -/
lemma redIdeal_mem_of_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (K.OC C)) {g : ℚ[X]} (hgI : IntP q g)
    (hvan : v.valuation (FF C) (algebraMap ℚ[X] (FF C) g) < 1) :
    ∃ y ∈ redIdeal q C B (.inl v), ∃ c : Kbar q, c ≠ 0 ∧
      (y : FF Cb) = algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C c * redK q g) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnC := n_pos_of_acceptF hA
  have hfI := KR.checkMaxAt_basis (by
    have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  let u : Fin C.n → ℚ[X] := fun i => if (i : ℕ) = 0 then g else 0
  have hu : ∀ i, IntP q (u i) := fun i => by
    simp only [u]; split_ifs
    · exact hgI
    · exact IntP_zero
  obtain ⟨M, hM, c, hc⟩ := exists_int_scale q u hu
  have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
  have hLF : LamF C B u = algebraMap ℚ[X] (FF C) g := by
    rw [LamF, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
      simp only [u, if_neg (fun h => hi (Fin.ext h)), map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [u, if_pos rfl, elemR_zero_of_accept hA, mul_one]
  have hLK : LamK C Cb (redBasis q B) u = algebraMap (Kbar q)[X] (FF Cb) (redK q g) := by
    rw [LamK_eq hn, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
      simp only [u, if_neg (fun h => hi (Fin.ext h)), redK_zero, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [u, if_pos rfl]
    rw [show (finCongr hn.symm ⟨0, hnC⟩) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, elemR_zero_of_accept hA', mul_one]
  have hQ : latQ C B c = (M : FF C) * algebraMap ℚ[X] (FF C) g := by
    rw [show latQ C B c = LamF C B (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) from rfl]
    simp only [hc]
    rw [LamF_smul, algebraMap_C_rat, Rat.cast_natCast, hLF]
  have hK : latK q C B c = algebraMap (Kbar q)[X] (FF Cb) (Polynomial.C (M : Kbar q) * redK q g) := by
    rw [latK_eq_LamK]
    simp only [hc]
    rw [LamK_C_mul hn _ (IntP_C_natCast q M) u hu, redK_C_natCast q M, hLK, map_mul]
  obtain ⟨y, hy⟩ : ∃ y : K.OC Cb, (y : FF Cb) = latK q C B c :=
    ⟨⟨latK q C B c, by rw [hK]; exact isIntegral_algebraMap⟩, rfl⟩
  refine ⟨y, Submodule.subset_span ⟨c, ?_, hy⟩, M, natCast_Kbar_ne q hM, by rw [hy, hK]⟩
  rw [hQ, Place.val_mul, place_val_natCast hM0, one_mul]
  exact hvan

/-- A polynomial in `t` vanishing at a place of the chart at infinity gives an element of `redIdealInf`. -/
lemma redIdealInf_mem_of_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedC q C B mc Bi mci δ = true)
    (Q : HeightOneSpectrum (K.OC C.atInf)) {g : ℚ[X]} (hgI : IntP q g)
    (hvan : Q.valuation (FF C.atInf) (algebraMap ℚ[X] (FF C.atInf) g) < 1) :
    ∃ y ∈ redIdealInf q C Bi (placeOf C Q), ∃ c : Kbar q, c ≠ 0 ∧
      (y : FF (Cb).atInf) = algebraMap (Kbar q)[X] (FF (Cb).atInf) (Polynomial.C c * redK q g) := by
  classical
  obtain ⟨mc', mci', hA', hm, hone, hIone, -⟩ := red_cert_inf q hg
  have hn := redCurve_n q C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hf := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  obtain ⟨o, ho, hoF, hoK⟩ := one_lattice hf hf' hnI hone hIone
  let u : Fin C.atInf.n → ℚ[X] := fun j => g * o j
  have hu : ∀ j, IntP q (u j) := fun j => hgI.mul (ho j)
  obtain ⟨M, hM, c, hc⟩ := exists_int_scale q u hu
  have hM0 : M ≠ 0 := fun h => hM (by rw [h, Nat.cast_zero])
  have hLF : LamF C.atInf Bi u = algebraMap ℚ[X] (FF C.atInf) g := by
    rw [LamF_smul, hoF, mul_one]
  have hLK : LamK C.atInf (Cb).atInf (redBasis q Bi) u = algebraMap (Kbar q)[X] (FF (Cb).atInf) (redK q g) := by
    rw [LamK_C_mul hnI _ hgI o ho, hoK, mul_one]
  have hQ : latQi C Bi c = (M : FF C.atInf) * algebraMap ℚ[X] (FF C.atInf) g := by
    rw [show latQi C Bi c = LamF C.atInf Bi (fun j => Polynomial.mapRingHom (Int.castRingHom ℚ) (c j)) from rfl]
    simp only [hc]
    rw [LamF_smul, algebraMap_C_rat, Rat.cast_natCast, hLF]
  have hK : latKi q C Bi c = algebraMap (Kbar q)[X] (FF (Cb).atInf) (Polynomial.C (M : Kbar q) * redK q g) := by
    rw [latKi_eq_LamK]
    simp only [hc]
    rw [LamK_C_mul hnI _ (IntP_C_natCast q M) u hu, redK_C_natCast q M, hLK, map_mul]
  obtain ⟨y, hy⟩ : ∃ y : K.OC (Cb).atInf, (y : FF (Cb).atInf) = latKi q C Bi c :=
    ⟨⟨latKi q C Bi c, by rw [hK]; exact isIntegral_algebraMap⟩, rfl⟩
  refine ⟨y, Submodule.subset_span ⟨c, ?_, hy⟩, M, natCast_Kbar_ne q hM, by rw [hy, hK]⟩
  rw [val_placeOf, RingEquiv.apply_symm_apply, hQ, map_mul]
  have hMv : Q.valuation (FF C.atInf) (M : FF C.atInf) = 1 := by
    rw [← map_natCast (algebraMap ℚ (FF C.atInf)) M]; exact val_const_eq_one Q (by exact_mod_cast hM0)
  rw [hMv, one_mul]
  exact hvan

end Risch.GC.C5c
