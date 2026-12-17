import Risch.GC.C5c.RedS5d
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedS5c

/-!
# ADR 0065 C5c-3, S5 part (d): elements of `redIdealK` / `redIdealInfK` from polynomials, and `redPlaceK ≥ 0`
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
  {mc mci : MaxCert K} {δ : List ℤ}
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

local notation "Cb" => redCurveK R C

lemma factorsFin_nonneg {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (Risch.GC.K.OC D)) : 0 ≤ factorsFin D J := by
  classical
  intro P
  rcases P with w | w
  · rw [factorsFin_inl_apply]; exact Nat.cast_nonneg _
  · rw [factorsFin_inr]; exact le_rfl

lemma factorsInf_nonneg {T : Type} [Field T] [DecidableEq T] {D : Curve T} [Fact (Irreducible D.toPolyK)]
    [Algebra.IsSeparable (RatFunc T) (FF D)] (J : Ideal (Risch.GC.K.OC D.atInf)) : 0 ≤ factorsInf D J := by
  classical
  intro P
  rcases P with w | w
  · rw [factorsInf_inl]; exact le_rfl
  · rw [factorsInf_inr_apply]; exact Nat.cast_nonneg _

lemma redPlace_nonneg (P : Risch.GC.K.Place C) : 0 ≤ redPlaceK R C B Bi P := by
  rcases P with v | w
  · simp only [redPlaceK]
    split_ifs
    · rw [add_zero]; exact factorsFin_nonneg _
    · exact add_nonneg (factorsFin_nonneg _) (factorsInf_nonneg _)
  · exact factorsInf_nonneg _

/-- A polynomial in `x` vanishing at a finite place gives an element of `redIdealK` (up to a unit constant). -/
lemma redIdeal_mem_of_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) {g : K[X]} (hgI : IntP hR g)
    (hvan : v.valuation (FF C) (algebraMap K[X] (FF C) g) < 1) :
    ∃ y ∈ redIdealK R C B (.inl v), ∃ c : Kbar R.p, c ≠ 0 ∧
      (y : FF Cb) = algebraMap (Kbar R.p)[X] (FF Cb) (Polynomial.C c * redK R g) := by
  classical
  obtain ⟨mc', mci', hA', -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnC := n_pos_of_acceptF hA
  have hfI := KR.checkMaxAt_basis (by
    have := accept_checkMax hA'; simp only [checkMax, Bool.and_eq_true] at this; exact this.1.1)
  let u : Fin C.n → K[X] := fun i => if (i : ℕ) = 0 then g else 0
  have hu : ∀ i, IntP hR (u i) := fun i => by
    simp only [u]; split_ifs
    · exact hgI
    · exact IntP_zero
  have hLF : LamF C B u = algebraMap K[X] (FF C) g := by
    rw [LamF, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
      simp only [u, if_neg (fun h => hi (Fin.ext h)), map_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [u, if_pos rfl, elemR_zero_of_accept hA, mul_one]
  have hLK : LamK C Cb (redBasisK R B) u = algebraMap (Kbar R.p)[X] (FF Cb) (redK R g) := by
    rw [LamK_eq hn, Finset.sum_eq_single ⟨0, hnC⟩ (fun i _ hi => by
      simp only [u, if_neg (fun h => hi (Fin.ext h)), redK_zero hR, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [u, if_pos rfl]
    rw [show (finCongr hn.symm ⟨0, hnC⟩) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, elemR_zero_of_accept hA', mul_one]
  obtain ⟨y, hy⟩ : ∃ y : Risch.GC.K.OC Cb, (y : FF Cb) = latKK R C B u :=
    ⟨⟨latKK R C B u, by rw [show latKK R C B u = LamK C Cb (redBasisK R B) u from rfl, hLK]; exact isIntegral_algebraMap⟩,
      rfl⟩
  refine ⟨y, Submodule.subset_span ⟨u, fun i k => (isInt_iff_ZS hR _).2 (hu i k), ?_, hy⟩, 1, one_ne_zero, ?_⟩
  · rw [show latQK C B u = LamF C B u from rfl, hLF]; exact hvan
  · rw [hy, show latKK R C B u = LamK C Cb (redBasisK R B) u from rfl, hLK, Polynomial.C_1, one_mul]

/-- A polynomial in `t` vanishing at a place of the chart at infinity gives an element of `redIdealInfK`. -/
lemma redIdealInf_mem_of_poly (hA : AC.checkAccept C B mc Bi mci δ = true) (hg : goodRedCK R C B mc Bi mci δ = true)
    (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf)) {g : K[X]} (hgI : IntP hR g)
    (hvan : Q.valuation (FF C.atInf) (algebraMap K[X] (FF C.atInf) g) < 1) :
    ∃ y ∈ redIdealInfK R C Bi (placeOf C Q), ∃ c : Kbar R.p, c ≠ 0 ∧
      (y : FF (Cb).atInf) = algebraMap (Kbar R.p)[X] (FF (Cb).atInf) (Polynomial.C c * redK R g) := by
  classical
  obtain ⟨mc', mci', hA', hm, hone, hIone, -⟩ := red_cert_inf hR hg
  have hn := redCurveK_n R C hg
  have hnI : (Cb).atInf.n = C.atInf.n := by rw [atInf_n, atInf_n, hn]
  have hf := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)
  have hf' := KR.checkMaxAt_basis (accept_checkMaxAt_inf hA')
  obtain ⟨o, ho, hoF, hoK⟩ := one_lattice hf hf' hnI hone hIone
  let u : Fin C.atInf.n → K[X] := fun j => g * o j
  have hu : ∀ j, IntP hR (u j) := fun j => hgI.mul (ho j)
  have hLF : LamF C.atInf Bi u = algebraMap K[X] (FF C.atInf) g := by
    rw [LamF_smul, hoF, mul_one]
  have hLK : LamK C.atInf (Cb).atInf (redBasisK R Bi) u = algebraMap (Kbar R.p)[X] (FF (Cb).atInf) (redK R g) := by
    rw [LamK_C_mul hnI _ hgI o ho, hoK, mul_one]
  obtain ⟨y, hy⟩ : ∃ y : Risch.GC.K.OC (Cb).atInf, (y : FF (Cb).atInf) = latKKi R C Bi u :=
    ⟨⟨latKKi R C Bi u, by
      rw [show latKKi R C Bi u = LamK C.atInf (Cb).atInf (redBasisK R Bi) u from rfl, hLK]; exact isIntegral_algebraMap⟩,
      rfl⟩
  refine ⟨y, Submodule.subset_span ⟨u, fun i k => (isInt_iff_ZS hR _).2 (hu i k), ?_, hy⟩, 1, one_ne_zero, ?_⟩
  · rw [val_placeOf, RingEquiv.apply_symm_apply, show latQKi C Bi u = LamF C.atInf Bi u from rfl, hLF]; exact hvan
  · rw [hy, show latKKi R C Bi u = LamK C.atInf (Cb).atInf (redBasisK R Bi) u from rfl, hLK, Polynomial.C_1, one_mul]

end Risch.GC.C5c.OverK
