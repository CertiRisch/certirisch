import Risch.GC.C5c.RedBasic
import Risch.GC.C6.C5c.RedInst
import Risch.GC.C6.C5c.SDVR

/-!
# ADR 0065 C6-7c: basic facts about the reduced curve and `redPlaceK` (C5c's `RedBasic` over `K`)

The sections `W0` and `Charts` of C5c's `RedBasic` are field-generic and are used from there. Here: `accept_red`,
`redPlaceK` by charts, `redCurveK_n`, `resKbar_eq` (the reduction is C6-7a's `rPoly` mapped to `𝔽̄_p`) and
`redIdeal_eq_top_of_mem`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open CompPoly Risch.GC Risch.GC.C6 Risch.GC.C5c Risch.GC.K IsDedekindDomain Polynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section Accept

variable (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}

/-- **`C̄` is accepted over `𝔽̄_p`**, with the mapped reductions of the certificate. -/
theorem accept_red (h : goodRedCK R C B mc Bi mci δ = true) :
    ∃ mc' mci' : MaxCert (Kbar R.p),
      AC.checkAccept (redCurveK R C) (redBasisK R B) mc' (redBasisK R Bi) mci' δ = true := by
  unfold goodRedCK at h
  rcases hC : redCK R C with _ | C' <;> rcases hB : redBK R B with _ | B' <;> rcases hmc : redMCK R mc with _ | mc' <;>
    rcases hBi : redBK R Bi with _ | Bi' <;> rcases hmci : redMCK R mci with _ | mci' <;>
    simp only [hC, hB, hmc, hBi, hmci, reduceCtorEq] at h
  refine ⟨CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mc', CM.mapMC (algebraMap (ZMod R.p) (Kbar R.p)) mci', ?_⟩
  simp only [redCurveK, redBasisK, hC, hB, hBi]
  rw [AC.checkAccept_map]
  exact h

lemma redCurveK_n (hg : goodRedCK R C B mc Bi mci δ = true) : (redCurveK R C).n = C.n := by
  unfold goodRedCK at hg
  rcases hC : redCK R C with _ | C'
  · simp [hC] at hg
  · simp only [redCurveK, hC, CM.mapC]
    simp only [redCK] at hC
    revert hC
    cases redLK R C.low <;> simp
    rintro rfl; rfl

end Accept

section Res

variable {R : DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

/-- `resKbar` is C6-7a's `rPoly` (at `RedData.ofPrime`) mapped to `𝔽̄_p`. -/
lemma resKbar_eq (r : K[X]) :
    resKbar R r = (rPoly (RedData.ofPrime R hR) r).map (algebraMap (ZMod R.p) (Kbar R.p)) := by
  simp only [resKbar, rPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  rfl

include hR in
lemma coeff_resKbar (r : K[X]) (k : ℕ) :
    (resKbar R r).coeff k = algebraMap (ZMod R.p) (Kbar R.p) (R.res (r.coeff k)) := by
  rw [resKbar_eq hR, Polynomial.coeff_map, coeff_rPoly]; rfl

end Res

variable (R : DegOnePrime K) [Fact R.p.Prime] (C : Curve K) [Fact (Irreducible C.toPolyK)] (B Bi : OrderBasis K)
  [Fact (Irreducible (redCurveK R C).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]

/-- A place at infinity has no affine factors. -/
theorem redPlace_inr_inl (w : Risch.GC.K.InfPlace C) (v : HeightOneSpectrum (Risch.GC.K.OC (redCurveK R C))) :
    redPlaceK R C B Bi (.inr w) (.inl v) = 0 :=
  factorsInf_inl _ v

/-- A finite place with `x ≠ 0` is read in both charts. -/
theorem redPlace_inl_of_not_mem (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hx : algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X ∉ v.asIdeal) :
    redPlaceK R C B Bi (.inl v) = factorsFin (redCurveK R C) (redIdealK R C B (.inl v)) +
      factorsInf (redCurveK R C) (redIdealInfK R C Bi (.inl v)) := by
  simp only [redPlaceK, if_neg hx]

/-- A finite place with `x = 0` is read in the affine chart only. -/
theorem redPlace_inl_of_mem (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hx : algebraMap (Polynomial K) (Risch.GC.K.OC C) Polynomial.X ∈ v.asIdeal) :
    redPlaceK R C B Bi (.inl v) = factorsFin (redCurveK R C) (redIdealK R C B (.inl v)) := by
  simp only [redPlaceK, if_pos hx, add_zero]

variable {R C B} {mc mci : MaxCert K} {δ : List ℤ} {σ : K →+* ℚ_[R.p]}

/-- **A finite place over `x = 1/p` has no affine factors**: `p·x − 1` is an `IntK` vector entry, vanishes at the
place, and reduces to `−1`. -/
theorem redIdeal_eq_top_of_mem (hR : R.Realizes σ) (hA : AC.checkAccept C B mc Bi mci δ = true)
    (hg : goodRedCK R C B mc Bi mci δ = true) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : algebraMap (Polynomial K) (Risch.GC.K.OC C) (Polynomial.C (R.p : K) * X - 1) ∈ v.asIdeal) :
    redIdealK R C B (.inl v) = ⊤ := by
  classical
  have hn := n_pos_of_acceptF hA
  have hnr : 0 < (redCurveK R C).n := by rw [redCurveK_n R C hg]; exact hn
  obtain ⟨mc', mci', hA'⟩ := accept_red R C hg
  let c : Fin C.n → Polynomial K := fun i => if (i : ℕ) = 0 then Polynomial.C (R.p : K) * X - 1 else 0
  have hl : Lift (RedData.ofPrime R hR) (Polynomial.C (R.p : K) * X - 1) (Polynomial.C (pS hR) * X - 1) := by
    simp only [Lift, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
    rfl
  have hφp : (RedData.ofPrime R hR).φ (pS hR) = 0 := by
    rw [show pS hR = (R.p : ZS hR) from Subtype.ext rfl, map_natCast, ZMod.natCast_self]
  have hres : resKbar R (Polynomial.C (R.p : K) * X - 1) = -1 := by
    rw [resKbar_eq hR, rPoly_of_lift _ hl]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, hφp,
      map_zero, zero_mul, zero_sub, Polynomial.map_neg]
  have hQ : latQK C B c = algebraMap (Polynomial K) (FF C) (Polynomial.C (R.p : K) * X - 1) := by
    rw [latQK, Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [c, if_pos rfl, elemR_zero_of_accept hA, mul_one]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [c, if_neg this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK : latKK R C B c = -1 := by
    rw [latKK, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]
      have h1 := elemR_zero_of_accept hA'
      simp only [c, if_pos rfl, hres, map_neg, map_one, neg_one_mul]
      rw [show (⟨0, hnr⟩ : Fin (redCurveK R C).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, h1]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have hr0 : resKbar R (0 : K[X]) = 0 := by
        rw [resKbar_eq hR, rPoly_of_lift _ (lift_zero _), Polynomial.map_zero, Polynomial.map_zero]
      simp only [c, if_neg this, hr0, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint : IntK R c := fun i k => by
    rw [isInt_iff_ZS hR]
    by_cases hi : (i : ℕ) = 0
    · simp only [c, if_pos hi]
      rw [hl, Polynomial.coeff_map]; exact ((Polynomial.C (pS hR) * X - 1 : (ZS hR)[X]).coeff k).2
    · simp only [c, if_neg hi, Polynomial.coeff_zero]; exact (ZS hR).zero_mem
  refine Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨c, hint, ?_, ?_⟩)
    (isUnit_one.neg (α := Risch.GC.K.OC (redCurveK R C)))
  · rw [hQ]
    change v.valuation (FF C) _ < 1
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (Risch.GC.K.OC C) (FF C)]
    exact (v.valuation_lt_one_iff_mem _).2 hv
  · rw [hK]; rfl

end Risch.GC.C5c.OverK
