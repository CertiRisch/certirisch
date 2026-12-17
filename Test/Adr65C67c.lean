import Risch.GC.C6.C5c.RedBasic
import Risch.NumField.ServiceNF
import Risch.NumField.Embed
import Risch.AlgC.M2.RB.Avg

/-!
# ADR 0065 C6-7c: the adversarial test for D-C67c-1 (§24.7), membership half (checkpoint c-1)

Over `K₂ = ℚ(√2)`, on `Cc: y² = x² + 2`, at any degree-one prime `R` realized by some `σ` and any finite place `v`
over `x = √2`: the vector `(x − √2, 0)` has `R`-integral coefficients (`IntK`; `√2` is integral because
`‖σ √2‖² = ‖2‖ ≤ 1`), vanishes at `v`, and its reduction is `x − ξ` with `ξ = R.res √2`. So `x − ξ` is one of
`redIdealK`'s generators at `v`.

This is the test that makes D-C67c-1 visible: the vector has coefficients in `K₂[x]`, not in `ℤ[x]`. A regression of
`redIdealK` to C5c's `ℤ[x]`-lattice makes this file fail to elaborate. The non-membership half (`x − ξ` is not in the
`ℤ[x]`-lattice's ideal) needs the reduction of places and comes at checkpoint c-3.
-/

open CompPoly Polynomial Risch.GC Risch.GC.K Risch.GC.C5c Risch.GC.C5c.OverK Risch.GC.C6 IsDedekindDomain

namespace Adr65C67c

open Risch.NumField

/-- `ℚ(√2) = ℚ[z]/(z² − 2)` (as in `Test/Adr65C67b.lean`). -/
def P₂ : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[-2, 0], 0⟩

lemma poly_P₂ : P₂.poly = X ^ 2 - Polynomial.C 2 := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, P₂]
  erw [Fin.sum_univ_two]
  simp
  ring

instance factP₂ : Fact (Irreducible P₂.poly) :=
  ⟨by rw [poly_P₂]; exact X_pow_sub_C_irreducible_of_prime Nat.prime_two Risch.AlgC.M2.rat_sq_ne_two⟩

abbrev K₂ := NF P₂

/-- `√2`. -/
abbrev s₂ : K₂ := NF.gen

lemma s₂_sq : s₂ ^ 2 = 2 := by
  apply (NF.equivAdjoinRoot P₂).injective
  rw [map_pow, equivAdjoinRoot_gen, map_ofNat]
  have e : AdjoinRoot.mk P₂.poly P₂.poly = AdjoinRoot.mk P₂.poly (X ^ 2 - Polynomial.C 2) := congrArg _ poly_P₂
  rw [AdjoinRoot.mk_self, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at e
  have e2 : AdjoinRoot.root P₂.poly ^ 2 = AdjoinRoot.of P₂.poly 2 := (sub_eq_zero.1 e.symm)
  rw [e2, map_ofNat]

/-- `y² = x² + 2`. -/
def Cc : Curve K₂ := ⟨2, [CPolynomial.C (-2) - CPolynomial.X ^ 2, 0]⟩

/-- `√2` is integral at every degree-one prime (`‖σ √2‖² = ‖2‖ ≤ 1`). -/
lemma s₂_mem (R : DegOnePrime K₂) [Fact R.p.Prime] {σ : K₂ →+* ℚ_[R.p]} (hR : R.Realizes σ) : s₂ ∈ ZS hR := by
  rw [mem_ZS]
  have h2 : ‖σ s₂‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, ← map_pow, s₂_sq, map_ofNat]
    exact_mod_cast Padic.norm_int_le_one (p := R.p) 2
  nlinarith [norm_nonneg (σ s₂)]

/-- The vector `(x − √2, 0)`. -/
noncomputable def cAdv : Fin Cc.n → K₂[X] := fun i => if (i : ℕ) = 0 then X - Polynomial.C s₂ else 0

lemma cAdv_intK (R : DegOnePrime K₂) [Fact R.p.Prime] {σ : K₂ →+* ℚ_[R.p]} (hR : R.Realizes σ) :
    IntK R cAdv := fun i k => by
  rw [isInt_iff_ZS hR]
  simp only [cAdv]
  by_cases hi : (i : ℕ) = 0
  · rw [if_pos hi, coeff_sub]
    refine (ZS hR).sub_mem ?_ ?_
    · rw [coeff_X]; split_ifs
      · exact (ZS hR).one_mem
      · exact (ZS hR).zero_mem
    · rw [coeff_C]; split_ifs
      · exact s₂_mem R hR
      · exact (ZS hR).zero_mem
  · rw [if_neg hi, coeff_zero]; exact (ZS hR).zero_mem

/-- **The adversarial test, membership half.** At a finite place over `x = √2`, the `IntK` vector `(x − √2, 0)`
satisfies `redIdealK`'s spanning condition, and its reduction is `x − ξ`, `ξ = R.res √2`. -/
theorem adv_mem (R : DegOnePrime K₂) [Fact R.p.Prime] {σ : K₂ →+* ℚ_[R.p]} (hR : R.Realizes σ)
    [Fact (Irreducible Cc.toPolyK)] {B Bi : OrderBasis K₂} {mc mci : MaxCert K₂} {δ : List ℤ}
    [Fact (Irreducible (redCurveK R Cc).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R Cc))]
    (hA : AC.checkAccept Cc B mc Bi mci δ = true) (hg : Risch.GC.C6.goodRedCK R Cc B mc Bi mci δ = true)
    (v : HeightOneSpectrum (OC Cc)) (hv : algebraMap K₂[X] (OC Cc) (X - Polynomial.C s₂) ∈ v.asIdeal) :
    IntK R cAdv ∧ Place.val Cc (.inl v) (latQK Cc B cAdv) < 1 ∧
      latKK R Cc B cAdv = algebraMap (Kbar R.p)[X] (FF (redCurveK R Cc))
        (X - Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res s₂))) := by
  classical
  have hn := n_pos_of_acceptF hA
  have hnr : 0 < (redCurveK R Cc).n := by rw [redCurveK_n R Cc hg]; exact hn
  obtain ⟨mc', mci', hA'⟩ := accept_red R Cc hg
  refine ⟨cAdv_intK R hR, ?_, ?_⟩
  · have hQ : latQK Cc B cAdv = algebraMap K₂[X] (FF Cc) (X - Polynomial.C s₂) := by
      rw [latQK, Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [cAdv, Fin.val_mk, ↓reduceIte, elemR_zero_of_accept hA, mul_one]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp only [cAdv, if_neg this, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ]
    change v.valuation (FF Cc) _ < 1
    rw [IsScalarTower.algebraMap_apply K₂[X] (OC Cc) (FF Cc)]
    exact (v.valuation_lt_one_iff_mem _).2 hv
  · have hl : Lift (Risch.GC.C6.RedData.ofPrime R hR) (X - Polynomial.C s₂) (X - Polynomial.C ⟨s₂, s₂_mem R hR⟩) := by
      simp only [Lift, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have hres : resKbar R (X - Polynomial.C s₂) =
        X - Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res s₂)) := by
      rw [resKbar_eq hR, rPoly_of_lift _ hl, res_eq_σS hR ⟨s₂, s₂_mem R hR⟩]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [latKK, Finset.sum_eq_single ⟨0, hn⟩]
    · rw [dif_pos hnr]
      simp only [cAdv, Fin.val_mk, ↓reduceIte, hres]
      rw [show (⟨0, hnr⟩ : Fin (redCurveK R Cc).n) = ⟨0, n_pos_of_acceptF hA'⟩ from rfl, elemR_zero_of_accept hA',
        mul_one]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      have h0 : resKbar R (0 : K₂[X]) = 0 := by
        ext k; rw [coeff_resKbar hR, coeff_zero, coeff_zero, res_eq_σS hR ⟨0, (ZS hR).zero_mem⟩,
          show (⟨0, (ZS hR).zero_mem⟩ : ZS hR) = 0 from rfl, map_zero, map_zero]
      simp only [cAdv, if_neg this, h0, map_zero, zero_mul, dite_eq_ite, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Hence `x − ξ` is in `redIdealK`** at the place, whenever it is integral over `K̄[x]` (it is: a polynomial). -/
theorem adv_mem_ideal (R : DegOnePrime K₂) [Fact R.p.Prime] {σ : K₂ →+* ℚ_[R.p]} (hR : R.Realizes σ)
    [Fact (Irreducible Cc.toPolyK)] {B Bi : OrderBasis K₂} {mc mci : MaxCert K₂} {δ : List ℤ}
    [Fact (Irreducible (redCurveK R Cc).toPolyK)] [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R Cc))]
    (hA : AC.checkAccept Cc B mc Bi mci δ = true) (hg : Risch.GC.C6.goodRedCK R Cc B mc Bi mci δ = true)
    (v : HeightOneSpectrum (OC Cc)) (hv : algebraMap K₂[X] (OC Cc) (X - Polynomial.C s₂) ∈ v.asIdeal) :
    algebraMap (Kbar R.p)[X] (OC (redCurveK R Cc))
      (X - Polynomial.C (algebraMap (ZMod R.p) (Kbar R.p) (R.res s₂))) ∈ redIdealK R Cc B (.inl v) := by
  obtain ⟨hint, hval, hK⟩ := adv_mem R hR hA hg v hv
  refine Submodule.subset_span ⟨cAdv, hint, hval, ?_⟩
  rw [hK]; rfl

end Adr65C67c
