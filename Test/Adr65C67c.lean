import Risch.GC.C6.C5c.RedBasic
import Risch.GC.C6.C5c.RedS9a
import Risch.NumField.ServiceNF
import Risch.NumField.Embed
import Risch.AlgC.M2.RB.Avg

/-!
# ADR 0065 C6-7c: the adversarial test for D-C67c-1 (§24.7), membership half (checkpoint c-1)

Over `K₂ = ℚ(√2)`, on `Cc: y² = x² + 2`, at any degree-one prime `R` realized by some `σ` and any finite place `v`
over `x = √2`: the vector `(x − √2, 0)` has `R`-integral coefficients (`IntK`; `√2` is integral because
`‖σ √2‖² = ‖2‖ ≤ 1`), vanishes at `v`, and its reduction is `x − ξ` with `ξ = R.res √2`. So `x − ξ` is one of
`redIdealK`'s generators at `v`.

The vector has coefficients in `K₂[x]`, not in `ℤ[x]`: a regression of `redIdealK` to C5c's `ℤ[x]`-lattice makes this
file fail to elaborate.

**What the non-membership half below shows, exactly.** On the generators `(f, 0)` of the `ℤ[x]`-lattice's ideal, for
every accepted basis `B`: each reduces to a multiple of the norm `(x − ξ)(x + ξ)`, which vanishes at `−ξ`, where
`x − ξ` does not. It does **not** show that `x − ξ` lies outside that ideal as a whole. That needs a fixed rational
basis and a place of the reduced curve at `(−ξ, 2)` in characteristic `p` (known debt 54).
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

/-! ## The non-membership half (checkpoint c-3): the norm reading against the place reading

The `ℤ[x]`-lattice (C5c-D4 copied to `K₂`) can only produce, among the generators `(f, 0)` (a polynomial in `x`
times `w₀ = 1`), polynomials `f ∈ ℤ[x]` vanishing at `x = √2`. Every such `f` is a multiple of `x² − 2`, the **norm**
of `x − √2` (`intPoly_vanish_dvd`); its reduction vanishes at `x = −ξ` as well as at `x = ξ` (`adv_norm_reading`).
The concrete vector `(x² − 2, 0)` reduces to `(x − ξ)(x + ξ)` (`adv_norm_vector`). The **place** reading (`redIdealK`,
D-C67c-1) contains `x − ξ` (`adv_mem_ideal`), which does not vanish at `−ξ` for `p ≠ 2` (`adv_place_reading`).

For an arbitrary accepted basis `B` this is stated on the generators `(f, 0)`; the full non-membership of `x − ξ` in
the `ℤ[x]`-lattice's ideal needs `B` to be defined over `ℚ` (true of the producer's certificate for `Cc`, but proving
it would compute the producer in the kernel). -/

lemma s₂_ne_rat (r : ℚ) : s₂ ≠ (r : K₂) := by
  intro h
  have h2 : ((r ^ 2 : ℚ) : K₂) = 2 := by rw [Rat.cast_pow, ← h, s₂_sq]
  have : r ^ 2 = 2 := by exact_mod_cast h2
  exact Risch.AlgC.M2.rat_sq_ne_two r this

/-- **Integer polynomials vanishing at `√2` are multiples of `x² − 2`.** -/
lemma intPoly_vanish_dvd (f : Polynomial ℤ) (hf : (f.map (Int.castRingHom K₂)).eval s₂ = 0) :
    ∃ g : Polynomial ℤ, f = (X ^ 2 - Polynomial.C 2) * g := by
  have hm : (X ^ 2 - Polynomial.C (2 : ℤ)).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (2 : ℤ) (by norm_num : (2 : ℕ) ≠ 0)
  have hdeg : (X ^ 2 - Polynomial.C (2 : ℤ)).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  set r := f %ₘ (X ^ 2 - Polynomial.C 2)
  have hdiv : r + (X ^ 2 - Polynomial.C 2) * (f /ₘ (X ^ 2 - Polynomial.C 2)) = f :=
    Polynomial.modByMonic_add_div f _
  have hrd : r.natDegree < 2 := by
    have hne1 : (X ^ 2 - Polynomial.C (2 : ℤ)) ≠ 1 := fun h => by
      have := congrArg Polynomial.natDegree h; rw [hdeg, Polynomial.natDegree_one] at this; omega
    have := Polynomial.natDegree_modByMonic_lt f hm hne1
    rwa [hdeg] at this
  have hr : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp [Polynomial.coeff_C]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp only [zero_add]; norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hev : ((r.coeff 0 : ℤ) : K₂) + ((r.coeff 1 : ℤ) : K₂) * s₂ = 0 := by
    have h1 := hf
    rw [← hdiv, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul] at h1
    have h2 : ((X ^ 2 - Polynomial.C (2 : ℤ)).map (Int.castRingHom K₂)).eval s₂ = 0 := by
      simp [s₂_sq]
    rw [h2, zero_mul, add_zero, hr] at h1
    simpa using h1
  have hb : r.coeff 1 = 0 := by
    by_contra hb
    apply s₂_ne_rat (-(r.coeff 0 : ℚ) / (r.coeff 1 : ℚ))
    have hb' : ((r.coeff 1 : ℤ) : K₂) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linear_combination hev
  have ha : r.coeff 0 = 0 := by
    rw [hb, Int.cast_zero, zero_mul, add_zero] at hev; exact_mod_cast hev
  refine ⟨f /ₘ (X ^ 2 - Polynomial.C 2), ?_⟩
  conv_lhs => rw [← hdiv]
  rw [hr, ha, hb]; simp

variable (R : DegOnePrime K₂) [Fact R.p.Prime] {σ : K₂ →+* ℚ_[R.p]} (hR : R.Realizes σ)

/-- `ξ = R.res √2`, in `𝔽̄_p`. -/
noncomputable abbrev ξ : Kbar R.p := algebraMap (ZMod R.p) (Kbar R.p) (R.res s₂)

include hR in
lemma ξ_sq : (ξ R) ^ 2 = 2 := by
  have h := res_mul_of_mem hR (s₂_mem R hR) (s₂_mem R hR)
  rw [← sq, s₂_sq, show (2 : K₂) = ((2 : ℕ) : K₂) by norm_num, res_eq_σS hR ⟨_, natCast_mem _ 2⟩,
    show (⟨((2 : ℕ) : K₂), natCast_mem _ 2⟩ : ZS hR) = ((2 : ℕ) : ZS hR) from Subtype.ext rfl, map_natCast] at h
  rw [ξ, ← map_pow, sq, ← h, map_natCast]; norm_num

include hR in
/-- **The norm reading.** For every `f ∈ ℤ[x]` vanishing at `√2` (a generator `(f, 0)` of the `ℤ[x]`-lattice's ideal at
`P`), the reduction vanishes at `x = −ξ`. -/
theorem adv_norm_reading (f : Polynomial ℤ) (hf : (f.map (Int.castRingHom K₂)).eval s₂ = 0) :
    (f.map (Int.castRingHom (Kbar R.p))).eval (-ξ R) = 0 := by
  obtain ⟨g, rfl⟩ := intPoly_vanish_dvd f hf
  rw [Polynomial.map_mul, Polynomial.eval_mul]
  simp [ξ_sq R hR]

include hR in
/-- **The concrete vector.** `(x² − 2, 0)` is in the `ℤ[x]`-lattice, vanishes at `x = √2`, and reduces to
`(x − ξ)(x + ξ)`: the norm of `x − √2`. -/
theorem adv_norm_vector :
    ((X ^ 2 - Polynomial.C (2 : ℤ)).map (Int.castRingHom K₂)).eval s₂ = 0 ∧
      (X ^ 2 - Polynomial.C (2 : ℤ)).map (Int.castRingHom (Kbar R.p)) =
        (X - Polynomial.C (ξ R)) * (X + Polynomial.C (ξ R)) := by
  refine ⟨by simp [s₂_sq], ?_⟩
  rw [show (X - Polynomial.C (ξ R)) * (X + Polynomial.C (ξ R)) = X ^ 2 - Polynomial.C ((ξ R) ^ 2) by
    rw [Polynomial.C_pow]; ring, ξ_sq R hR]
  simp
  exact (map_ofNat Polynomial.C 2).symm

include hR in
/-- **The place reading.** `x − ξ`, which `redIdealK` contains at `P` (`adv_mem_ideal`), does not vanish at `−ξ` when
`p ≠ 2`. So no generator `(f, 0)` of the `ℤ[x]`-reading reduces to it. -/
theorem adv_place_reading (hp2 : R.p ≠ 2) : (X - Polynomial.C (ξ R)).eval (-ξ R) ≠ 0 := by
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  intro h
  have h2 : (2 : Kbar R.p) * ξ R = 0 := by linear_combination -h
  have h2K : (2 : Kbar R.p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod R.p) = 0 :=
      (algebraMap (ZMod R.p) (Kbar R.p)).injective (by rw [map_natCast, map_zero]; exact_mod_cast h0)
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have hξ : ξ R ≠ 0 := fun h0 => h2K (by rw [← ξ_sq R hR, h0]; ring)
  exact hξ ((mul_eq_zero.1 h2).resolve_left h2K)

end Adr65C67c
