import Risch.AlgC.M4.TopDefs
import Risch.G5.K.RedDS2
import Risch.G5.K.RedOverPl2
import Risch.G5.K.RedBridge
import Risch.G5.K.ServiceQ
import Risch.AlgC.M4.BranchA

/-! Sanity tests for `ClassPShape` on actual curves and for Lemma 8's coordinate norms (`charpolyAt`, `normCoord`) on
a hand-computed example: on `y² = x` over `ℚ`, with `A = (1, 1)`, `B = (1, −1)` and `E = 2A + B`,
`u_x = (T − 1)³` and `u_y = (T − 1)²(T + 1)` (so `x`'s norm alone does not separate `A` from `B`: H7 reads both). -/

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly IsDedekindDomain Risch.AlgC.M4

namespace Adr62NormTests

/-! ### `ClassPShape` -/

/-- `y³ + x³ + 1`: class P's shape. -/
def fermatC : Curve := ⟨3, [pX ^ 3 + pC 1, 0, 0]⟩
/-- `y³ + x⁴`: total degree 4 > 3. -/
def quarticC : Curve := ⟨3, [pX ^ 4, 0, 0]⟩

theorem toPoly_fermatC : fermatC.toPoly = X ^ 3 + C (X ^ 3 + 1) := by
  simp [Curve.toPoly, fermatC, Finset.sum_range_succ, pX, pC, CPolynomial.toPoly_add, CPolynomial.toPoly_pow,
    CPolynomial.X_toPoly, CPolynomial.C_toPoly, CPolynomial.toPoly_zero]

theorem toPoly_quarticC : quarticC.toPoly = X ^ 3 + C (X ^ 4) := by
  simp [Curve.toPoly, quarticC, Finset.sum_range_succ, pX, CPolynomial.toPoly_pow, CPolynomial.X_toPoly,
    CPolynomial.toPoly_zero]

theorem classPShape_fermatC : ClassPShape fermatC := by
  refine ⟨le_refl _, rfl, fun i j h => ?_⟩
  rw [toPoly_fermatC] at h
  change i + j ≤ 3
  simp only [coeff_add, coeff_X_pow, coeff_C, coeff_one] at h
  split_ifs at h <;> simp_all [coeff_X_pow, coeff_one] <;> split_ifs at h <;> simp_all <;> omega

theorem not_classPShape_quarticC : ¬ ClassPShape quarticC := by
  rintro ⟨-, -, h⟩
  have := h 0 4 (by
    rw [toPoly_quarticC, coeff_add, coeff_X_pow, coeff_C_zero, if_neg (by norm_num), zero_add, coeff_X_pow]
    simp)
  change 0 + 4 ≤ 3 at this
  omega

/-! ### Residue fields of degree 1 (stated for a general `K`, so the instances are `charpolyAt`'s) -/

section Gen

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K) [Fact (Irreducible D.toPolyK)]
  (v : HeightOneSpectrum (Risch.GC.K.OC D))

theorem quot_eq_gen (a : Risch.GC.K.OC D) (c : K) (h : a - algebraMap K[X] (Risch.GC.K.OC D) (C c) ∈ v.asIdeal) :
    Ideal.Quotient.mk v.asIdeal a = algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal) c := by
  have e : algebraMap K (Risch.GC.K.OC D) c = algebraMap K[X] (Risch.GC.K.OC D) (C c) := by
    refine Subtype.ext ?_
    show algebraMap K (FF D) c = algebraMap K[X] (FF D) (C c)
    first
      | rfl
      | exact IsScalarTower.algebraMap_apply K K[X] (FF D) c
      | (show AdjoinRoot.of _ (algebraMap K (RatFunc K) c) = AdjoinRoot.of _ (algebraMap K[X] (RatFunc K) (C c))
         rw [RatFunc.algebraMap_C])
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, e]
  exact h

theorem finrank_gen (hs : ∀ a : Risch.GC.K.OC D, ∃ c : K, a - algebraMap K[X] (Risch.GC.K.OC D) (C c) ∈ v.asIdeal) :
    Module.finrank K (Risch.GC.K.OC D ⧸ v.asIdeal) = 1 := by
  haveI : v.asIdeal.IsPrime := v.isPrime
  have hsurj : Function.Surjective (Algebra.ofId K (Risch.GC.K.OC D ⧸ v.asIdeal)) := by
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := hs a
    exact ⟨c, (quot_eq_gen D v a c hc).symm⟩
  have e := AlgEquiv.ofBijective _ ⟨(Algebra.ofId K _).toRingHom.injective, hsurj⟩
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem charpoly_gen (hs : ∀ a : Risch.GC.K.OC D, ∃ c : K, a - algebraMap K[X] (Risch.GC.K.OC D) (C c) ∈ v.asIdeal)
    (a : Risch.GC.K.OC D) (c : K) (h : a - algebraMap K[X] (Risch.GC.K.OC D) (C c) ∈ v.asIdeal) :
    charpolyAt D v a = X - C c := by
  haveI : v.asIdeal.IsPrime := v.isPrime
  rw [charpolyAt, quot_eq_gen D v a c h, minpoly.eq_X_sub_C, finrank_gen D v hs, natDegree_X_sub_C,
    Nat.div_self one_pos, pow_one]

end Gen

/-! ### Coordinate norms on `y² = x` -/

def Cq : Curve := ⟨2, [-pX, 0]⟩

theorem toPoly_Cq : Cq.toPoly = X ^ 2 - C X := by
  simp [Curve.toPoly, Cq, Finset.sum_range_succ, pX, CPolynomial.toPoly_neg, CPolynomial.X_toPoly,
    CPolynomial.toPoly_zero, sub_eq_add_neg]

theorem irreducible_Cq : Irreducible Cq.toPolyK := by
  have hprim : (X ^ 2 - C X : ℚ[X][X]).IsPrimitive := (monic_X_pow_sub_C _ (by norm_num)).isPrimitive
  rw [Curve.toPolyK, toPoly_Cq, ← hprim.irreducible_iff_irreducible_map_fraction_map]
  have hdeg : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {X}) ⟨?_, fun {n} hn => ?_, ?_⟩
    ((Ideal.span_singleton_prime X_ne_zero).2 prime_X) hprim (by rw [hdeg]; norm_num)
  · rw [(monic_X_pow_sub_C _ (by norm_num)).leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => by simpa using natDegree_le_of_dvd h one_ne_zero
  · rw [hdeg] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [coeff_X_pow, coeff_C]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C_zero,
      if_neg (by norm_num), zero_sub, dvd_neg]
    intro h
    have := natDegree_le_of_dvd h X_ne_zero
    simp at this

instance : Fact (Irreducible Cq.toPolyK) := ⟨irreducible_Cq⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem hf : Risch.GC.K.superF Cq = some pX := by decide +kernel
def gw : GoodWK ℚ := ⟨0, 1⟩
theorem hgw : gw.s * pX + gw.t * CPolynomial.derivative pX = 1 := by decide +kernel

noncomputable abbrev σ : ℚ →+* PadicAlgCl 5 := algebraMap ℚ (PadicAlgCl 5)

theorem hon (y0 : ℚ) (hy : y0 ^ 2 = 1) :
    σ y0 ^ Cq.n = (toKKσ σ (CPolynomial.toPoly pX)).eval (σ 1) := by
  have h : (y0 - 1) * (y0 + 1) = 0 := by ring_nf; linarith
  simp [toKKσ, pX, CPolynomial.X_toPoly, Cq]
  rcases mul_eq_zero.1 h with h | h
  · left; rw [sub_eq_zero.1 h]; simp
  · right; rw [eq_neg_of_add_eq_zero_left h]; simp

theorem evK_id (b : Fin Cq.n → ℚ[X]) (x y : ℚ) : evKσ σ b (σ x) (σ y) = σ (evKσ (RingHom.id ℚ) b x y) := by
  simp only [evKσ, map_sum, map_mul, map_pow, Polynomial.hom_eval₂, RingHom.comp_id]

theorem mem_polyB (y0 : ℚ) (hy : y0 ^ 2 = 1) (c : ℚ[X]) :
    algebraMap ℚ[X] (Risch.GC.K.OC Cq) c ∈ evIdealσ Cq hf gw hgw σ (σ 1) (σ y0) (hon y0 hy) ↔ c.eval 1 = 0 := by
  rw [mem_evIdealσ, coOC_polyK, evKσ_polyB σ (by decide)]
  simp [toKKσ, eval_map, Polynomial.hom_eval₂]

/-- The place of `(1, y0)`. -/
noncomputable def vAt (y0 : ℚ) (hy : y0 ^ 2 = 1) : HeightOneSpectrum (Risch.GC.K.OC Cq) :=
  ⟨evIdealσ Cq hf gw hgw σ (σ 1) (σ y0) (hon y0 hy), evIdeal_isPrimeσ Cq hf gw hgw σ _ _ _, by
    intro hbot
    have hu := (mem_polyB y0 hy (X - C 1)).2 (by simp)
    rw [hbot, Ideal.mem_bot] at hu
    exact X_sub_C_ne_zero (1 : ℚ) ((Risch.GC.K.algebraMap_OC_injective Cq) (hu.trans (map_zero _).symm))⟩

theorem sub_const_mem (y0 : ℚ) (hy : y0 ^ 2 = 1) (a : Risch.GC.K.OC Cq) :
    a - algebraMap ℚ[X] (Risch.GC.K.OC Cq) (C (evKσ (RingHom.id ℚ) (coOCK Cq hf gw hgw a) 1 y0)) ∈ (vAt y0 hy).asIdeal := by
  show _ ∈ evIdealσ Cq hf gw hgw σ (σ 1) (σ y0) (hon y0 hy)
  rw [mem_evIdealσ, inR_uniqueK Cq hf (coOC_specK Cq hf gw hgw _)
    (by rw [Subalgebra.coe_sub]; exact inR_subK Cq (coOC_specK Cq hf gw hgw a) (inR_polyBK Cq _)),
    evK_subσ, evKσ_polyB σ (by decide), evK_id]
  simp [toKKσ]

theorem charpoly_of_mem (y0 : ℚ) (hy : y0 ^ 2 = 1) (a : Risch.GC.K.OC Cq) (c : ℚ)
    (h : a - algebraMap ℚ[X] (Risch.GC.K.OC Cq) (C c) ∈ (vAt y0 hy).asIdeal) :
    charpolyAt Cq (vAt y0 hy) a = X - C c :=
  charpoly_gen Cq (vAt y0 hy) (fun a => ⟨_, sub_const_mem y0 hy a⟩) a c h

theorem x_mem (y0 : ℚ) (hy : y0 ^ 2 = 1) :
    xOC Cq - algebraMap ℚ[X] (Risch.GC.K.OC Cq) (C 1) ∈ (vAt y0 hy).asIdeal := by
  rw [xOC, ← map_sub]; exact (mem_polyB y0 hy _).2 (by simp)

theorem y_mem (y0 : ℚ) (hy : y0 ^ 2 = 1) :
    Risch.GC.K.yOC Cq - algebraMap ℚ[X] (Risch.GC.K.OC Cq) (C y0) ∈ (vAt y0 hy).asIdeal := by
  show _ ∈ evIdealσ Cq hf gw hgw σ (σ 1) (σ y0) (hon y0 hy)
  rw [mem_evIdealσ, inR_uniqueK Cq hf (coOC_specK Cq hf gw hgw _)
    (by rw [Subalgebra.coe_sub]; exact inR_subK Cq (inR_yK Cq (by decide)) (inR_polyBK Cq _)),
    evK_subσ, evK_yBσ σ (by decide), evKσ_polyB σ (by decide)]
  simp [toKKσ]

noncomputable abbrev vA := vAt 1 (by norm_num)
noncomputable abbrev vB := vAt (-1) (by norm_num)

theorem vA_ne_vB : vA ≠ vB := by
  intro h
  have h1 := y_mem 1 (by norm_num)
  have h2 := y_mem (-1) (by norm_num)
  rw [← show vA = vAt 1 (by norm_num) from rfl, h] at h1
  have h3 := (vB).asIdeal.sub_mem h2 h1
  rw [sub_sub_sub_cancel_left, ← map_sub, ← C_sub] at h3
  have := (mem_polyB (-1) (by norm_num) _).1 h3
  norm_num at this

/-- `E = 2A + B`. -/
noncomputable def E : Risch.GC.K.Divisor Cq := 2 • Finsupp.single (Sum.inl vA) 1 + Finsupp.single (Sum.inl vB) 1

open Classical in
theorem preimage_E : E.support.preimage Sum.inl Sum.inl_injective.injOn = {vA, vB} := by
  ext v
  simp only [Finset.mem_preimage, Finsupp.mem_support_iff, E, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, Sum.inl.injEq, Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : vA = v
  · subst ha; simp [vA_ne_vB, Ne.symm vA_ne_vB]
  · by_cases hb : vB = v
    · subst hb; simp [ha, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha, Ne.symm hb]

theorem E_vA : E (Sum.inl vA) = 2 := by
  simp [E, Finsupp.single_apply, vA_ne_vB]

theorem E_vB : E (Sum.inl vB) = 1 := by
  simp [E, Finsupp.single_apply, Ne.symm vA_ne_vB]

open Classical in
/-- **`u_x = (T − 1)³`.** -/
theorem normCoord_x : normCoord Cq E (xOC Cq) = (X - C 1) ^ 3 := by
  rw [normCoord, preimage_E, Finset.prod_pair vA_ne_vB, E_vA, E_vB,
    charpoly_of_mem 1 (by norm_num) _ 1 (x_mem 1 (by norm_num)),
    charpoly_of_mem (-1) (by norm_num) _ 1 (x_mem (-1) (by norm_num))]
  norm_num; ring

open Classical in
/-- **`u_y = (T − 1)²(T + 1)`.** -/
theorem normCoord_y : normCoord Cq E (Risch.GC.K.yOC Cq) = (X - C 1) ^ 2 * (X - C (-1)) := by
  rw [normCoord, preimage_E, Finset.prod_pair vA_ne_vB, E_vA, E_vB,
    charpoly_of_mem 1 (by norm_num) _ 1 (y_mem 1 (by norm_num)),
    charpoly_of_mem (-1) (by norm_num) _ (-1) (y_mem (-1) (by norm_num))]
  norm_num

/-- Negative: `u_x` is not `(T − 1)²(T + 1)` (a norm that dropped `A`'s multiplicity, or read `y`, would be). -/
theorem normCoord_x_ne : normCoord Cq E (xOC Cq) ≠ (X - C 1) ^ 2 * (X - C (-1)) := by
  rw [normCoord_x]
  intro h
  have := congrArg (eval (-1)) h
  norm_num at this

/-! ### More tests (the review of §2.17, G2) -/

theorem not_classPShape_n2 : ¬ ClassPShape (⟨2, [pX, 0]⟩ : Curve) := fun h => by
  have := h.1; change 3 ≤ 2 at this; omega

/-- `normCoord` of the zero divisor is `1`. -/
theorem normCoord_zero (c : Risch.GC.K.OC Cq) : normCoord Cq 0 c = 1 := by
  simp [normCoord]

open Classical in
/-- `normCoord (d·A) x = (T − 1)ᵈ`. -/
theorem normCoord_dA (d : ℕ) :
    normCoord Cq (d • Finsupp.single (Sum.inl vA) 1) (xOC Cq) = (X - C 1) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [normCoord]
  have hpre : (d • Finsupp.single (Sum.inl vA) 1 : Risch.GC.K.Divisor Cq).support.preimage Sum.inl
      Sum.inl_injective.injOn = {vA} := by
    ext v
    simp only [Finset.mem_preimage, Finsupp.mem_support_iff, Finsupp.smul_apply, Finsupp.single_apply,
      Sum.inl.injEq, Finset.mem_singleton]
    by_cases h : vA = v
    · subst h; simp; omega
    · simp [h, Ne.symm h]
  rw [normCoord, hpre, Finset.prod_singleton, charpoly_of_mem 1 (by norm_num) _ 1 (x_mem 1 (by norm_num))]
  simp

/-- A degree-one prime of `ℚ` at `5` (the library's `Risch.K0.G5C.Rp 5`, by definition). -/
def R5 : Risch.GC.K.DegOnePrime ℚ := ⟨5, fun a => a.den % 5 != 0, Risch.GC.K.ratRes 5⟩

theorem coeff_resPoly (u : ℚ[X]) (i : ℕ) : (resPoly R5 u).coeff i = R5.res (u.coeff i) := by
  classical
  simp only [resPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]; simp [R5, Risch.GC.K.ratRes]; rfl

theorem coeff_sq (r : ℤ) (i : ℕ) :
    ((X + C (r : ℚ)) ^ 2).coeff i = (((r ^ (2 - i) * (Nat.choose 2 i : ℤ) : ℤ)) : ℚ) := by
  rw [coeff_X_add_C_pow]; push_cast; ring

theorem res_int (z : ℤ) : R5.res (z : ℚ) = (z : ZMod 5) := by
  simp [R5, Risch.GC.K.ratRes]

/-- **`CheckI` accepts** `(T − 1)²` at `a = 1`, `d = 2`. -/
theorem checkI_accept : CheckI R5 ((X + C ((-1 : ℤ) : ℚ)) ^ 2) 1 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [coeff_sq]; simp only [R5, Rat.den_intCast]; decide
  · ext i
    rw [coeff_resPoly, coeff_sq, res_int, show R5.res 1 = 1 by simp [R5, Risch.GC.K.ratRes]; rfl, sub_eq_add_neg,
      ← map_neg C, coeff_X_add_C_pow]
    push_cast
    rfl

/-- **`CheckI` rejects** `(T − 2)²` at `a = 1` (its residue is `(T − 2)² ≠ (T − 1)²` in `𝔽₅[T]`). -/
theorem checkI_reject : ¬ CheckI R5 ((X + C ((-2 : ℤ) : ℚ)) ^ 2) 1 2 := by
  rintro ⟨-, h⟩
  have := congrArg (Polynomial.coeff · 0) h
  simp only [coeff_resPoly, coeff_sq, res_int] at this
  rw [show R5.res 1 = 1 by simp [R5, Risch.GC.K.ratRes]; rfl, sub_eq_add_neg, ← map_neg C, coeff_X_add_C_pow] at this
  norm_num at this
  have h41 : (4 : ZMod 5) ≠ 1 := by decide
  exact h41 this

/-! ### `classPB` (M4-D31) on concrete curves -/

#guard classPB ⟨3, [pX ^ 3 + pC 1, 0, 0]⟩                          -- Fermat cubic: smooth
#guard classPB ⟨4, [pX ^ 4 + pC 1, 0, 0, 0]⟩                       -- Fermat quartic: smooth
#guard classPB ⟨3, [pX ^ 3 + pC 1, -(pC 6 * pX), 0]⟩               -- Hesse, λ = 2: smooth
#guard !classPB ⟨3, [pX ^ 3 + pC 1, -(pC 3 * pX), 0]⟩              -- Hesse, λ = 1: reducible, singular
#guard !classPB ⟨3, [-(pX ^ 3), 0, 0]⟩                             -- three concurrent lines
#guard !classPB ⟨3, [pX ^ 3, -(pC 3 * pX), 0]⟩                     -- folium: a node
#guard !classPB ⟨3, [pX ^ 3 + pC 1, pC 3 * pX ^ 2, pC 3 * pX]⟩     -- (x + y)³ + 1: F_n not squarefree
#guard !classPB ⟨2, [pX, 0]⟩                                       -- n = 2
#guard !classPB ⟨3, [pX ^ 4, 0, 0]⟩                                -- y³ + x⁴: total degree 4

/-! ### `branchA` and `taylorEntry` on the Fermat cubic at `A = (0, −1)` -/

theorem fermat_A : evalAt fermatC.toPoly 0 (-1) = 0 := by
  rw [toPoly_fermatC]; simp [evalAt]; norm_num

theorem fermat_Fy : evalAt (derivative fermatC.toPoly) 0 (-1) = 3 := by
  rw [toPoly_fermatC, derivative_add, derivative_X_pow, derivative_C]; simp [evalAt]

/-- `M_{1,1} = 1/F_y(A) = 1/3` (`g = 1` at `n = 3`; `ω = dx/F_y`). -/
theorem fermat_taylor : taylorEntry fermatC 0 (-1) 0 0 0 = 1 / 3 := by
  rw [taylorEntry_zero fermatC 0 (-1) fermat_A (by rw [fermat_Fy]; norm_num), fermat_Fy, one_div]

end Adr62NormTests
