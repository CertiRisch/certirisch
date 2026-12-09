import Risch.AlgC.M4.Top
import Risch.K0.G5Compat
import Risch.AlgC.M3.CharpolyU3
import Mathlib.Tactic.ReduceModChar

/-!
# ADR 0062 milestone 4: a non-vacuity instance for T1 (`pkPrime`)

The curve `y³ = f(x)`, `f = (x + 1)(x² − 22x/3 + 1) = x³ − 19x²/3 − 19x/3 + 1`, over `ℚ`, at `p = 5`, with
`A = (0, 1)`, `B = (5, −4)` (`f(5) = −64`; `A ≡ B mod 5`), `E = B`, `d = 1`. Every hypothesis of `pkPrime` is
discharged, so T1 gives: no positive multiple of `B − A` is principal (the hypotheses are jointly satisfiable).
-/

open Polynomial Risch.GC Risch.GC.K Risch.AlgC.M4 IsDedekindDomain CompPoly

namespace Adr62NonVacuity

/-- `−f`, the curve's lower coefficient. -/
noncomputable def negf : ℚ[X] := -X ^ 3 + C (19 / 3) * X ^ 2 + C (19 / 3) * X - 1

/-- The curve `y³ − f(x)`. -/
def C₀ : Curve ℚ := ⟨3, [Risch.GC.ofList [-1, 19 / 3, 19 / 3, -1], 0, 0]⟩

theorem toPoly_low0 : CPolynomial.toPoly (Risch.GC.ofList [-1, 19 / 3, 19 / 3, -1]) = negf := by
  ext j
  rw [Risch.AlgC.M3.toPoly_ofList_coeff]
  simp only [negf, coeff_add, coeff_sub, coeff_neg, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
  rcases j with _ | _ | _ | _ | j <;> norm_num

theorem toPoly_C₀ : C₀.toPoly = X ^ 3 + Polynomial.C negf := by
  simp only [Curve.toPoly, C₀, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [toPoly_low0, CPolynomial.toPoly_zero]

/-- `q = x² − 22x/3 + 1`, `f = (x + 1)·q`. -/
noncomputable def q₀ : ℚ[X] := X ^ 2 - C (22 / 3) * X + 1
noncomputable def f₀ : ℚ[X] := (X - C (-1)) * q₀

theorem negf_eq : negf = -f₀ := by
  simp only [negf, f₀, q₀, map_neg, map_one, sub_neg_eq_add]
  rw [show (C (19 / 3) : ℚ[X]) = C (22 / 3) - 1 by rw [← C_1, ← C_sub]; norm_num]
  ring

theorem toPolyK_C₀ : C₀.toPolyK = X ^ 3 - Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) f₀) := by
  rw [Curve.toPolyK, toPoly_C₀, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, negf_eq, map_neg,
    map_neg, sub_eq_add_neg]

theorem q₀_not_root : ¬ (X - C (-1) : ℚ[X]) ∣ q₀ := by
  rw [dvd_iff_isRoot]; simp [q₀]; norm_num

/-- `f` is not a cube in `ℚ(x)`: `x + 1` divides it exactly once. -/
theorem not_cube (b : RatFunc ℚ) : b ^ 3 ≠ algebraMap ℚ[X] (RatFunc ℚ) f₀ := by
  intro hb
  set n := b.num
  set dd := b.denom
  have hd0 : dd ≠ 0 := RatFunc.denom_ne_zero b
  have hd0' : algebraMap ℚ[X] (RatFunc ℚ) dd ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hd0
  have h : n ^ 3 = f₀ * dd ^ 3 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    rw [← RatFunc.num_div_denom b, div_pow] at hb
    rw [map_pow, map_mul, map_pow, ← hb, div_mul_cancel₀ _ (pow_ne_zero _ hd0')]
  have hπ : Prime (X - C (-1) : ℚ[X]) := prime_X_sub_C _
  have hn : (X - C (-1) : ℚ[X]) ∣ n := hπ.dvd_of_dvd_pow (by rw [h, f₀, mul_assoc]; exact dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hn
  have h2 : (X - C (-1)) ^ 2 * m ^ 3 = q₀ * dd ^ 3 := by
    apply mul_left_cancel₀ hπ.ne_zero
    rw [← mul_assoc, ← pow_succ', show (X - C (-1)) * (q₀ * dd ^ 3) = f₀ * dd ^ 3 by rw [f₀]; ring, ← h, hm]
    ring
  have hdd : (X - C (-1) : ℚ[X]) ∣ dd := by
    refine hπ.dvd_of_dvd_pow (n := 3) ((hπ.dvd_or_dvd ?_).resolve_left q₀_not_root)
    rw [← h2]; exact dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _
  exact hπ.not_isUnit ((RatFunc.isCoprime_num_denom b).isUnit_of_dvd' ⟨m, hm⟩ hdd)

instance : Fact (Irreducible C₀.toPolyK) :=
  ⟨by rw [toPolyK_C₀]; exact X_pow_sub_C_irreducible_of_prime Nat.prime_three not_cube⟩

/-! ### The cubics `y³ + g(x)` -/

section Cubic

variable {k : Type} [Field k]

theorem topF_cubic (g : k[X]) : topF 3 (X ^ 3 + Polynomial.C g) = X ^ 3 + Polynomial.C (g.coeff 3) := by
  simp only [topF, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_add, coeff_X_pow, coeff_C]
  norm_num
  rw [← C_mul_X_pow_eq_monomial, ← monomial_zero_left]; simp; ring

theorem evalAt_cubic (g : k[X]) (ξ η : k) : evalAt (X ^ 3 + Polynomial.C g) ξ η = η ^ 3 + g.eval ξ := by
  simp [evalAt]

theorem dXL_cubic (g : k[X]) : dXL (X ^ 3 + Polynomial.C g) = Polynomial.C (derivative g) := by
  ext1 i
  rw [coeff_dXL', coeff_add, coeff_X_pow, coeff_C, coeff_C]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · simp only [show i ≠ 0 by omega, ↓reduceIte, add_zero]
    split_ifs <;> simp

/-- **Smoothness of `y³ + g(x)`** (projective closure), when `3 ≠ 0`, `g` is squarefree (coprime to `g′`) and
`[x³]g = −1`. -/
theorem smooth_cubic (g : k[X]) (h3 : (3 : k) ≠ 0) (hg3 : g.coeff 3 = -1)
    (hcop : IsCoprime g (derivative g)) : SmoothProjP 3 (X ^ 3 + Polynomial.C g) := by
  constructor
  · intro ξ η h
    rw [evalAt_cubic] at h
    by_contra hb
    push Not at hb
    obtain ⟨h1, h2⟩ := hb
    rw [dXL_cubic] at h1
    simp only [evalAt, Polynomial.map_C, coe_evalRingHom, eval_C] at h1
    simp only [evalAt, derivative_add, derivative_X_pow, derivative_C, add_zero, Polynomial.map_mul,
      Polynomial.map_pow, map_X, eval_mul, eval_pow, eval_X] at h2
    have hη : η = 0 := by
      have : (3 : k) * η ^ 2 = 0 := by simpa using h2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h3
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    rw [hη] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (eval ξ) hab
    simp only [eval_add, eval_mul, h, h1, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  · intro β hβ
    left
    rw [topF_cubic, hg3] at hβ ⊢
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hβ
    simp only [derivative_add, derivative_X_pow, derivative_C, add_zero, eval_mul, eval_pow, eval_X]
    have hβ0 : β ≠ 0 := by rintro rfl; norm_num at hβ
    rw [eval_C]
    exact mul_ne_zero h3 (pow_ne_zero _ hβ0)

end Cubic

/-! ### T1's hypotheses for `C₀` -/

theorem coeff_negf (j : ℕ) : negf.coeff j =
    if j = 0 then -1 else if j = 1 then 19 / 3 else if j = 2 then 19 / 3 else if j = 3 then -1 else 0 := by
  simp only [negf, coeff_add, coeff_sub, coeff_neg, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
  rcases j with _ | _ | _ | _ | j <;> norm_num

theorem coeff_toPoly (i j : ℕ) : (C₀.toPoly.coeff i).coeff j =
    if i = 3 then (if j = 0 then 1 else 0) else if i = 0 then negf.coeff j else 0 := by
  rw [toPoly_C₀, coeff_add, coeff_X_pow, coeff_C]
  rcases i with _ | _ | _ | _ | i <;> simp [coeff_one]

theorem hC : ClassPShape C₀ := by
  refine ⟨le_rfl, rfl, fun i j h => ?_⟩
  rw [coeff_toPoly] at h
  show i + j ≤ 3
  split_ifs at h with h1 h2 h3 <;> try simp at h
  · omega
  · rw [coeff_negf] at h
    split_ifs at h <;> first | omega | simp at h

theorem hsq : (topF C₀.n C₀.toPoly).Separable := by
  rw [show C₀.n = 3 from rfl, toPoly_C₀, topF_cubic, coeff_negf]
  simp only [show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
    show (3 : ℕ) ≠ 2 from by norm_num, ↓reduceIte, map_neg, map_one, ← sub_eq_add_neg]
  rw [← C_1]
  exact separable_X_pow_sub_C 1 (by norm_num) one_ne_zero

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev R₀ : DegOnePrime ℚ := Risch.K0.G5C.Rp 5
noncomputable abbrev σ₀ : ℚ →+* ℚ_[5] := algebraMap ℚ ℚ_[5]

theorem hR : R₀.Realizes σ₀ := Risch.K0.G5C.realizes_alg

theorem res_neg1 : (R₀.res (-1) : ZMod 5) = -1 := by decide +kernel
theorem res_193 : (R₀.res (19 / 3) : ZMod 5) = 3 := by decide +kernel
theorem res_0 : (R₀.res 0 : ZMod 5) = 0 := by decide +kernel
theorem res_1 : (R₀.res 1 : ZMod 5) = 1 := by decide +kernel

theorem hint : BivIntK R₀ C₀.toPoly := by
  intro i j
  rw [coeff_toPoly]
  split_ifs
  · decide +kernel
  · decide +kernel
  · rw [coeff_negf]; split_ifs <;> decide +kernel
  · decide +kernel

theorem hσF : ∀ i j, ‖σ₀ ((C₀.toPoly.coeff i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hint i j)

/-- `F mod 5 = y³ + ḡ`, `ḡ = −x³ + 3x² + 3x − 1` (`19/3 ≡ 3`). -/
noncomputable def gb : (ZMod 5)[X] := -X ^ 3 + 3 * X ^ 2 + 3 * X - 1

theorem coeff_gb (j : ℕ) : gb.coeff j =
    if j = 0 then -1 else if j = 1 then 3 else if j = 2 then 3 else if j = 3 then -1 else 0 := by
  simp only [gb, coeff_add, coeff_sub, coeff_neg, coeff_X_pow, coeff_ofNat_mul, coeff_X, coeff_one]
  rcases j with _ | _ | _ | _ | j <;> simp

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `first` tries the four residues `R₀.res c` of `F`'s coefficients. -/
theorem redB_C₀ : redB (bivσ σ₀ C₀.toPoly) = X ^ 3 + Polynomial.C gb := by
  ext i j
  rw [coeff_map, coe_mapRingHom, coeff_map, coeff_bivσ]
  erw [toZMod_toZp R₀ σ₀ hR _ (hσF i j)]
  show (R₀.res ((C₀.toPoly.coeff i).coeff j) : ZMod 5) = _
  rw [coeff_toPoly, coeff_add, coeff_X_pow, coeff_C]
  rcases i with _ | _ | _ | _ | i
  · simp only [show (0 : ℕ) ≠ 3 by norm_num, ↓reduceIte, zero_add, coeff_negf, coeff_gb]
    split_ifs <;> first | exact res_neg1 | exact res_193 | exact res_0 | exact res_1
  · simp only [show (1 : ℕ) ≠ 3 by norm_num, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte, zero_add,
      Polynomial.coeff_zero]
    first | exact res_neg1 | exact res_193 | exact res_0 | exact res_1
  · simp only [show (2 : ℕ) ≠ 3 by norm_num, show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, zero_add,
      Polynomial.coeff_zero]
    first | exact res_neg1 | exact res_193 | exact res_0 | exact res_1
  · simp only [↓reduceIte, show (3 : ℕ) ≠ 0 by norm_num, add_zero, coeff_one]
    split_ifs <;> first | exact res_neg1 | exact res_193 | exact res_0 | exact res_1
  · simp only [show i + 4 ≠ 3 by omega, show i + 4 ≠ 0 by omega, ↓reduceIte, zero_add, Polynomial.coeff_zero]
    first | exact res_neg1 | exact res_193 | exact res_0 | exact res_1

theorem dgb : derivative gb = -3 * X ^ 2 + 6 * X + 3 := by
  simp only [gb, derivative_sub, derivative_add, derivative_neg, derivative_X_pow, derivative_mul,
    derivative_ofNat, derivative_X, derivative_one]
  ring_nf
  simp only [map_ofNat]
  ring_nf

theorem gb_coprime : IsCoprime gb (derivative gb) := by
  refine ⟨-(X + 3), -(3 * X ^ 2 + X + 4), ?_⟩
  rw [dgb, gb]
  ring_nf
  reduce_mod_char

theorem hgood : SmoothProjP C₀.n (redBivσ σ₀ C₀.toPoly) := by
  rw [← redB_map_zmodK σ₀ _ hσF, redB_C₀, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C]
  set φ := (Risch.JacK.zmodK (p := 5))
  have hφ : Function.Injective φ := φ.injective
  refine smooth_cubic (gb.map φ) ?_ ?_ ?_
  · rw [← map_ofNat φ 3]
    exact (map_ne_zero_iff φ hφ).2 (by decide)
  · rw [coeff_map, coeff_gb]; simp
  · rw [derivative_map]
    exact gb_coprime.map (mapRingHom φ)

theorem evalAt_C₀ (ξ η : ℚ) : evalAt C₀.toPoly ξ η = η ^ 3 + negf.eval ξ := by
  rw [toPoly_C₀, evalAt_cubic]

theorem hA : evalAt C₀.toPoly 0 1 = 0 := by rw [evalAt_C₀]; simp [negf]
theorem hB : evalAt C₀.toPoly 5 (-4) = 0 := by rw [evalAt_C₀]; simp [negf]; norm_num

theorem hsep : (fibre C₀ 0).Separable := by
  rw [fibre, toPoly_C₀, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, coe_evalRingHom]
  rw [show negf.eval 0 = -1 by simp [negf], map_neg, map_one, ← sub_eq_add_neg, ← C_1]
  exact separable_X_pow_sub_C 1 (by norm_num) one_ne_zero

theorem hFy : evalAt (derivative C₀.toPoly) 0 1 = 3 := by
  rw [toPoly_C₀]; simp [evalAt]; norm_num

theorem hchart : Risch.GC.K.pUnitK R₀ (evalAt (derivative C₀.toPoly) 0 1) = true := by
  rw [hFy]; decide +kernel

theorem hsm : SmoothProjP C₀.n (C₀.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))) :=
  smooth_of_goodRed' σ₀ C₀ hC hσF hgood

theorem hres0 : R₀.res 0 = 0 := by decide +kernel

/-- Check (i)'s congruence for `X − c` against `a`, when `c ≡ a`. -/
theorem checkI_linear (c a : ℚ) (hnc : R₀.isInt (-c) = true) (h1 : R₀.isInt 1 = true) (h0 : R₀.isInt 0 = true)
    (hca : (R₀.res (-c) : ZMod 5) = -R₀.res a) (hr1 : (R₀.res 1 : ZMod 5) = 1) :
    CheckI R₀ (X - Polynomial.C c) a 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    rcases i with _ | _ | i <;> simp [hnc, h1, h0]
  · ext n
    rw [coeff_resPoly R₀ hres0, pow_one, coeff_sub, coeff_sub, coeff_X, coeff_X, coeff_C, coeff_C]
    rcases n with _ | _ | n
    · simp only [one_ne_zero, ↓reduceIte, zero_sub]; exact hca
    · simp; exact hr1
    · simp; exact hres0


theorem places_ne (vA vB : HeightOneSpectrum (Risch.GC.K.OC C₀)) (hvA : IsPlaceAt C₀ vA 0 1) (hvB : IsPlaceAt C₀ vB 5 (-4)) :
    vA ≠ vB := by
  rintro rfl
  have h := Ideal.sub_mem _ hvA.1 hvB.1
  rw [← map_sub, show (X - Polynomial.C (0 : ℚ)) - (X - Polynomial.C 5) = Polynomial.C (5 : ℚ) by
    rw [C_0]; ring] at h
  have hu : IsUnit (algebraMap ℚ[X] (Risch.GC.K.OC C₀) (Polynomial.C 5)) :=
    (isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num : (5 : ℚ) ≠ 0))).map _
  exact vA.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

theorem hL : Risch.GC.K.leftInvPK R₀ [[3]] (taylorP C₀ 0 1 1) 1 = true := by
  have hrows : holoIdxP C₀.n = [(0, 0)] := by decide
  have hte : taylorEntry C₀ 0 1 0 0 0 = 3⁻¹ := by
    rw [taylorEntry_zero C₀ 0 1 hA (by rw [hFy]; norm_num), hFy]
  simp only [taylorP, hrows, List.map_cons, List.map_nil, List.range_one, hte]
  decide +kernel

/-- **Non-vacuity of T1.** On `y³ = x³ − 19x²/3 − 19x/3 + 1` over `ℚ`, at `p = 5`, `A = (0, 1)`, `B = (5, −4)`: all of
`pkPrime`'s hypotheses hold for `E = B`, `d = 1`, so no positive multiple of `B − A` is principal. -/
theorem nonvacuous : ∃ vA vB : HeightOneSpectrum (Risch.GC.K.OC C₀), IsPlaceAt C₀ vA 0 1 ∧ IsPlaceAt C₀ vB 5 (-4) ∧
    vA ≠ vB ∧ ∀ N : ℕ, 1 ≤ N → ¬ ∃ a : FF C₀,
      Risch.GC.K.PrincipalRel C₀ (N • ((Finsupp.single (.inl vB) 1 : Risch.GC.K.Divisor C₀) - 1 • Finsupp.single (.inl vA) 1)) 0 a := by
  obtain ⟨vA, hvA⟩ := exists_placeAt C₀ σ₀ hsm (by decide) 0 1 hA
  obtain ⟨vB, hvB⟩ := exists_placeAt C₀ σ₀ hsm (by decide) 5 (-4) hB
  have hne := places_ne vA vB hvA hvB
  refine ⟨vA, vB, hvA, hvB, hne, fun N hN => ?_⟩
  obtain ⟨hcx, hcy⟩ := charpolyAt_placeAt C₀ σ₀ hsm (by decide) 5 (-4) vB hvB
  have hix : CheckI R₀ (normCoord C₀ (Finsupp.single (.inl vB) 1 : Risch.GC.K.Divisor C₀) (xOC C₀)) 0 1 := by
    rw [normCoord_single, hcx]
    exact checkI_linear 5 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      res_1
  have hiy : CheckI R₀ (normCoord C₀ (Finsupp.single (.inl vB) 1 : Risch.GC.K.Divisor C₀) (Risch.GC.K.yOC C₀)) 1 1 := by
    rw [normCoord_single, hcy]
    exact checkI_linear (-4) 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      res_1
  have hDA : (Finsupp.single (.inl vB) 1 : Risch.GC.K.Divisor C₀) ≠ 1 • Finsupp.single (.inl vA) 1 := by
    rw [one_smul]
    intro h
    exact hne (Sum.inl_injective ((Finsupp.single_left_inj one_ne_zero).1 h)).symm
  exact pkPrime C₀ hC hsq R₀ σ₀ hR (by decide +kernel) hint hgood 0 1 hA (by decide +kernel) (by decide +kernel) hsep
    hchart vA hvA _ (Finsupp.single_nonneg.2 zero_le_one) (fun w => Finsupp.single_eq_of_ne (by simp)) 1 le_rfl
    hix hiy hDA [[3]] hL N hN

end Adr62NonVacuity

