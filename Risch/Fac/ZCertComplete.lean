import Risch.Fac.BerlekampSplit
import Mathlib.NumberTheory.Bertrand

/-!
# F1b: the `ZCert` producer is complete (ADR 0052 F-S4)

`zcertOf_complete`: every monic irreducible `m ∈ ℚ[z]` gets a certificate from `zcertOf` that
ADR 0033's `checkIrrZ` accepts. The argument is `Risch.NumField.W1.checkIrrZ_complete_aux`'s,
with every object computed:

* the scale `scaleD m` (the lcm of the denominators) makes `scaled m D` integral (`scaled_int`);
* `goodPrime` finds a prime with `f mod p` squarefree: Bertrand (`Nat.exists_prime_lt_and_le_two_mul`)
  gives a prime above `|Res(f, f′)|`, which does not divide it, and the resultant's Bézout identity
  (`Polynomial.exists_mul_add_mul_eq_C_resultant`) makes `f mod p` separable (`goodPrime_spec`);
* Berlekamp (F-S1) and Rabin (F-S2) give the pattern, `precision` the bound, Hensel (F-S3) the lifts;
* `checkLift`'s converse (`Risch.NumField.W1.checkLift_of`, ADR 0033) closes the recombination.
-/

open Polynomial CompPoly Risch.GC Risch.NumField UniqueFactorizationMonoid

namespace Risch.AlgC

/-! ### The lazy search -/

theorem findNat_some (P : ℕ → Bool) :
    ∀ fuel n k, findNat P fuel n = some k → P k = true ∧ n ≤ k ∧ k < n + fuel := by
  intro fuel
  induction fuel with
  | zero => intro n k h; simp [findNat] at h
  | succ fuel ih =>
    intro n k h
    unfold findNat at h
    split_ifs at h with hP
    · cases h; exact ⟨hP, le_rfl, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih (n + 1) k h
      exact ⟨h1, by omega, by omega⟩

theorem findNat_exists (P : ℕ → Bool) :
    ∀ fuel n k, n ≤ k → k < n + fuel → P k = true → ∃ k', findNat P fuel n = some k' := by
  intro fuel
  induction fuel with
  | zero => intro n k h1 h2 _; omega
  | succ fuel ih =>
    intro n k h1 h2 hP
    unfold findNat
    split_ifs with hn
    · exact ⟨n, rfl⟩
    · have hnk : n ≠ k := fun h => hn (h ▸ hP)
      exact ih (n + 1) k (by omega) (by omega) hP

/-! ### The scale -/

theorem foldl_lcm_spec (g : ℕ → ℕ) :
    ∀ (l : List ℕ) (a : ℕ), a ∣ l.foldl (fun a i => Nat.lcm a (g i)) a ∧
      ∀ i ∈ l, g i ∣ l.foldl (fun a i => Nat.lcm a (g i)) a := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (Nat.lcm a (g b))
    refine ⟨(Nat.dvd_lcm_left a (g b)).trans h1, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (Nat.dvd_lcm_right a (g i)).trans h1
    · exact h2 i hi

theorem foldl_lcm_pos (g : ℕ → ℕ) (hg : ∀ i, 0 < g i) :
    ∀ (l : List ℕ) (a : ℕ), 0 < a → 0 < l.foldl (fun a i => Nat.lcm a (g i)) a := by
  intro l
  induction l with
  | nil => intro a ha; simpa
  | cons b l ih => intro a ha; rw [List.foldl_cons]; exact ih _ (Nat.lcm_pos ha (hg b))

theorem scaleD_pos (m : PQ) : 1 ≤ scaleD m :=
  foldl_lcm_pos (fun i => (m.coeff i).den) (fun i => (m.coeff i).den_pos) _ 1 one_pos

theorem dvd_scaleD (m : PQ) (i : ℕ) (hi : i ≤ m.natDegree) : (m.coeff i).den ∣ scaleD m :=
  (foldl_lcm_spec (fun i => (m.coeff i).den) _ 1).2 i (List.mem_range.2 (by omega))

/-- `scaled m (scaleD m)` is integral (as `exists_scale`, with the lcm). -/
theorem scaled_int (m : PQ) (hm : (CPolynomial.toPoly m).Monic) :
    (scaled m (scaleD m)).all (·.den == 1) = true := by
  set n := m.natDegree with hn
  set D := scaleD m with hD
  simp only [scaled, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
    beq_iff_eq]
  intro i hi
  rcases Nat.lt_or_ge i n with hlt | hge
  · obtain ⟨j, hj⟩ : (m.coeff i).den ∣ D := dvd_scaleD m i (by omega)
    have : (D : ℚ) ^ (n - i) = (((m.coeff i).den : ℤ) * (j * (D : ℤ) ^ (n - i - 1)) : ℤ) := by
      rw [show n - i = (n - i - 1) + 1 by omega, pow_succ]
      push_cast
      rw [hj]; push_cast; ring
    rw [this]
    exact W1.den_mul_eq_one _ _
  · have hi' : i = n := by omega
    have hc : m.coeff n = 1 := by
      rw [CPolynomial.coeff_toPoly, hn, CPolynomial.natDegree_toPoly, ← leadingCoeff, hm]
    rw [hi', hc, Nat.sub_self, pow_zero, mul_one]
    rfl

/-! ### The good prime -/

/-- The polynomial over `ℚ` that `goodPrime` builds from `fz`. -/
theorem toPoly_fq (fz : List ℤ) :
    CPolynomial.toPoly (((List.range fz.length).map fun i =>
      CPolynomial.C ((fz.getD i 0 : ℤ) : ℚ) * CPolynomial.X ^ i).sum) =
      (toPolyZ fz).map (Int.castRingHom ℚ) := by
  unfold toPolyZ
  rw [Risch.GC.toPoly_list_sum, List.map_map, Polynomial.map_sum, ← Risch.GC.list_sum_range]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.C_toPoly, CPolynomial.X_toPoly]

/-- **The good prime.** For `fz` monic of degree `≥ 1`, separable over `ℚ`, `goodPrime fz` is a
prime modulo which `fz` stays squarefree. -/
theorem goodPrime_spec (fz : List ℤ) (hmon : fz.getLast? = some 1) (hn : 1 ≤ fz.length - 1)
    (hsep : ((toPolyZ fz).map (Int.castRingHom ℚ)).Separable) :
    ∃ _ : (goodPrime fz).Prime, ∀ _ : Fact (goodPrime fz).Prime,
      Squarefree (CPolynomial.toPoly (toFp (goodPrime fz) fz)) := by
  obtain ⟨hFm, hFn⟩ := W1.toPolyZ_monic_of_getLast fz hmon
  set F := toPolyZ fz with hF
  set φ := Int.castRingHom ℚ
  have hφinj : Function.Injective φ := Int.cast_injective
  set R := Polynomial.resultant F (derivative F) with hR
  -- the computed bound is `|Res(F, F′)|`
  set fq : PQ := ((List.range fz.length).map fun i =>
    CPolynomial.C ((fz.getD i 0 : ℤ) : ℚ) * CPolynomial.X ^ i).sum with hfq
  have hres : Risch.Poly.resultant fq (CPolynomial.derivative fq) = (R : ℚ) := by
    rw [Risch.Poly.toPoly_resultant, CPolynomial.derivative_toPoly, hfq, toPoly_fq, ← hF,
      derivative_map]
    unfold Polynomial.resultant
    rw [natDegree_map_eq_of_injective hφinj, natDegree_map_eq_of_injective hφinj]
    exact resultant_map_map F (derivative F) _ _ φ
  have hR0 : R ≠ 0 := by
    intro h0
    have := resultant_ne_zero _ _ ((separable_def _).1 hsep)
    apply this
    rw [derivative_map]
    have key : (map φ F).resultant (map φ (derivative F)) = φ R := by
      show Polynomial.resultant _ _ (natDegree _) (natDegree _) = _
      rw [natDegree_map_eq_of_injective hφinj, natDegree_map_eq_of_injective hφinj]
      exact resultant_map_map _ _ _ _ φ
    rw [key, h0, map_zero]
  set B := R.natAbs with hB
  have hB0 : B ≠ 0 := Int.natAbs_ne_zero.2 hR0
  have hBq : (Risch.Poly.resultant fq (CPolynomial.derivative fq)).num.natAbs = B := by
    rw [hres, Rat.num_intCast]
  -- the predicate `goodPrime` searches with
  set P : ℕ → Bool := fun q =>
    if h : q.Prime then
      haveI : Fact q.Prime := ⟨h⟩
      let fb := toFp q fz
      fb.natDegree == fz.length - 1 && (fgcd q fb (CPolynomial.derivative fb)).natDegree == 0
    else false with hP
  have hgp0 : goodPrime fz = (findNat P
      (2 * (Risch.Poly.resultant fq (CPolynomial.derivative fq)).num.natAbs + 4) 0).getD 2 := rfl
  have hgp : goodPrime fz = (findNat P (2 * B + 4) 0).getD 2 := by rw [hgp0, hBq]
  -- Bertrand: a prime above `B` satisfies `P`
  obtain ⟨q0, hq0, hBq0, hq0B⟩ := Nat.exists_prime_lt_and_le_two_mul B hB0
  have hPq0 : P q0 = true := by
    have : Fact q0.Prime := ⟨hq0⟩
    simp only [hP, hq0, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
    have hred : CPolynomial.toPoly (toFp q0 fz) = F.map (Int.castRingHom (ZMod q0)) :=
      toPoly_toFp q0 fz
    refine ⟨?_, ?_⟩
    · rw [CPolynomial.natDegree_toPoly, hred, hFm.natDegree_map, hFn]
    · -- `F mod q0` is coprime to its derivative
      obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := F.natDegree)
        (n := (derivative F).natDegree) F (derivative F) le_rfl le_rfl (Or.inl (by omega))
      set ψ := Int.castRingHom (ZMod q0)
      have hRq : (ψ R) ≠ 0 := by
        intro h
        rw [show ψ R = ((R : ℤ) : ZMod q0) from rfl, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
        have := Int.natAbs_dvd_natAbs.2 h
        rw [Int.natAbs_natCast] at this
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) this) (by omega)
      have hcop : IsCoprime (F.map ψ) (derivative (F.map ψ)) := by
        have hm := congrArg (Polynomial.map ψ) hab
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at hm
        refine ⟨a.map ψ * C (ψ R)⁻¹, b.map ψ * C (ψ R)⁻¹, ?_⟩
        calc a.map ψ * C (ψ R)⁻¹ * F.map ψ + b.map ψ * C (ψ R)⁻¹ * derivative (F.map ψ)
            = (F.map ψ * a.map ψ + derivative (F.map ψ) * b.map ψ) * C (ψ R)⁻¹ := by ring
          _ = 1 := by rw [hm, ← C_mul, mul_inv_cancel₀ hRq, C_1]
      have hEG0 : EuclideanDomain.gcd (F.map ψ) (derivative (F.map ψ)) ≠ 0 := fun h =>
        (hFm.map ψ).ne_zero ((EuclideanDomain.gcd_eq_zero_iff).1 h).1
      rw [CPolynomial.natDegree_toPoly, fgcd, CPolynomial.normXgcd_fst_toPoly,
        CPolynomial.derivative_toPoly, hred]
      have hu : IsUnit (EuclideanDomain.gcd (F.map ψ) (derivative (F.map ψ))) :=
        hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      rw [normalize_eq_one.2 hu, natDegree_one]
  obtain ⟨q, hq⟩ := findNat_exists P (2 * B + 4) 0 q0 (Nat.zero_le _) (by omega) hPq0
  obtain ⟨hPq, -, -⟩ := findNat_some P _ _ _ hq
  have hgq : goodPrime fz = q := by rw [hgp, hq]; rfl
  have hqp : q.Prime := by
    by_contra hn'
    simp only [hP, hn', ↓reduceDIte] at hPq
    exact Bool.false_ne_true hPq
  refine ⟨hgq ▸ hqp, fun inst => ?_⟩
  have hPq' := hPq
  simp only [hP, hqp, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hPq'
  obtain ⟨-, hg0⟩ := hPq'
  subst hgq
  have hred : CPolynomial.toPoly (toFp (goodPrime fz) fz) =
      F.map (Int.castRingHom (ZMod (goodPrime fz))) := toPoly_toFp _ fz
  have hm' : (CPolynomial.toPoly (toFp (goodPrime fz) fz)).Monic := by rw [hred]; exact hFm.map _
  rw [CPolynomial.natDegree_toPoly, fgcd, CPolynomial.normXgcd_fst_toPoly,
    CPolynomial.derivative_toPoly] at hg0
  have hEG0 : EuclideanDomain.gcd (CPolynomial.toPoly (toFp (goodPrime fz) fz))
      (derivative (CPolynomial.toPoly (toFp (goodPrime fz) fz))) ≠ 0 := fun h =>
    hm'.ne_zero ((EuclideanDomain.gcd_eq_zero_iff).1 h).1
  have h1 := eq_one_of_monic_natDegree_zero (monic_normalize hEG0) hg0
  exact ((separable_def _).2 (isCoprime_of_gcd_isUnit (goodPrime fz) _ _
    (normalize_eq_one.1 h1))).squarefree

end Risch.AlgC
