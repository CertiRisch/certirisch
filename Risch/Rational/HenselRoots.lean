import Risch.Rational.FastRoots

/-!
# Completeness of `fastRationalRoots` (ADR 0007, option 2)

The correctness proof of the complete method `O2.roots` (`Risch/Rational/FastRoots.lean`), which
is the body of `Poly.fastRationalRoots`. The stages, as signed off (2026-11-08):
- `bezoutZ_spec` (O2-1): at any `p ∤ D`, where `u·G + v·G′ = D` is the checked witness, no
  integer is a common root of `G` and `G′` mod `p` (the draft's primality hypothesis was unused
  and dropped at sign-off, 2026-11-08);
- `goodPrime_spec` (O2-1'): `goodPrime` returns a prime not dividing `D`;
- `newton_step` (O2-2): one Newton step from `r ≡ y (mod pᵏ)` gives `r′ ≡ y (mod p²ᵏ)`, for an
  integer root `y` (with `m` a power of `p`: the signed-off fix of the draft, whose `p ∣ m` was
  too weak; counterexample `G = 2z`, `y = 0`, `p = 3`, `m = r = 6`);
- `henselLift_spec` (O2-2'): the lift ends past the bound with the root still tracked;
- `monicT_root` (O2-4): the monic transform (`integralNormalization`) maps a rational root `c`
  to the integer root `ℓ·c`, bounded by `|G(0)| ≠ 0`;
- `symRes_eq` (O2-5): the symmetric residue recovers it;
- `mem_fastRationalRoots_of_eval_eq_zero` (O2-C): every rational root of `R ≠ 0` is listed.
-/

namespace Risch.Poly.O2

open Polynomial

/-! ## Integer polynomials from coefficient lists -/

/-- The integer polynomial with coefficient list `F` (degree 0 first), by Horner's scheme. -/
noncomputable def toZPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: F => C c + X * toZPoly F

lemma evalZ_cons (c : ℤ) (F : List ℤ) (x : ℤ) : evalZ (c :: F) x = c + x * evalZ F x := rfl

lemma evalZ_eq (F : List ℤ) (x : ℤ) : evalZ F x = (toZPoly F).eval x := by
  induction F with
  | nil => simp [evalZ, toZPoly]
  | cons c F ih => simp [evalZ_cons, toZPoly, ih]

lemma coeff_toZPoly (F : List ℤ) (i : ℕ) : (toZPoly F).coeff i = F.getD i 0 := by
  induction F generalizing i with
  | nil => simp [toZPoly]
  | cons c F ih =>
    cases i with
    | zero => simp [toZPoly]
    | succ i =>
      simp only [toZPoly, coeff_add, coeff_C, coeff_X_mul, ih]
      simp

lemma evalModZ_eq (F : List ℤ) (x m : ℤ) : evalModZ F x m = evalZ F x % m := by
  induction F with
  | nil => simp [evalModZ, evalZ]
  | cons c F ih =>
    show (c + x * evalModZ F x m) % m = (c + x * evalZ F x) % m
    rw [ih, Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.mul_emod,
      ← Int.add_emod]

lemma getD_derivZ (F : List ℤ) (i : ℕ) : (derivZ F).getD i 0 = ((i : ℤ) + 1) * F.getD (i + 1) 0 := by
  unfold derivZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show 1 + i = i + 1 by omega]
  rcases h : F[i + 1]? with _ | a <;> simp

lemma toZPoly_derivZ (F : List ℤ) : toZPoly (derivZ F) = derivative (toZPoly F) := by
  ext i
  rw [coeff_toZPoly, getD_derivZ, coeff_derivative, coeff_toZPoly]
  ring

lemma evalZ_derivZ (F : List ℤ) (x : ℤ) : evalZ (derivZ F) x = (derivative (toZPoly F)).eval x := by
  rw [evalZ_eq, toZPoly_derivZ]

/-! ## O2-5: the symmetric residue -/

theorem symRes_eq {y r m B : ℤ} (hm : 2 * B < m) (hy : y.natAbs ≤ B.natAbs) (hB : 0 ≤ B)
    (hr : r ≡ y [ZMOD m]) : symRes r m = y := by
  have hm0 : 0 < m := by omega
  have hyB : -B ≤ y ∧ y ≤ B := by omega
  unfold symRes
  have hs : r % m = y % m := hr
  simp only [hs]
  rcases le_or_gt 0 y with h | h
  · have : y % m = y := Int.emod_eq_of_lt h (by omega)
    rw [this]; split_ifs <;> omega
  · have h1 : y % m = y + m := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; split_ifs <;> omega

/-! ## O2-1': the prime -/

lemma isPrimeTD_prime {k : ℕ} (h : isPrimeTD k = true) : k.Prime := by
  unfold isPrimeTD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hd⟩ := h
  refine Nat.prime_def_lt.mpr ⟨h2, fun d hlt hdk => ?_⟩
  rcases hd d hlt with h | h
  · rcases Nat.lt_or_ge d 1 with h0 | h0
    · have : d = 0 := by omega
      subst this; rw [Nat.zero_dvd] at hdk; omega
    · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hdk) h

theorem goodPrime_spec (D : ℕ) (hD : 1 ≤ D) (fuel k : ℕ) (hk : 2 ≤ k) :
    (goodPrime D fuel k).Prime ∧ ¬ goodPrime D fuel k ∣ D := by
  induction fuel generalizing k with
  | zero =>
    have hp : (D + 1).minFac.Prime := Nat.minFac_prime (by omega)
    refine ⟨hp, fun h => hp.one_lt.ne' ?_⟩
    have h1 : (D + 1).minFac ∣ D + 1 := Nat.minFac_dvd _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right h).mp h1)
  | succ fuel ih =>
    simp only [goodPrime]
    split_ifs with h
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact ⟨isPrimeTD_prime h.1, fun hd => h.2 (Nat.mod_eq_zero_of_dvd hd)⟩
    · exact ih (k + 1) (by omega)

/-! ## O2-2: Newton tracks an integer root -/

lemma modEq_eval {P : ℤ[X]} {a b m : ℤ} (h : a ≡ b [ZMOD m]) : P.eval a ≡ P.eval b [ZMOD m] :=
  Int.ModEq.symm ((Int.modEq_iff_dvd.mpr (dvd_trans (Int.modEq_iff_dvd.mp h.symm)
    (Polynomial.sub_dvd_eval_sub _ _ _))))

theorem newton_step {G : List ℤ} {y r m : ℤ} {p : ℕ} (hp : p.Prime)
    (hm : ∃ k, 0 < k ∧ m = (p : ℤ) ^ k)
    (hy : evalZ G y = 0) (hry : r ≡ y [ZMOD m]) (hG' : ¬ (p : ℤ) ∣ evalZ (derivZ G) r) :
    (r - evalModZ G r (m * m) * invModZ (evalModZ (derivZ G) r (m * m)) (m * m)) % (m * m)
      ≡ y [ZMOD m * m] := by
  obtain ⟨k, hk, rfl⟩ := hm
  set M := (p : ℤ) ^ k * (p : ℤ) ^ k with hM
  set a := evalZ (derivZ G) r
  -- `a` is a unit mod `M`
  have hcop : IsCoprime a M := by
    have hpa : IsCoprime a (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hG').symm
    exact hpa.pow_right.mul_right hpa.pow_right
  set w := invModZ (evalModZ (derivZ G) r M) M
  have hw : w * a ≡ 1 [ZMOD M] := by
    have hgcd : Int.gcd (evalModZ (derivZ G) r M) M = 1 := by
      rw [evalModZ_eq, Int.emod_def]
      apply Int.isCoprime_iff_gcd_eq_one.mp
      have := hcop.add_mul_left_left (-(a / M))
      rwa [show a + M * -(a / M) = a - M * (a / M) by ring] at this
    have hb := Int.gcd_eq_gcd_ab (evalModZ (derivZ G) r M) M
    rw [hgcd] at hb
    have hb' : (1 : ℤ) = evalModZ (derivZ G) r M * Int.gcdA (evalModZ (derivZ G) r M) M +
        M * Int.gcdB (evalModZ (derivZ G) r M) M := by simpa using hb
    have h1 : evalModZ (derivZ G) r M * Int.gcdA (evalModZ (derivZ G) r M) M ≡ 1 [ZMOD M] :=
      Int.modEq_iff_dvd.mpr ⟨Int.gcdB (evalModZ (derivZ G) r M) M, by linarith⟩
    have h2 : evalModZ (derivZ G) r M ≡ a [ZMOD M] := by rw [evalModZ_eq]; exact Int.mod_modEq _ _
    calc w * a ≡ Int.gcdA (evalModZ (derivZ G) r M) M * evalModZ (derivZ G) r M [ZMOD M] :=
          Int.ModEq.mul (Int.mod_modEq _ _) h2.symm
      _ = evalModZ (derivZ G) r M * Int.gcdA (evalModZ (derivZ G) r M) M := by ring
      _ ≡ 1 [ZMOD M] := h1
  -- Taylor: `0 = G(y) = G(r) + a·h + K·h²`, `h = y − r`
  obtain ⟨K, hK⟩ := Polynomial.binomExpansion (toZPoly G) r (y - r)
  rw [show r + (y - r) = y by ring, ← evalZ_eq, hy, ← evalZ_eq, ← evalZ_derivZ] at hK
  have hh : (p : ℤ) ^ k ∣ y - r := (Int.modEq_iff_dvd.mp hry)
  have hh2 : M ∣ (y - r) ^ 2 := by rw [hM, sq]; exact mul_dvd_mul hh hh
  have hGr : evalModZ G r M ≡ -(a * (y - r)) [ZMOD M] := by
    rw [evalModZ_eq]
    refine (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ?_)
    obtain ⟨t, ht⟩ := hh2
    exact ⟨K * t, by rw [show M * (K * t) = K * (M * t) by ring, ← ht]; linarith⟩
  refine (Int.mod_modEq _ _).trans ?_
  calc r - evalModZ G r M * w ≡ r - -(a * (y - r)) * w [ZMOD M] :=
        Int.ModEq.sub_left _ (Int.ModEq.mul_right _ hGr)
    _ = r + (w * a) * (y - r) := by ring
    _ ≡ r + 1 * (y - r) [ZMOD M] := Int.ModEq.add_left _ (Int.ModEq.mul_right _ hw)
    _ = y := by ring

/-! ## From coefficient lists to polynomials over `ℚ` -/

open CompPoly CPolynomial in
lemma toPoly_ofIntList_aux (F : List ℤ) (n : ℕ) :
    toPoly ((F.zipIdx n).map fun (ci : ℤ × ℕ) => (CPolynomial.C (ci.1 : ℚ) * CPolynomial.X ^ ci.2 : Poly ℚ)).sum
      = Polynomial.X ^ n * (toZPoly F).map (Int.castRingHom ℚ) := by
  induction F generalizing n with
  | nil => simp [toZPoly, toPoly_zero]
  | cons c F ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, toPoly_add, toPoly_mul, toPoly_pow,
      C_toPoly, X_toPoly, ih, toZPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, eq_intCast, map_intCast, Polynomial.map_intCast]
    ring

open CompPoly CPolynomial in
lemma toPoly_ofIntList (F : List ℤ) :
    toPoly (ofIntList F) = (toZPoly F).map (Int.castRingHom ℚ) := by
  have := toPoly_ofIntList_aux F 0
  simpa [ofIntList, List.zipIdx] using this

lemma toZPoly_natDegree_le (F : List ℤ) : (toZPoly F).natDegree ≤ F.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_toZPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
    omega)]
  rfl

lemma toZPoly_coeff_last (F : List ℤ) :
    (toZPoly F).coeff (F.length - 1) = F.getLastD 0 := by
  rw [coeff_toZPoly, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getD_eq_getElem?_getD]

lemma toZPoly_natDegree {F : List ℤ} (hl : F.getLastD 0 ≠ 0) :
    (toZPoly F).natDegree = F.length - 1 := by
  have hF : F ≠ [] := by rintro rfl; simp at hl
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (toZPoly_natDegree_le F)
    (by rw [toZPoly_coeff_last F]; exact hl)

lemma toZPoly_leadingCoeff {F : List ℤ} (hl : F.getLastD 0 ≠ 0) :
    (toZPoly F).leadingCoeff = F.getLastD 0 := by
  have hF : F ≠ [] := by rintro rfl; simp at hl
  rw [Polynomial.leadingCoeff, toZPoly_natDegree hl, toZPoly_coeff_last F]

lemma getD_monicT (F : List ℤ) (i : ℕ) :
    (monicT F).getD i 0 =
      if i < F.length then (if i = F.length - 1 then 1 else F.getD i 0 * F.getLastD 0 ^ (F.length - 1 - 1 - i))
      else 0 := by
  unfold monicT
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; simp [*]
  · rw [List.getElem?_eq_getElem h]; simp [List.getD_eq_getElem?_getD, *]
  · rw [List.getElem?_eq_none (by omega)]; rfl

lemma toZPoly_monicT {F : List ℤ} (hl : F.getLastD 0 ≠ 0) :
    toZPoly (monicT F) = (toZPoly F).integralNormalization := by
  have hF : F ≠ [] := by rintro rfl; simp at hl
  have hP : toZPoly F ≠ 0 := by
    intro h; have h2 := toZPoly_coeff_last F; rw [h, Polynomial.coeff_zero] at h2; exact hl h2.symm
  ext i
  rw [coeff_toZPoly, getD_monicT, Polynomial.integralNormalization_coeff,
    Polynomial.degree_eq_natDegree hP, toZPoly_natDegree hl, toZPoly_leadingCoeff hl, coeff_toZPoly]
  have hlen : 0 < F.length := List.length_pos_iff.mpr hF
  split_ifs with h1 h2 h3 h3 h2 <;> norm_cast at * <;> try omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-! ## O2-4: the monic transform -/

theorem monicT_root {F₁ : List ℤ} (h0 : F₁.head? ≠ some 0) (hd : 2 ≤ F₁.length)
    (hl : F₁.getLastD 0 ≠ 0) {c : ℚ} (hc : (CompPoly.CPolynomial.toPoly (ofIntList F₁)).eval c = 0) :
    ∃ y : ℤ, (y : ℚ) = F₁.getLastD 0 * c ∧ evalZ (monicT F₁) y = 0 ∧
      y.natAbs ≤ (evalZ (monicT F₁) 0).natAbs ∧ evalZ (monicT F₁) 0 ≠ 0 := by
  set P := toZPoly F₁
  have hdeg : 1 ≤ P.natDegree := by rw [toZPoly_natDegree hl]; omega
  have hP : P ≠ 0 := by rintro h; rw [h] at hdeg; simp at hdeg
  have hmon := Polynomial.monic_integralNormalization hP
  have hroot : Polynomial.aeval ((F₁.getLastD 0 : ℚ) * c) P.integralNormalization = 0 := by
    rw [Polynomial.aeval_def, ← toZPoly_leadingCoeff hl]
    have := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hdeg (algebraMap ℤ ℚ) c
    rw [show ((P.leadingCoeff : ℤ) : ℚ) = algebraMap ℤ ℚ P.leadingCoeff from rfl, this]
    rw [toPoly_ofIntList, Polynomial.eval_map] at hc
    rw [show Polynomial.eval₂ (algebraMap ℤ ℚ) c P = 0 from hc, mul_zero]
  obtain ⟨y, hy, hdvd⟩ := exists_integer_of_is_root_of_monic hmon hroot
  have hG0 : evalZ (monicT F₁) 0 = P.integralNormalization.coeff 0 := by
    rw [evalZ_eq, toZPoly_monicT hl, Polynomial.coeff_zero_eq_eval_zero]
  have hG0ne : evalZ (monicT F₁) 0 ≠ 0 := by
    rw [hG0, Polynomial.integralNormalization_coeff, Polynomial.degree_eq_natDegree hP,
      ite_eq_right (by norm_cast; omega), coeff_toZPoly]
    apply _root_.mul_ne_zero
    · cases F₁ with
      | nil => simp at hd
      | cons a F => simpa using h0
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hP)
  refine ⟨y, by rw [hy]; rfl, ?_, ?_, hG0ne⟩
  · rw [Polynomial.aeval_def, hy, Polynomial.eval₂_hom] at hroot
    rw [evalZ_eq, toZPoly_monicT hl]
    simpa using hroot
  · rw [hG0]; rw [hG0] at hG0ne
    exact Int.natAbs_le_of_dvd_ne_zero hdvd hG0ne

/-! ## O2-1: simple roots mod a good prime -/

open CompPoly CPolynomial in
theorem bezoutZ_spec {G u v : List ℤ} {D : ℕ} (h : bezoutZ G = some (u, v, D)) {p : ℕ}
    (hpD : ¬ p ∣ D) (y : ℤ) :
    ¬ ((p : ℤ) ∣ evalZ G y ∧ (p : ℤ) ∣ evalZ (derivZ G) y) := by
  unfold bezoutZ at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨-, heq⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hu, hv, hD⟩ := h
  rw [hu, hv, hD] at heq
  have h1 := congrArg toPoly (beq_iff_eq.mp heq)
  simp only [toPoly_add, toPoly_mul, derivative_toPoly, C_toPoly, toPoly_ofIntList] at h1
  rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
    ← Polynomial.map_add, show (Polynomial.C ((D : ℕ) : ℚ)) =
      (Polynomial.C ((D : ℕ) : ℤ)).map (Int.castRingHom ℚ) by simp] at h1
  have h2 := Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) h1
  have h3 := congrArg (Polynomial.eval y) h2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h3
  rw [← evalZ_eq, ← evalZ_eq, ← evalZ_eq, ← evalZ_derivZ] at h3
  rintro ⟨hG, hG'⟩
  apply hpD
  have : (p : ℤ) ∣ (D : ℤ) := by
    rw [← h3]; exact dvd_add (dvd_mul_of_dvd_right hG _) (dvd_mul_of_dvd_right hG' _)
  exact_mod_cast this

/-! ## O2-2': the lift reaches the bound -/

lemma henselLift_inv {G : List ℤ} {y : ℤ} {p : ℕ} (hp : p.Prime) (hy : evalZ G y = 0)
    (hsimple : ¬ (p : ℤ) ∣ evalZ (derivZ G) y) (bound : ℤ) :
    ∀ (fuel : ℕ) (r m : ℤ) (k : ℕ), 0 < k → m = (p : ℤ) ^ k → r ≡ y [ZMOD m] →
      (henselLift G (derivZ G) bound fuel r m).1 ≡ y [ZMOD (henselLift G (derivZ G) bound fuel r m).2] ∧
      (bound < (henselLift G (derivZ G) bound fuel r m).2 ∨
        (henselLift G (derivZ G) bound fuel r m).2 = m ^ (2 ^ fuel)) := by
  intro fuel
  induction fuel with
  | zero => intro r m k _ _ hr; simp [henselLift, hr]
  | succ fuel ih =>
    intro r m k hk hm hr
    simp only [henselLift]
    split_ifs with hb
    · exact ⟨hr, Or.inl hb⟩
    · have hG' : ¬ (p : ℤ) ∣ evalZ (derivZ G) r := by
        intro hd; apply hsimple
        have hrp : r ≡ y [ZMOD p] := Int.ModEq.of_dvd (by
          rw [hm]; exact dvd_pow_self _ (by omega)) hr
        have := modEq_eval (P := derivative (toZPoly G)) hrp
        rw [← evalZ_derivZ, ← evalZ_derivZ] at this
        rw [Int.dvd_iff_emod_eq_zero] at hd ⊢
        rw [← this.eq]; exact hd
      have hstep := newton_step hp ⟨k, hk, hm⟩ hy hr hG'
      obtain ⟨h1, h2⟩ := ih _ (m * m) (k + k) (by omega) (by rw [hm, pow_add]) hstep
      refine ⟨h1, h2.imp_right fun h => ?_⟩
      rw [h, ← sq, ← pow_mul, pow_succ, mul_comm]

theorem henselLift_spec {G : List ℤ} {y : ℤ} {p : ℕ} (hp : p.Prime)
    (hy : evalZ G y = 0) (hsimple : ¬ (p : ℤ) ∣ evalZ (derivZ G) y) (x : ℕ) (hx : (x : ℤ) ≡ y [ZMOD p])
    (bound : ℤ) :
    let rm := henselLift G (derivZ G) bound (Nat.log 2 bound.toNat + 2) x p
    bound < rm.2 ∧ rm.1 ≡ y [ZMOD rm.2] := by
  intro rm
  obtain ⟨h1, h2⟩ := henselLift_inv hp hy hsimple bound (Nat.log 2 bound.toNat + 2) x p 1
    one_pos (pow_one _).symm hx
  refine ⟨?_, h1⟩
  rcases h2 with h | h
  · exact h
  · show bound < rm.2
    rw [show rm.2 = _ from h]
    set n := Nat.log 2 bound.toNat + 2
    have hb : bound.toNat < 2 ^ (2 ^ n) := by
      have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) bound.toNat
      have h2 : (Nat.log 2 bound.toNat).succ ≤ 2 ^ n := by
        have := (Nat.lt_two_pow_self (n := n)); omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have hp2 : (2 : ℤ) ^ (2 ^ n) ≤ (p : ℤ) ^ (2 ^ n) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _
    have : bound ≤ (bound.toNat : ℤ) := Int.self_le_toNat bound
    have hb' : ((bound.toNat : ℕ) : ℤ) < (2 : ℤ) ^ (2 ^ n) := by exact_mod_cast hb
    omega

/-! ## Stripping the factor `z` -/

lemma stripZ_spec (F : List ℤ) : ∃ k, toZPoly F = Polynomial.X ^ k * toZPoly (stripZ F) ∧
    (stripZ F).length + k = F.length ∧ (stripZ F).head? ≠ some 0 := by
  induction F with
  | nil => exact ⟨0, by simp [stripZ], by simp [stripZ], by simp [stripZ]⟩
  | cons c F ih =>
    by_cases hc : c = 0
    · obtain ⟨k, h1, h2, h3⟩ := ih
      have hs : stripZ (c :: F) = stripZ F := by simp [stripZ, hc]
      refine ⟨k + 1, ?_, ?_, ?_⟩
      · rw [hs, toZPoly, h1, hc]; simp; ring
      · rw [hs]; simp; omega
      · rwa [hs]
    · have hs : stripZ (c :: F) = c :: F := by simp [stripZ, hc]
      exact ⟨0, by rw [hs]; simp, by rw [hs]; simp, by rw [hs]; simpa using hc⟩

/-- A nonzero polynomial of degree 0 has no root. -/
lemma length_ge_two {F : List ℤ} {r : ℚ} (hne : (toZPoly F).map (Int.castRingHom ℚ) ≠ 0)
    (hr : ((toZPoly F).map (Int.castRingHom ℚ)).eval r = 0) : 2 ≤ F.length := by
  by_contra h
  have hd : ((toZPoly F).map (Int.castRingHom ℚ)).natDegree = 0 := by
    have := toZPoly_natDegree_le F
    have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := toZPoly F)
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C] at hr
  apply hne
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hr, map_zero]

/-! ## The integer form of `R` -/

open CompPoly CPolynomial in
lemma map_toZPoly_primIntCoeffs (R : Poly ℚ) :
    (toZPoly (primIntCoeffs R)).map (Int.castRingHom ℚ) =
      Polynomial.C (contentScale (sqfPart R)) * toPoly (sqfPart R) := by
  ext i
  rw [Polynomial.coeff_map, coeff_toZPoly, Polynomial.coeff_C_mul, ← coeff_toPoly]
  unfold primIntCoeffs
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < (sqfPart R).natDegree + 1
  · rw [List.getElem?_range h]
    simp only [Option.map_some, Option.getD_some, eq_intCast]
    exact (contentScale_isInt _ i).symm
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.map_none, Option.getD_none, map_zero]
    rw [coeff_toPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← natDegree_toPoly]; omega),
      MulZeroClass.mul_zero]

lemma primIntCoeffs_length (R : Poly ℚ) : (primIntCoeffs R).length = (sqfPart R).natDegree + 1 := by
  simp [primIntCoeffs]

/-! ## O2-C: completeness -/

lemma bezoutZ_D_ne_zero {G u v : List ℤ} {D : ℕ} (h : bezoutZ G = some (u, v, D)) : D ≠ 0 := by
  unfold bezoutZ at h
  simp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hc.1

/-- The lifting finds every nonzero rational root of `F₁` (when the Bézout check passes). -/
lemma mem_liftCands {F₁ : List ℤ} {cands : List ℚ} (hL : liftCands F₁ = some cands)
    (h0 : F₁.head? ≠ some 0) (hd : 2 ≤ F₁.length) (hl : F₁.getLastD 0 ≠ 0) {c : ℚ}
    (hc : (CompPoly.CPolynomial.toPoly (ofIntList F₁)).eval c = 0) : c ∈ cands := by
  unfold liftCands at hL
  simp only at hL
  split at hL
  · simp at hL
  · rename_i u v D hB
    simp only [Option.some.injEq] at hL
    subst hL
    obtain ⟨y, hyc, hy, hyB, hG0⟩ := monicT_root h0 hd hl hc
    set G := monicT F₁
    set p := goodPrime D 10000 2
    obtain ⟨hp, hpD⟩ := goodPrime_spec D (Nat.one_le_iff_ne_zero.mpr (bezoutZ_D_ne_zero hB)) 10000 2
      le_rfl
    have hsimple : ¬ (p : ℤ) ∣ evalZ (derivZ G) y := fun h =>
      bezoutZ_spec hB hpD y ⟨by rw [hy]; exact dvd_zero _, h⟩
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    set x := (y % p).toNat
    have hxy : (x : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
    have hxm : (x : ℤ) ≡ y [ZMOD p] := by rw [hxy]; exact Int.mod_modEq _ _
    rw [List.mem_map]
    refine ⟨(x : ℤ), ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · have hxp : x < p := by have := Int.emod_lt_of_pos y hp0; omega
        simpa using hxp
      · rw [beq_iff_eq, evalModZ_eq]
        have h' := modEq_eval (P := toZPoly G) hxm
        rw [← evalZ_eq, ← evalZ_eq, hy] at h'
        have h'' := h'.eq
        rwa [Int.zero_emod] at h''
    · set B := (evalZ G 0).natAbs
      obtain ⟨hb, hr⟩ := henselLift_spec hp hy hsimple x hxm (2 * (B : ℤ))
      have hfuel : Nat.log 2 (2 * (B : ℤ)).toNat + 2 = Nat.log 2 (2 * B) + 2 := by
        congr 2
      rw [hfuel] at hb hr
      rw [symRes_eq hb (by simpa using hyB) (by positivity) hr, hyc]
      field_simp

theorem mem_roots_of_eval_eq_zero {R : Poly ℚ} (hR : CompPoly.CPolynomial.toPoly R ≠ 0) {r : ℚ}
    (hr : (CompPoly.CPolynomial.toPoly R).eval r = 0) : r ∈ roots R := by
  have hS : CompPoly.CPolynomial.toPoly (sqfPart R) ≠ 0 :=
    left_ne_zero_of_mul ((sqfPart_mul R hR) ▸ hR)
  have hcs := contentScale_ne_zero hS
  have hFmap := map_toZPoly_primIntCoeffs R
  have hlenF := primIntCoeffs_length R
  unfold roots
  simp only
  generalize primIntCoeffs R = F at hFmap hlenF ⊢
  have hFne : (toZPoly F).map (Int.castRingHom ℚ) ≠ 0 := by
    rw [hFmap]; exact _root_.mul_ne_zero (Polynomial.C_ne_zero.mpr hcs) hS
  have hFr : ((toZPoly F).map (Int.castRingHom ℚ)).eval r = 0 := by
    rw [hFmap, Polynomial.eval_mul, eval_sqfPart_eq_zero hR hr, mul_zero]
  have hF2 := length_ge_two hFne hFr
  rw [ite_eq_right (by omega), List.mem_dedup, List.mem_filter, beq_iff_eq, CompPoly.CPolynomial.eval_toPoly]
  obtain ⟨k, hk, hlen, hhead⟩ := stripZ_spec F
  generalize stripZ F = F₁ at hk hlen hhead ⊢
  refine ⟨?_, hr⟩
  rw [List.mem_append]
  by_cases hr0 : r = 0
  · -- the root `0`: then `k ≥ 1`
    left
    subst hr0
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at hk
      rw [hk] at hFr
      rcases F₁ with _ | ⟨a, F'⟩
      · simp at hlen; omega
      · rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, coeff_toZPoly] at hFr
        simp at hFr hhead; exact hhead hFr
    rw [ite_eq_left (by omega)]; simp
  · right
    have hF1map : (toZPoly F).map (Int.castRingHom ℚ) =
        Polynomial.X ^ k * (toZPoly F₁).map (Int.castRingHom ℚ) := by
      rw [hk, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have hF1ne : (toZPoly F₁).map (Int.castRingHom ℚ) ≠ 0 := by
      intro h; rw [hF1map, h, mul_zero] at hFne; exact hFne rfl
    have hF1r : ((toZPoly F₁).map (Int.castRingHom ℚ)).eval r = 0 := by
      rw [hF1map, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hFr
      exact (mul_eq_zero.mp hFr).resolve_left (pow_ne_zero _ hr0)
    have hF12 := length_ge_two hF1ne hF1r
    rw [ite_eq_right (by omega)]
    -- the last coefficient of `F₁` is that of `F`, which is nonzero
    have hl : F₁.getLastD 0 ≠ 0 := by
      have hF1nil : F₁ ≠ [] := by rintro rfl; simp at hF12
      have hFnil : F ≠ [] := by rintro rfl; simp at hF2
      have e1 := toZPoly_coeff_last F₁
      have e2 := toZPoly_coeff_last F
      have hcoef := congrArg (fun P => P.coeff (F.length - 1)) hFmap
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoef
      rw [e2, show F.length - 1 = (CompPoly.CPolynomial.toPoly (sqfPart R)).natDegree by
        rw [hlenF, ← CompPoly.CPolynomial.natDegree_toPoly]; omega,
        Polynomial.coeff_natDegree] at hcoef
      rw [hk, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega),
        show F.length - 1 - k = F₁.length - 1 by omega, e1] at e2
      intro h0
      rw [← e2, h0] at hcoef
      simp only [map_zero] at hcoef
      exact _root_.mul_ne_zero hcs (Polynomial.leadingCoeff_ne_zero.mpr hS) hcoef.symm
    have hc1 : (CompPoly.CPolynomial.toPoly (ofIntList F₁)).eval r = 0 := by
      rw [toPoly_ofIntList]; exact hF1r
    rcases hL : liftCands F₁ with _ | cands
    · simp only [Option.getD_none]
      apply mem_rationalRoots_of_eval_eq_zero _ hc1
      rw [toPoly_ofIntList, Polynomial.eval_map, Polynomial.eval₂_at_zero, coeff_toZPoly]
      rcases F₁ with _ | ⟨a, F'⟩
      · simp at hF12
      · simpa using hhead
    · simp only [Option.getD_some]
      exact mem_liftCands hL hhead hF12 hl hc1

end Risch.Poly.O2

namespace Risch.Poly

/-- **Completeness** (ADR 0007, option 2, O2-C): every rational root of a nonzero `R` is listed. -/
theorem mem_fastRationalRoots_of_eval_eq_zero {R : Poly ℚ}
    (hR : CompPoly.CPolynomial.toPoly R ≠ 0) {r : ℚ}
    (hr : (CompPoly.CPolynomial.toPoly R).eval r = 0) : r ∈ fastRationalRoots R :=
  O2.mem_roots_of_eval_eq_zero hR hr

end Risch.Poly
