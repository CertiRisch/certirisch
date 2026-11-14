import Risch.NLM.Exact
import Mathlib.FieldTheory.KummerExtension

/-!
# ADR 0028 stage X4b (part 1): X-S6, the guard gives irreducibility (Capelli)

`notPowerGuard b n` (`n = 2` or odd; for each prime `d ∣ n` a non-constant squarefree factor of
`b`'s numerator or denominator with multiplicity not divisible by `d`) makes `1 − b·tⁿ`
irreducible over `C(x)`, `C` algebraically closed. Over `C` the factor has a root `r`
(`root_of_factor`): squarefree over `ℚ` is separable, the factors are pairwise coprime, so `r` has
multiplicity exactly that index in `b`'s numerator (or denominator) and none in the other
(`rootMult_prod_at`). A `d`-th power `gᵈ = N/D` would give `d·ord_r g = ±m` (`not_dpow`). Then
Mathlib's Kummer lemmas (`X_pow_sub_C_irreducible_of_prime`,
`X_pow_sub_C_irreducible_iff_forall_prime_of_odd`) on `Xⁿ − b⁻¹`, and
`1 − b·Xⁿ = (−b)·(Xⁿ − b⁻¹)`. Appendix A's statement verbatim.
-/

namespace Risch.NLM.Core

open Polynomial

universe u

section Mult

variable {C : Type u} [Field C]

lemma rootMult_pow (r : C) {a : C[X]} (ha : a ≠ 0) (m : ℕ) :
    rootMultiplicity r (a ^ m) = m * rootMultiplicity r a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ ha) ha), ih]; ring

lemma not_root_of_coprime {a b : C[X]} (h : IsCoprime a b) {r : C} (ha : a.IsRoot r) :
    ¬ b.IsRoot r := by
  intro hb
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (eval r) huv
  simp [eval_add, eval_mul, ha.eq_zero, hb.eq_zero] at this

lemma rootMult_one_of_sep {a : C[X]} (hs : a.Separable) (ha : a ≠ 0) {r : C} (hr : a.IsRoot r) :
    rootMultiplicity r a = 1 :=
  le_antisymm (rootMultiplicity_le_one_of_separable hs r) ((rootMultiplicity_pos ha).mpr hr)

lemma mapIdx_shift (l : List C[X]) (k : ℕ) :
    List.mapIdx (fun i a => a ^ (i + 1 + k + 1)) l = List.mapIdx (fun i a => a ^ (i + (k + 1) + 1)) l := by
  congr 1; funext i a; congr 1; omega

lemma prod_mapIdx_ne_zero : ∀ (l : List C[X]) (k : ℕ), (∀ a ∈ l, a ≠ 0) →
    (l.mapIdx fun j a => a ^ (j + k + 1)).prod ≠ 0 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro k h
    rw [List.mapIdx_cons, List.prod_cons, mapIdx_shift]
    exact mul_ne_zero (pow_ne_zero _ (h a (List.mem_cons_self ..)))
      (ih (k + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- No factor has `r` as a root: multiplicity `0`. -/
lemma rootMult_prod_none (r : C) : ∀ (l : List C[X]) (k : ℕ), (∀ a ∈ l, a ≠ 0) →
    (∀ a ∈ l, ¬ a.IsRoot r) → rootMultiplicity r (l.mapIdx fun j a => a ^ (j + k + 1)).prod = 0 := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro k hne hr
    rw [List.mapIdx_cons, List.prod_cons, mapIdx_shift,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (hne a (List.mem_cons_self ..)))
        (prod_mapIdx_ne_zero l (k + 1) (fun b hb => hne b (List.mem_cons_of_mem _ hb)))),
      rootMult_pow r (hne a (List.mem_cons_self ..)),
      rootMultiplicity_eq_zero (hr a (List.mem_cons_self ..)),
      ih (k + 1) (fun b hb => hne b (List.mem_cons_of_mem _ hb))
        (fun b hb => hr b (List.mem_cons_of_mem _ hb))]
    simp

/-- `r` a root of the `i`-th factor: multiplicity `i + k + 1`. -/
lemma rootMult_prod_at (r : C) : ∀ (l : List C[X]) (k : ℕ),
    (∀ a ∈ l, a.Separable) → l.Pairwise (fun a b => IsCoprime a b) → (∀ a ∈ l, a ≠ 0) →
    ∀ i (hi : i < l.length), l[i].IsRoot r →
      rootMultiplicity r (l.mapIdx fun j a => a ^ (j + k + 1)).prod = i + k + 1 := by
  intro l
  induction l with
  | nil => intro k _ _ _ i hi; simp at hi
  | cons a l ih =>
    intro k hsep hcop hne i hi hr
    rw [List.pairwise_cons] at hcop
    have ha0 := hne a (List.mem_cons_self ..)
    have hl0 : ∀ b ∈ l, b ≠ 0 := fun b hb => hne b (List.mem_cons_of_mem _ hb)
    rw [List.mapIdx_cons, List.prod_cons, mapIdx_shift,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ ha0) (prod_mapIdx_ne_zero l (k + 1) hl0)),
      rootMult_pow r ha0]
    rcases i with _ | i
    · simp only [List.getElem_cons_zero] at hr
      rw [rootMult_one_of_sep (hsep a (List.mem_cons_self ..)) ha0 hr,
        rootMult_prod_none r l (k + 1) hl0 (fun b hb => not_root_of_coprime (hcop.1 b hb) hr)]
      ring
    · simp only [List.getElem_cons_succ] at hr
      have hna : ¬ a.IsRoot r := fun h =>
        not_root_of_coprime (hcop.1 _ (List.getElem_mem _)) h hr
      rw [rootMultiplicity_eq_zero hna,
        ih (k + 1) (fun b hb => hsep b (List.mem_cons_of_mem _ hb)) hcop.2 hl0 i
          (by simp at hi; omega) hr]
      ring

/-- A root of multiplicity `m` with `d ∤ m` (in the numerator or the denominator) rules out
`N/D` being a `d`-th power in `C(x)`. -/
lemma not_dpow {N D : C[X]} (hN : N ≠ 0) (hD : D ≠ 0) {r : C} {m d : ℕ} (hd0 : 0 < d)
    (hd : ¬ d ∣ m)
    (hmult : (rootMultiplicity r N = m ∧ rootMultiplicity r D = 0) ∨
      (rootMultiplicity r N = 0 ∧ rootMultiplicity r D = m)) (g : RatFunc C) :
    g ^ d ≠ algebraMap C[X] (RatFunc C) N / algebraMap C[X] (RatFunc C) D := by
  intro h
  have hgd : g.denom ≠ 0 := g.denom_ne_zero
  have hι := RatFunc.algebraMap_injective C
  have hne : ∀ p : C[X], p ≠ 0 → algebraMap C[X] (RatFunc C) p ≠ 0 := fun p hp => by
    rw [Ne, ← map_zero (algebraMap C[X] (RatFunc C))]; exact hι.ne hp
  have key : g.num ^ d * D = N * g.denom ^ d := by
    apply hι
    rw [← RatFunc.num_div_denom g, div_pow,
      div_eq_div_iff (pow_ne_zero _ (hne _ hgd)) (hne _ hD)] at h
    simp only [map_mul, map_pow]
    exact h
  have hgn : g.num ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hd0.ne', zero_mul] at key
    exact (mul_ne_zero hN (pow_ne_zero _ hgd)) key.symm
  have := congrArg (rootMultiplicity r) key
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hgn) hD),
    rootMultiplicity_mul (mul_ne_zero hN (pow_ne_zero _ hgd)), rootMult_pow r hgn,
    rootMult_pow r hgd] at this
  apply hd
  rcases hmult with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, add_zero] at this
    exact (Nat.dvd_add_right (dvd_mul_right d _)).mp (by rw [add_comm, ← this]; exact dvd_mul_right _ _)
  · rw [h1, h2, zero_add] at this
    exact (Nat.dvd_add_right (dvd_mul_right d _)).mp (by rw [this]; exact dvd_mul_right _ _)

end Mult


/-! ## The guard's content -/

/-- An entry of `sqfMults` not divisible by `d` is the index of a non-constant factor. -/
lemma sqfMults_entry {p : Poly ℚ} {ms : List ℕ} (h : sqfMults p = some ms) {d : ℕ}
    (hx : ∃ x ∈ ms, x % d ≠ 0) :
    ∃ l, Poly.squarefreeFactor p = some l ∧ ∃ i, ∃ hi : i < l.length,
      0 < l[i].natDegree ∧ (i + 1) % d ≠ 0 := by
  unfold sqfMults at h
  cases hl : Poly.squarefreeFactor p with
  | none => simp [hl] at h
  | some l =>
    simp only [hl, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at h
    subst h
    refine ⟨l, rfl, ?_⟩
    obtain ⟨x, hx, hxd⟩ := hx
    obtain ⟨⟨f, i⟩, hfi, hfx⟩ := List.mem_filterMap.mp hx
    split_ifs at hfx with hdeg
    cases hfx
    obtain ⟨-, hi, hf⟩ := List.mem_zipIdx hfi
    simp only [Nat.sub_zero, zero_add] at hi hf
    exact ⟨i, hi, hf ▸ hdeg, hxd⟩

/-- **The guard's content**: `n = 2` or odd, and for each prime `d ∣ n`, a non-constant
squarefree factor of `b`'s numerator or denominator with multiplicity not divisible by `d`. -/
lemma notPowerGuard_spec {b : Lvl 0} {n : ℕ} (hn : n ≠ 0) (hg : notPowerGuard b n = true) :
    (n = 2 ∨ n % 2 = 1) ∧ b.1.num ≠ 0 ∧ ∀ d, d.Prime → d ∣ n →
      (∃ l, Poly.squarefreeFactor b.1.num = some l ∧ ∃ i, ∃ hi : i < l.length,
        0 < l[i].natDegree ∧ (i + 1) % d ≠ 0) ∨
      (∃ l, Poly.squarefreeFactor b.1.den = some l ∧ ∃ i, ∃ hi : i < l.length,
        0 < l[i].natDegree ∧ (i + 1) % d ≠ 0) := by
  unfold notPowerGuard at hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  refine ⟨by simpa [Bool.or_eq_true, beq_iff_eq] using h1, ?_, fun d hd hdn => ?_⟩
  · split at h2
    · rename_i m₁ m₂ hm₁ hm₂
      intro h0
      unfold sqfMults at hm₁
      rw [h0] at hm₁
      simp [Poly.squarefreeFactor] at hm₁
    · cases h2
  split at h2
  · rename_i m₁ m₂ hm₁ hm₂
    rw [List.all_eq_true] at h2
    have := h2 d (List.mem_dedup.mpr ((Nat.mem_primeFactorsList hn).mpr ⟨hd, hdn⟩))
    obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp this
    simp only [ne_eq, decide_eq_true_eq] at hxd
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (sqfMults_entry hm₁ ⟨x, hx, hxd⟩)
    · exact .inr (sqfMults_entry hm₂ ⟨x, hx, hxd⟩)
  · cases h2


/-! ## X-S6 -/

section Kummer

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

local notation "ι" => algebraMap ℚ C

/-- A non-constant factor `l[i]` of Yun's factorization gives a root of multiplicity `i + 1`. -/
lemma root_of_factor {p : Poly ℚ} {l : List (Poly ℚ)} (h : Poly.squarefreeFactor p = some l)
    {i : ℕ} (hi : i < l.length) (hdeg : 0 < l[i].natDegree) :
    ∃ r : C, rootMultiplicity r ((p : ℚ[X]).map ι) = i + 1 := by
  obtain ⟨hprod, hsq, hcop⟩ := Poly.squarefreeFactor_spec h
  set L := l.map (fun a : Poly ℚ => Polynomial.map ι (CompPoly.CPolynomial.toPoly a)) with hLdef
  have hsep : ∀ a ∈ L, a.Separable := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact (PerfectField.separable_iff_squarefree.mpr (hsq a' ha')).map
  have hne : ∀ a ∈ L, a ≠ 0 := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ C).injective).mpr (hsq a' ha').ne_zero
  have hcopL : L.Pairwise fun a b => IsCoprime a b := by
    rw [hLdef, List.pairwise_map]
    exact hcop.imp fun h => h.map (mapRingHom ι)
  have hLi : L[i]'(by simpa [L] using hi) = Polynomial.map ι (CompPoly.CPolynomial.toPoly l[i]) := by
    simp [L]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (L[i]'(by simpa [L] using hi)) (by
    rw [hLi, degree_map, degree_eq_natDegree (hsq _ (List.getElem_mem _)).ne_zero,
      ← CompPoly.CPolynomial.natDegree_toPoly]
    exact_mod_cast hdeg.ne')
  refine ⟨r, ?_⟩
  have hmapl : ∀ (l' : List (Poly ℚ)) (k : ℕ),
      Polynomial.map ι (l'.mapIdx fun j a => CompPoly.CPolynomial.toPoly a ^ (j + k + 1)).prod =
      ((l'.map (fun a : Poly ℚ => Polynomial.map ι (CompPoly.CPolynomial.toPoly a))).mapIdx
        fun j a => a ^ (j + k + 1)).prod := by
    intro l'
    induction l' with
    | nil => intro k; simp
    | cons a l' ih =>
      intro k
      rw [List.map_cons, List.mapIdx_cons, List.mapIdx_cons, List.prod_cons, List.prod_cons,
        Polynomial.map_mul, Polynomial.map_pow, mapIdx_shift]
      have := ih (k + 1)
      have e : List.mapIdx (fun i a => CompPoly.CPolynomial.toPoly a ^ (i + 1 + k + 1)) l' =
          List.mapIdx (fun i a => CompPoly.CPolynomial.toPoly a ^ (i + (k + 1) + 1)) l' := by
        congr 1; funext i a; congr 1; omega
      rw [e, this]
  have hmap : ((p : ℚ[X])).map ι = Polynomial.C (ι (p : ℚ[X]).leadingCoeff) *
      (L.mapIdx fun j a => a ^ (j + 0 + 1)).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.map_mul, Polynomial.map_C, ← hmapl l 0]
  have hlc : ι (p : ℚ[X]).leadingCoeff ≠ 0 := by
    have hp0 : p ≠ 0 := by intro h0; rw [h0] at h; simp [Poly.squarefreeFactor] at h
    have hp0' : (p : ℚ[X]) ≠ 0 := fun h0 => hp0 ((CompPoly.CPolynomial.toPoly_eq_zero_iff _).mp h0)
    exact (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hp0')
  rw [hmap, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hlc)
      (prod_mapIdx_ne_zero L 0 hne)), rootMultiplicity_C, zero_add,
    rootMult_prod_at r L 0 hsep hcopL hne i (by simpa [L] using hi) hr]

lemma eval₂_rat_X (p : ℚ[X]) :
    p.eval₂ (algebraMap ℚ (RatFunc C)) RatFunc.X =
      algebraMap C[X] (RatFunc C) (p.map ι) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k a =>
    rw [eval₂_monomial, Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X, eq_ratCast, eq_ratCast, map_ratCast]

/-- `φ : ℚ(x) → C(x)` with `φ x = x` is `num(x)/den(x)`. -/
lemma phi_eq (φ : Lvl 0 →+* RatFunc C) (hφ : φ (Lvl.x 0) = RatFunc.X) (c : Lvl 0) :
    φ c = algebraMap C[X] (RatFunc C) ((c.1.num : ℚ[X]).map ι) /
      algebraMap C[X] (RatFunc C) ((c.1.den : ℚ[X]).map ι) := by
  have h := hom_frac (K := ℚ) φ c
  have hC : ∀ ψ : Frac ℚ →+* RatFunc C, ψ.comp Frac.C = algebraMap ℚ (RatFunc C) :=
    fun ψ => RingHom.ext_rat _ _
  have hX : φ (Frac.X : Frac ℚ) = RatFunc.X := hφ
  erw [hC, hX, eval₂_rat_X, eval₂_rat_X] at h
  exact h

end Kummer

end Risch.NLM.Core

namespace Risch.NLM

open Risch Polynomial Core

universe u

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

/-- **X-S6. The guard gives irreducibility** of `1 − b·tⁿ` over `C(x)`, `C` algebraically
closed (Capelli), for the image of `b` under any ring hom `φ : ℚ(x) → C(x)` with `φ x = x`. -/
theorem notPowerGuard_irreducible (b : Lvl 0) (n : ℕ) (hn : 2 ≤ n)
    (hg : notPowerGuard b n = true) (φ : Lvl 0 →+* RatFunc C) (hφ : φ (Lvl.x 0) = RatFunc.X) :
    Irreducible (1 - Polynomial.C (φ b) * X ^ n : (RatFunc C)[X]) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hn2, hnum, hprime⟩ := notPowerGuard_spec hn0 hg
  set ι := algebraMap ℚ C
  set N := ((b.1.num : ℚ[X])).map ι
  set Dn := ((b.1.den : ℚ[X])).map ι
  have hN : N ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr
    (fun h0 => hnum ((CompPoly.CPolynomial.toPoly_eq_zero_iff _).mp h0))
  have hD : Dn ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (Exp.OracleSpec.monic_den b).ne_zero
  have hcop : IsCoprime N Dn := (Exp.OracleSpec.isCoprime_num_den b).map (mapRingHom ι)
  have hb : φ b = algebraMap C[X] (RatFunc C) N / algebraMap C[X] (RatFunc C) Dn := phi_eq φ hφ b
  have hι := RatFunc.algebraMap_injective C
  have hne : ∀ p : C[X], p ≠ 0 → algebraMap C[X] (RatFunc C) p ≠ 0 := fun p hp => by
    rw [Ne, ← map_zero (algebraMap C[X] (RatFunc C))]; exact hι.ne hp
  have hb0 : φ b ≠ 0 := by rw [hb]; exact div_ne_zero (hne N hN) (hne Dn hD)
  -- `φ b` is not a `d`-th power, nor is its inverse
  have hnp : ∀ d, d.Prime → d ∣ n → ∀ g : RatFunc C, g ^ d ≠ (φ b)⁻¹ := by
    intro d hd hdn g hg'
    have hpow : (g⁻¹) ^ d = φ b := by rw [inv_pow, hg', inv_inv]
    rcases hprime d hd hdn with ⟨l, hl, i, hi, hdeg, hmod⟩ | ⟨l, hl, i, hi, hdeg, hmod⟩
    · obtain ⟨r, hr⟩ := root_of_factor (C := C) hl hi hdeg
      have hroot : N.IsRoot r := (rootMultiplicity_pos hN).mp (by rw [hr]; omega)
      exact not_dpow hN hD hd.pos (fun h' => hmod (Nat.mod_eq_zero_of_dvd h'))
        (.inl ⟨hr, rootMultiplicity_eq_zero
          (not_root_of_coprime hcop hroot)⟩) g⁻¹ (hpow.trans hb)
    · obtain ⟨r, hr⟩ := root_of_factor (C := C) hl hi hdeg
      have hroot : Dn.IsRoot r := (rootMultiplicity_pos hD).mp (by rw [hr]; omega)
      exact not_dpow hN hD hd.pos (fun h' => hmod (Nat.mod_eq_zero_of_dvd h'))
        (.inr ⟨rootMultiplicity_eq_zero (not_root_of_coprime hcop.symm hroot), hr⟩) g⁻¹
        (hpow.trans hb)
  -- Kummer: `Xⁿ − (φ b)⁻¹` is irreducible
  have hirr : Irreducible (X ^ n - Polynomial.C (φ b)⁻¹ : (RatFunc C)[X]) := by
    rcases hn2 with rfl | hodd
    · exact X_pow_sub_C_irreducible_of_prime Nat.prime_two (hnp 2 Nat.prime_two dvd_rfl)
    · exact (X_pow_sub_C_irreducible_iff_forall_prime_of_odd (Nat.odd_iff.mpr hodd)).mpr
        (fun p hp hpn g => hnp p hp hpn g)
  have heq : (1 - Polynomial.C (φ b) * X ^ n : (RatFunc C)[X]) =
      Polynomial.C (-(φ b)) * (X ^ n - Polynomial.C (φ b)⁻¹) := by
    have e : Polynomial.C (-(φ b)) * (X ^ n - Polynomial.C (φ b)⁻¹) =
        -(Polynomial.C (φ b) * X ^ n) + Polynomial.C ((φ b) * (φ b)⁻¹) := by
      rw [Polynomial.C_neg, Polynomial.C_mul]; ring
    rw [e, mul_inv_cancel₀ hb0, Polynomial.C_1]
    ring
  rw [heq]
  exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (neg_ne_zero.mpr hb0).isUnit)).mpr hirr

end Risch.NLM
