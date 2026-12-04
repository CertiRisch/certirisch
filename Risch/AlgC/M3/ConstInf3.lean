import Risch.AlgC.M3.Coord3
import Risch.AlgC.M3.BiInfMax
import Risch.AlgC.M3.PlaceInf3
import Risch.AlgC.M2.RB.DescKConst

/-!
# ADR 0060 stage S3: elements without poles are constants, on K1 (`const_of_noPoles3`)

**Cyclic-specific.** `t = Σₖ bₖ(x)·yᵏ` (`coord_poly3`). At the place of `exists_dplace_inf3'` with
`u = θ` (`θᵍ = ℓ`, `x ↦ T^{−e}`, `y ↦ T^{−d'}·powN(P)`), the term `k` is `T^{−d'(k mod e)}·powN(Hₖ)`, so the
coefficient at `e·j − d'·r` collects the terms with `k ≡ r (mod e)` (`gcd(e, d') = 1`). The top coefficient of
a class is `w₀ʳ·Q(θ)` with `Q` a nonzero polynomial of degree `< g`; it vanishes at all `g` roots of
`θᵍ = ℓ` unless the class is `k = 0` with a constant coefficient.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

local notation "Tl" => (Risch.Hyp.T : LaurentSeries Ck)

lemma invT_pow (N : ℕ) : (Tl⁻¹) ^ N = HahnSeries.single (-(N : ℤ)) (1 : Ck) := by
  have hT : Tl = HahnSeries.single (1 : ℤ) (1 : Ck) := rfl
  have hinv : Tl⁻¹ = HahnSeries.single (-1 : ℤ) (1 : Ck) := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [hT, HahnSeries.single_mul_single]; simp
  rw [hinv, HahnSeries.single_pow, one_pow]; congr 1; ring

lemma coeff_invT_mul (N : ℕ) (X : LaurentSeries Ck) (j : ℤ) : ((Tl⁻¹) ^ N * X).coeff j = X.coeff (j + N) := by
  rw [invT_pow]
  have := HahnSeries.coeff_single_mul_add (r := (1 : Ck)) (x := X) (a := j + N) (b := -(N : ℤ))
  rw [show j + (N : ℤ) + -(N : ℤ) = j by ring, one_mul] at this
  exact this

lemma aeval_invT (p : Ck[X]) :
    aeval (Tl⁻¹) p = (Tl⁻¹) ^ p.natDegree * HahnSeries.ofPowerSeries ℤ Ck ((p.reverse : Ck[X]) : PowerSeries Ck) := by
  have hT0 : Tl ≠ 0 := Risch.Hyp.T_ne_zero
  letI : Invertible (Tl⁻¹) := invertibleOfNonzero (inv_ne_zero hT0)
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap Ck (LaurentSeries Ck)) (Tl⁻¹) p
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, ← h, mul_comm, ← Risch.Hyp.kap_eq]
  rfl

lemma powN_invT {e : ℕ} (he : 0 < e) : Risch.Super.powN he (Tl⁻¹) = (Tl⁻¹) ^ e := by
  rw [map_inv₀, Risch.Super.powN_T, inv_pow]

lemma powN_aeval {e : ℕ} (he : 0 < e) (z : LaurentSeries Ck) (p : Ck[X]) :
    Risch.Super.powN he (aeval z p) = aeval (Risch.Super.powN he z) p := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
  congr 1
  ext c : 1
  simp only [RingHom.comp_apply, Risch.Super.powN_algebraMap]

/-- Two residues mod `e` whose `d'`-multiples agree mod `e` are equal (`gcd(e, d') = 1`). -/
lemma eq_of_dvd_shift {e d' a b : ℕ} (hcop : Nat.Coprime e d') (ha : a < e) (hb : b < e) (j : ℤ)
    (h : (e : ℤ) ∣ e * j - d' * b + d' * a) : a = b := by
  have h1 : (e : ℤ) ∣ (d' : ℤ) * ((a : ℤ) - b) := by
    have : (d' : ℤ) * ((a : ℤ) - b) = (e * j - d' * b + d' * a) - e * j := by ring
    rw [this]; exact dvd_sub h (dvd_mul_right _ _)
  have hg : Int.gcd (e : ℤ) (d' : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  have h2 : (e : ℤ) ∣ (a : ℤ) - b := Int.dvd_of_dvd_mul_right_of_gcd_one h1 hg
  have h3 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by omega)
  omega

section Curve

variable {L : Type} [Field L] [Differential L] [Algebra Ck L] [CharZero L] {inp : AlgInput}

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ Ck

lemma phi_aeval (q : DPlace Ck L) (z : L) (p : Ck[X]) : q.φ (aeval z p) = aeval (q.φ z) p := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
  congr 1
  ext c : 1
  simp only [RingHom.comp_apply, q.φ_C, Risch.GCInt.C_eq_algebraMap']

/-- **The term `bₖ(x)·yᵏ` at a place at infinity:** `T^{−d'(k mod e)}·powN(T^{−Nₖ}·Zₖ)`. -/
lemma term_eq {e d' : ℕ} (he : 0 < e) (q : DPlace Ck L) (R : AlgReal inp Ck L) (P : PowerSeries Ck)
    (hx : q.φ R.x = (Tl⁻¹) ^ e) (hy : q.φ R.y = (Tl⁻¹) ^ d' * Risch.Super.powN he (ofPS P)) (p : Ck[X]) (k : ℕ) :
    q.φ (aeval R.x p * R.y ^ k) = (Tl⁻¹) ^ (d' * (k % e)) *
      Risch.Super.powN he ((Tl⁻¹) ^ (p.natDegree + d' * (k / e)) * ofPS (((p.reverse : Ck[X]) : PowerSeries Ck) * P ^ k)) := by
  have hk : d' * k = d' * (k % e) + e * (d' * (k / e)) := by
    have := Nat.mod_add_div k e
    calc d' * k = d' * (k % e + e * (k / e)) := by rw [this]
      _ = _ := by ring
  have hY : ((Tl⁻¹) ^ d' * Risch.Super.powN he (ofPS P)) ^ k =
      (Tl⁻¹) ^ (d' * (k % e)) * Risch.Super.powN he ((Tl⁻¹) ^ (d' * (k / e)) * (ofPS P) ^ k) := by
    rw [mul_pow, ← pow_mul, hk, pow_add, map_mul, map_pow, map_pow, powN_invT, ← pow_mul]; ring
  rw [map_mul, map_pow, phi_aeval, hx, hy, hY, ← powN_invT he, ← powN_aeval, aeval_invT]
  simp only [map_mul, map_pow, pow_add]
  ring

/-- **The coefficient at `e·j − d'·r` collects the class `k ≡ r (mod e)`.** -/
lemma coeff_class_inf {e d' n : ℕ} (he : 0 < e) (hcop : Nat.Coprime e d') (q : DPlace Ck L) (R : AlgReal inp Ck L)
    (P : PowerSeries Ck) (hx : q.φ R.x = (Tl⁻¹) ^ e) (hy : q.φ R.y = (Tl⁻¹) ^ d' * Risch.Super.powN he (ofPS P))
    (b : Fin n → Ck[X]) {r0 : ℕ} (hr0 : r0 < e) (j : ℤ) :
    (q.φ (∑ k : Fin n, aeval R.x (b k) * R.y ^ (k : ℕ))).coeff (e * j - d' * r0) =
      ∑ k : Fin n, if (k : ℕ) % e = r0 then
        ((Tl⁻¹) ^ ((b k).natDegree + d' * ((k : ℕ) / e)) *
          ofPS ((((b k).reverse : Ck[X]) : PowerSeries Ck) * P ^ (k : ℕ))).coeff j else 0 := by
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [term_eq he q R P hx hy, coeff_invT_mul]
  split_ifs with hk
  · rw [hk, show (e : ℤ) * j - (d' : ℤ) * (r0 : ℤ) + ((d' * r0 : ℕ) : ℤ) = (e : ℤ) * j by push_cast; ring,
      Risch.Super.powN_coeff_mul]
  · apply Risch.Super.powN_coeff_not_dvd
    intro hdvd
    apply hk
    refine eq_of_dvd_shift hcop (Nat.mod_lt _ he) hr0 j ?_
    push_cast at hdvd ⊢
    exact hdvd

/-- The coefficients of `T^{−N}·Z` (`Z` a power series). -/
lemma coeff_invT_ofPS (N : ℕ) (Z : PowerSeries Ck) (j : ℤ) :
    ((Tl⁻¹) ^ N * ofPS Z).coeff j = if j + N < 0 then 0 else PowerSeries.coeff (j + N).toNat Z := by
  rw [coeff_invT_mul]
  split_ifs with h
  · exact Risch.GC.coeff_ofPS_neg Z h
  · have : j + N = ((j + N).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [this, Risch.GC.coeff_ofPS_nat, Int.toNat_natCast]

/-- **An element of `L` without poles is a constant** (K1; cyclic-specific). -/
theorem const_of_noPoles3 [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true) (R : AlgReal inp Ck L)
    (t : L) (ht : ∀ q : DPlace Ck L, 0 ≤ (q.φ t).order) : ∃ c : Ck, t = algebraMap Ck L c := by
  classical
  obtain ⟨b, hb⟩ := coord_poly3 hS R t (fun q _ => ht q)
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hS
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  obtain ⟨n, hn⟩ : ∃ n, n = inp.C.n := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = T.natDegree := ⟨_, rfl⟩
  have hg0 : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd n d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n / g := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = d / g := ⟨_, rfl⟩
  have heg : e * g = n := by rw [he, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have hdg : d' * g = d := by rw [hd', hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have hgpos : 0 < g := hg ▸ hg0
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  have hd'1 : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdg; omega
  have hcop : Nat.Coprime e d' := by rw [he, hd', hg]; exact Nat.coprime_div_gcd_div_gcd hg0
  have hℓ : algebraMap ℚ Ck T.leadingCoeff ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ Ck).injective, CPolynomial.leadingCoeff_toPoly,
      Polynomial.leadingCoeff_eq_zero]
    intro h0; have := congrArg Polynomial.natDegree h0
    rw [← CPolynomial.natDegree_toPoly, Polynomial.natDegree_zero] at this; omega
  -- the places at infinity
  have hplace : ∀ θ : Ck, θ ^ g = algebraMap ℚ Ck T.leadingCoeff → ∃ (q : DPlace Ck L) (w₀ : Ck) (P : PowerSeries Ck)
      (he' : 0 < e), w₀ ^ e = θ ∧ w₀ ≠ 0 ∧ PowerSeries.constantCoeff P = w₀ ∧ q.φ R.x = (Tl⁻¹) ^ e ∧
        q.φ R.y = (Tl⁻¹) ^ d' * Risch.Super.powN he' (ofPS P) := by
    intro θ hθ
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq θ he0
    have hw₀n : w₀ ^ inp.C.n = algebraMap ℚ Ck T.leadingCoeff := by rw [← hn, ← heg, pow_mul, hw₀, hθ]
    have hw0 : w₀ ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hw₀n; exact hℓ hw₀n.symm
    obtain ⟨q, -, -, hqx, he', P, hP0, hqy⟩ := exists_dplace_inf3' hS hT R w₀ hw₀n
    subst he hd' hg hd hn
    exact ⟨q, w₀, P, he', hw₀, hw0, hP0, hqx, hqy⟩
  -- a class `r0` with top weight `M` and `0 < M ∨ 0 < r0` is impossible
  have hA : ∀ r0 < e, ∀ M : ℕ, (∀ k : Fin inp.C.n, b k ≠ 0 → (k : ℕ) % e = r0 →
      (b k).natDegree + d' * ((k : ℕ) / e) ≤ M) → ∀ k₁ : Fin inp.C.n, b k₁ ≠ 0 → (k₁ : ℕ) % e = r0 →
      (b k₁).natDegree + d' * ((k₁ : ℕ) / e) = M → (0 < M ∨ 0 < r0) → False := by
    intro r0 hr0 M hle k₁ hk₁ hk₁r hk₁M hpos
    set A := Finset.univ.filter (fun k : Fin inp.C.n => b k ≠ 0 ∧ (k : ℕ) % e = r0 ∧
      (b k).natDegree + d' * ((k : ℕ) / e) = M) with hAdef
    set Q : Ck[X] := ∑ k ∈ A, Polynomial.C (b k).leadingCoeff * X ^ ((k : ℕ) / e) with hQ
    have hk₁A : k₁ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₁, hk₁r, hk₁M⟩
    have hinjA : ∀ k ∈ A, (k : ℕ) / e = (k₁ : ℕ) / e → k = k₁ := by
      intro k hk h
      have hk' := (Finset.mem_filter.1 hk).2.2.1
      apply Fin.ext
      rw [← Nat.mod_add_div (k : ℕ) e, ← Nat.mod_add_div (k₁ : ℕ) e, hk', hk₁r, h]
    have hQc : Q.coeff ((k₁ : ℕ) / e) = (b k₁).leadingCoeff := by
      rw [hQ, Polynomial.finsetSum_coeff, Finset.sum_eq_single k₁]
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro k hk hne
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro h; exact hne (hinjA k hk h.symm)
      · intro h; exact absurd hk₁A h
    have hQ0 : Q ≠ 0 := fun h0 => by
      rw [h0, Polynomial.coeff_zero] at hQc; exact (Polynomial.leadingCoeff_ne_zero.2 hk₁) hQc.symm
    have hQdeg : Q.natDegree < g := by
      have : Q.natDegree ≤ g - 1 := by
        rw [hQ]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro k _
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have hk : (k : ℕ) < g * e := by rw [mul_comm, heg, hn]; exact k.2
        have := (Nat.div_lt_iff_lt_mul he0).2 hk
        omega
      omega
    -- every `g`-th root of `ℓ` kills `Q`
    have hev : ∀ θ : Ck, θ ^ g = algebraMap ℚ Ck T.leadingCoeff → Q.eval θ = 0 := by
      intro θ hθ
      obtain ⟨q, w₀, P, he', hw₀, hw0, hP0, hqx, hqy⟩ := hplace θ hθ
      have hc := coeff_class_inf he' hcop q R P hqx hqy b hr0 (-(M : ℤ))
      rw [← hb] at hc
      have hneg : (e : ℤ) * (-(M : ℤ)) - d' * r0 < 0 := by
        have h1 : (0 : ℤ) ≤ (e : ℤ) * M := by positivity
        have h2 : (0 : ℤ) ≤ (d' : ℤ) * r0 := by positivity
        rcases hpos with h | h
        · have : (1 : ℤ) ≤ M := by exact_mod_cast h
          have : (1 : ℤ) ≤ e := by exact_mod_cast he0
          nlinarith
        · have : (1 : ℤ) ≤ r0 := by exact_mod_cast h
          have : (1 : ℤ) ≤ d' := by exact_mod_cast hd'1
          nlinarith
      have hz : (q.φ t).coeff ((e : ℤ) * (-(M : ℤ)) - d' * r0) = 0 := by
        by_cases ht0 : q.φ t = 0
        · rw [ht0, HahnSeries.coeff_zero]
        · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hneg (ht q))
      rw [hz] at hc
      have hterm : ∀ k : Fin inp.C.n, (if (k : ℕ) % e = r0 then
          ((Tl⁻¹) ^ ((b k).natDegree + d' * ((k : ℕ) / e)) *
            ofPS ((((b k).reverse : Ck[X]) : PowerSeries Ck) * P ^ (k : ℕ))).coeff (-(M : ℤ)) else 0) =
          if k ∈ A then (b k).leadingCoeff * (w₀ ^ r0 * θ ^ ((k : ℕ) / e)) else 0 := by
        intro k
        by_cases hkr : (k : ℕ) % e = r0
        · rw [if_pos hkr, coeff_invT_ofPS]
          by_cases hbk : b k = 0
          · have hkA : k ∉ A := fun h => (Finset.mem_filter.1 h).2.1 hbk
            rw [if_neg hkA, hbk, Polynomial.reverse_zero, Polynomial.coe_zero, zero_mul, map_zero]
            split_ifs <;> simp
          · have hle' := hle k hbk hkr
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · have hkA : k ∉ A := fun h => by have := (Finset.mem_filter.1 h).2.2.2; omega
              have h' : ((((b k).natDegree + d' * ((k : ℕ) / e) : ℕ) : ℤ)) < (M : ℤ) := by exact_mod_cast hlt
              rw [if_neg hkA, if_pos (by linarith)]
            · have hkA : k ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hbk, hkr, heq⟩
              have h0 : (-(M : ℤ) + (((b k).natDegree + d' * ((k : ℕ) / e) : ℕ) : ℤ)) = 0 := by
                rw [heq]; ring
              rw [if_pos hkA, if_neg (by rw [h0]; exact lt_irrefl 0), h0, Int.toNat_zero,
                PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, hP0, Risch.Hyp.ofPS_coe_constantCoeff,
                Polynomial.coeff_zero_reverse]
              congr 1
              rw [← hw₀, ← pow_mul, ← pow_add, ← hkr, Nat.mod_add_div]
        · rw [if_neg hkr, if_neg (fun h => hkr (Finset.mem_filter.1 h).2.2.1)]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_mem, Finset.univ_inter] at hc
      have hQe : Q.eval θ = ∑ k ∈ A, (b k).leadingCoeff * θ ^ ((k : ℕ) / e) := by
        rw [hQ, Polynomial.eval_finset_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X]
      have hc' : w₀ ^ r0 * Q.eval θ = 0 := by
        rw [hQe, Finset.mul_sum, hc]
        exact Finset.sum_congr rfl fun k _ => by ring
      exact (mul_eq_zero.1 hc').resolve_left (pow_ne_zero _ hw0)
    have hnd := nthRoots_facts' hgpos hℓ
    apply hQ0
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      (nthRoots g (algebraMap ℚ Ck T.leadingCoeff)).toFinset
    · intro θ hθ
      exact hev θ ((Polynomial.mem_nthRoots hgpos).1 (Multiset.mem_toFinset.1 hθ))
    · rw [Multiset.toFinset_card_of_nodup hnd.1, hnd.2]; exact hQdeg
  -- so only `b₀` survives, and it is a constant
  have hall : ∀ k : Fin inp.C.n, b k ≠ 0 → (k : ℕ) = 0 ∧ (b k).natDegree = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨kb, hkb, hbad⟩ := hcon
    set S := Finset.univ.filter (fun k : Fin inp.C.n => b k ≠ 0) with hSdef
    have hSne : S.Nonempty := ⟨kb, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkb⟩⟩
    obtain ⟨ks, hksS, hmax⟩ := S.exists_max_image (fun k => (b k).natDegree + d' * ((k : ℕ) / e)) hSne
    have hks := (Finset.mem_filter.1 hksS).2
    by_cases hM : 0 < (b ks).natDegree + d' * ((ks : ℕ) / e)
    · exact hA ((ks : ℕ) % e) (Nat.mod_lt _ he0) _
        (fun k hk _ => hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)) ks hks rfl rfl (Or.inl hM)
    · have h0 : ∀ k, b k ≠ 0 → (b k).natDegree + d' * ((k : ℕ) / e) = 0 := fun k hk => by
        have := hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩); omega
      have hkb0 := h0 kb hkb
      have hdeg0 : (b kb).natDegree = 0 := by omega
      have hdiv0 : (kb : ℕ) / e = 0 := by
        have h1 : d' * ((kb : ℕ) / e) = 0 := by omega
        rcases Nat.mul_eq_zero.1 h1 with h | h
        · omega
        · exact h
      have hkbne : (kb : ℕ) ≠ 0 := fun h => hbad h hdeg0
      have hklt : (kb : ℕ) < e := by
        by_contra hge; push Not at hge
        have := Nat.div_pos hge he0; omega
      exact hA ((kb : ℕ) % e) (Nat.mod_lt _ he0) 0 (fun k hk _ => by have := h0 k hk; omega) kb hkb rfl hkb0
        (Or.inr (by rw [Nat.mod_eq_of_lt hklt]; omega))
  have hn0 : 0 < inp.C.n := by omega
  refine ⟨(b ⟨0, hn0⟩).coeff 0, ?_⟩
  rw [hb, Finset.sum_eq_single (⟨0, hn0⟩ : Fin inp.C.n)]
  · by_cases h0 : b ⟨0, hn0⟩ = 0
    · simp [h0]
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (hall _ h0).2, aeval_C]; simp
  · intro k _ hk
    by_cases hbk : b k = 0
    · rw [hbk, map_zero, zero_mul]
    · exact absurd (Fin.ext (hall k hbk).1) hk
  · intro h; exact absurd (Finset.mem_univ _) h

end Curve

end Risch.AlgC.M3
