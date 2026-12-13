import Risch.GC.R2Prod

/-!
# C1: specifications of the Round-2 producer's helpers (ADR 0065 §11.4, P1 and P3)

* A1–A2: `gcdB` returns a monic gcd with its Bézout coefficients;
* A3: `sqfree` (characteristic 0) is a monic squarefree polynomial coprime to its derivative whose powers absorb `Δ`;
* A4–A5: `splitAW` and `expOf` give (c2)'s `disc = a·w`, `a ∣ pᵉ`, `w` coprime to `p`;
* P3: `stopPR` gives (c5)'s `ΨΦ = 1 + p·R`.
-/

namespace Risch.GC.R2

open CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K]

lemma toPoly_div' (p q : Poly K) : (p / q).toPoly = p.toPoly / q.toPoly := div_toPoly_eq_div _ _

theorem xg_spec (a b : Poly K) :
    ∀ (fuel : ℕ) (r₀ r₁ s₀ s₁ t₀ t₁ : Poly K), s₀ * a + t₀ * b = r₀ → s₁ * a + t₁ * b = r₁ →
      r₁.toPoly.degree < fuel →
      (xg fuel r₀ r₁ s₀ s₁ t₀ t₁).2.1 * a + (xg fuel r₀ r₁ s₀ s₁ t₀ t₁).2.2 * b =
          (xg fuel r₀ r₁ s₀ s₁ t₀ t₁).1 ∧
        Associated (xg fuel r₀ r₁ s₀ s₁ t₀ t₁).1.toPoly (EuclideanDomain.gcd r₀.toPoly r₁.toPoly)
  | 0, r₀, r₁, s₀, s₁, t₀, t₁, h0, _, hf => by
    have hq : r₁ = 0 := (toPoly_eq_zero_iff r₁).mp
      (Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hf))
    subst hq
    refine ⟨h0, ?_⟩
    rw [xg, toPoly_zero, EuclideanDomain.gcd_zero_right]
  | f + 1, r₀, r₁, s₀, s₁, t₀, t₁, h0, h1, hf => by
    by_cases hr : r₁ = 0
    · subst hr
      simp only [xg, ite_true]
      refine ⟨h0, ?_⟩
      rw [toPoly_zero, EuclideanDomain.gcd_zero_right]
    · have hrp : r₁.toPoly ≠ 0 := (toPoly_eq_zero_iff r₁).not.mpr hr
      simp only [xg, hr, ite_false]
      have hmod : (r₀ - r₀ / r₁ * r₁).toPoly = r₀.toPoly % r₁.toPoly := by
        rw [toPoly_sub, toPoly_mul, toPoly_div', EuclideanDomain.mod_eq_sub_mul_div, mul_comm]
      have h2 : (s₀ - r₀ / r₁ * s₁) * a + (t₀ - r₀ / r₁ * t₁) * b = r₀ - r₀ / r₁ * r₁ := by
        rw [← h0, ← h1]; ring
      have hf' : (r₀ - r₀ / r₁ * r₁).toPoly.degree < f := by
        rw [hmod]
        exact lt_of_lt_of_le (Polynomial.degree_mod_lt _ hrp) (Order.le_of_lt_succ hf)
      obtain ⟨hb, ha⟩ := xg_spec a b f _ _ _ _ _ _ h1 h2 hf'
      refine ⟨hb, ha.trans ?_⟩
      rw [hmod]
      refine associated_of_dvd_dvd ?_ ?_
      · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_left _ _)
        exact (EuclideanDomain.dvd_mod_iff (EuclideanDomain.gcd_dvd_left _ _)).mp
          (EuclideanDomain.gcd_dvd_right _ _)
      · refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) ?_
        exact (EuclideanDomain.dvd_mod_iff (EuclideanDomain.gcd_dvd_right _ _)).mpr
          (EuclideanDomain.gcd_dvd_left _ _)

lemma gcdB_fuel (a b : Poly K) : b.toPoly.degree < ((a.natDegree + b.natDegree + 2 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
  rw [← natDegree_toPoly]
  exact_mod_cast (by omega)

lemma gcdB_raw (a b : Poly K) :
    let x := xg (a.natDegree + b.natDegree + 2) a b 1 0 0 1
    x.2.1 * a + x.2.2 * b = x.1 ∧ Associated x.1.toPoly (EuclideanDomain.gcd a.toPoly b.toPoly) :=
  xg_spec a b _ a b 1 0 0 1 (by ring) (by ring) (gcdB_fuel a b)

/-- **A1.** `gcdB a b = (g, s, t)`: `s·a + t·b = g`, `g` is associated to `gcd(a, b)` (so it divides both and every
common divisor divides it), and `g` is monic unless `a = b = 0`. -/
theorem gcdB_spec (a b : Poly K) :
    (gcdB a b).2.1 * a + (gcdB a b).2.2 * b = (gcdB a b).1 ∧
      Associated (gcdB a b).1.toPoly (EuclideanDomain.gcd a.toPoly b.toPoly) ∧
      ((a ≠ 0 ∨ b ≠ 0) → (gcdB a b).1.toPoly.Monic) := by
  obtain ⟨hbez, hass⟩ := gcdB_raw a b
  set x := xg (a.natDegree + b.natDegree + 2) a b 1 0 0 1 with hx
  have hgcd0 : x.1 = 0 → a = 0 ∧ b = 0 := by
    intro h0
    rw [h0, toPoly_zero] at hass
    have := EuclideanDomain.gcd_eq_zero_iff.mp (associated_zero_iff_eq_zero _ |>.mp hass.symm)
    exact ⟨(toPoly_eq_zero_iff a).mp this.1, (toPoly_eq_zero_iff b).mp this.2⟩
  unfold gcdB
  rw [← hx]
  by_cases h0 : x.1 = 0
  · obtain ⟨ha, hb⟩ := hgcd0 h0
    simp only [h0, ite_true]
    refine ⟨by ring, ?_, fun h => by rcases h with h | h <;> contradiction⟩
    rw [toPoly_zero, ha, hb, toPoly_zero, EuclideanDomain.gcd_zero_left]
  · simp only [h0, ite_false]
    have hxp : x.1.toPoly ≠ 0 := (toPoly_eq_zero_iff _).not.mpr h0
    have hc : (x.1.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (by
      rw [leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hxp)
    refine ⟨by rw [← hbez]; ring, ?_, fun _ => ?_⟩
    · rw [toPoly_mul, C_toPoly]
      exact (associated_mul_unit_left _ _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))).trans hass
    · rw [Polynomial.Monic, toPoly_mul, C_toPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        ← leadingCoeff_toPoly]
      exact mul_inv_cancel₀ (by rw [leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hxp)

lemma gcdB_dvd_left (a b : Poly K) : (gcdB a b).1.toPoly ∣ a.toPoly :=
  (gcdB_spec a b).2.1.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)

lemma gcdB_dvd_right (a b : Poly K) : (gcdB a b).1.toPoly ∣ b.toPoly :=
  (gcdB_spec a b).2.1.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)

lemma dvd_gcdB {a b : Poly K} {d : Polynomial K} (ha : d ∣ a.toPoly) (hb : d ∣ b.toPoly) :
    d ∣ (gcdB a b).1.toPoly :=
  (EuclideanDomain.dvd_gcd ha hb).trans (gcdB_spec a b).2.1.symm.dvd

/-- **A2.** A constant `gcdB` is `1`, so the Bézout pair sums to `1`. -/
theorem gcdB_eq_one {a b : Poly K} (hdeg : (gcdB a b).1.natDegree = 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    (gcdB a b).1 = 1 := by
  apply toPoly_injective
  have hm := (gcdB_spec a b).2.2 hab
  have hd : (gcdB a b).1.toPoly.natDegree = 0 := by rw [← natDegree_toPoly]; exact hdeg
  rw [toPoly_one, Polynomial.eq_C_of_natDegree_eq_zero hd]
  have : (gcdB a b).1.toPoly.coeff 0 = 1 := by
    have := hm.leadingCoeff
    rwa [Polynomial.leadingCoeff, hd] at this
  rw [this, map_one]

theorem gcdB_bezout_one {a b : Poly K} (hdeg : (gcdB a b).1.natDegree = 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    (gcdB a b).2.1 * a + (gcdB a b).2.2 * b = 1 := by
  rw [(gcdB_spec a b).1, gcdB_eq_one hdeg hab]

/-! ## A3: the squarefree part (characteristic 0) -/

/-- In characteristic 0, a prime dividing `D` divides `D / gcd(D, D′)`. -/
lemma prime_dvd_div_gcd [CharZero K] {D π g q : Polynomial K} (hD : D ≠ 0) (hπ : Prime π) (hπD : π ∣ D)
    (hg : g ∣ Polynomial.derivative D) (hq : D = q * g) : π ∣ q := by
  classical
  by_contra hπq
  have hπdeg : 1 ≤ π.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hπ.irreducible)
  have hex : ∃ k, ¬ π ^ (k + 1) ∣ D := by
    refine ⟨D.natDegree, fun h => ?_⟩
    have hdeg := Polynomial.natDegree_le_of_dvd h hD
    rw [Polynomial.natDegree_pow] at hdeg
    nlinarith
  set k := Nat.find hex with hkdef
  have hk1 : ¬ π ^ (k + 1) ∣ D := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h0 => hk1 (by rw [h0, zero_add, pow_one]; exact hπD)
  have hkD : π ^ k ∣ D := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    rw [not_not, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
    exact this
  obtain ⟨u, hu⟩ := hkD
  have hπu : ¬ π ∣ u := fun h => hk1 (by rw [hu, pow_succ]; exact mul_dvd_mul_left _ h)
  have hgk : π ^ k ∣ g := hπ.pow_dvd_of_dvd_mul_left k hπq (by rw [← hq, hu]; exact dvd_mul_right _ _)
  have hdk : π ^ k ∣ Polynomial.derivative D := hgk.trans hg
  rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow] at hdk
  have h1 : π ^ k ∣ Polynomial.C (k : K) * π ^ (k - 1) * Polynomial.derivative π * u :=
    (dvd_add_left (dvd_mul_right _ _)).1 hdk
  have h2 : π ^ (k - 1) * π ∣ π ^ (k - 1) * (Polynomial.C (k : K) * Polynomial.derivative π * u) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
    convert h1 using 1; ring
  have h3 := (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).1 h2
  rcases hπ.dvd_or_dvd h3 with h4 | h4
  · rcases hπ.dvd_or_dvd h4 with h5 | h5
    · have hu' : IsUnit (Polynomial.C (k : K)) :=
        Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hk0))
      exact hπ.not_unit (isUnit_of_dvd_unit h5 hu')
    · have hd0 : Polynomial.derivative π ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h0
        omega
      have := Polynomial.natDegree_le_of_dvd h5 hd0
      have := Polynomial.natDegree_derivative_lt (p := π) (by omega)
      omega
  · exact hπu h4

/-- **A3.** In characteristic 0, `sqfree Δ` is monic, squarefree, coprime to its derivative, and a power of it is
divisible by `Δ`. -/
theorem sqfree_spec [CharZero K] {Δ : Poly K} (hΔ : Δ ≠ 0) :
    Squarefree (sqfree Δ).toPoly ∧ (sqfree Δ).toPoly.Monic ∧ (∃ m, Δ.toPoly ∣ (sqfree Δ).toPoly ^ m) ∧
      (gcdB (sqfree Δ) (CPolynomial.derivative (sqfree Δ))).1.natDegree = 0 := by
  classical
  set g := (gcdB Δ (CPolynomial.derivative Δ)).1 with hgdef
  set D := Δ.toPoly with hDdef
  have hD0 : D ≠ 0 := (toPoly_eq_zero_iff _).not.mpr hΔ
  have hGD : g.toPoly ∣ D := gcdB_dvd_left _ _
  have hGD' : g.toPoly ∣ Polynomial.derivative D := by
    rw [hDdef, ← derivative_toPoly]; exact gcdB_dvd_right _ _
  have hG0 : g.toPoly ≠ 0 := fun h => hD0 (zero_dvd_iff.mp (h ▸ hGD))
  set q := Δ / g with hqdef
  have hQ : q.toPoly = D / g.toPoly := toPoly_div' _ _
  have hDQ : D = q.toPoly * g.toPoly := by
    rw [hQ, mul_comm]; exact (EuclideanDomain.mul_div_cancel' hG0 hGD).symm
  have hQ0 : q.toPoly ≠ 0 := fun h => hD0 (by rw [hDQ, h, MulZeroClass.zero_mul])
  have hq0 : q ≠ 0 := fun h => hQ0 (by rw [h, toPoly_zero])
  -- every divisor of both `D` and `D′` divides `g`
  have hgcd : ∀ d, d ∣ D → d ∣ Polynomial.derivative D → d ∣ g.toPoly := fun d h1 h2 =>
    dvd_gcdB h1 (by rw [derivative_toPoly]; exact h2)
  -- `q` squarefree
  have hsqQ : Squarefree q.toPoly := by
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hQ0]
    intro x hx hxx
    have hall : ∀ j : ℕ, x ^ (j + 1) ∣ D := by
      intro j
      induction j with
      | zero => rw [zero_add, pow_one, hDQ]; exact (dvd_mul_right x x).trans (hxx.trans (dvd_mul_right _ _))
      | succ j ih =>
        have hd' : x ^ j ∣ Polynomial.derivative D := by
          have := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd ih
          simpa using this
        have hxg : x ^ j ∣ g.toPoly := hgcd _ ((pow_dvd_pow x (Nat.le_succ j)).trans ih) hd'
        rw [hDQ, show j + 1 + 1 = 2 + j by omega, pow_add, sq]
        exact mul_dvd_mul hxx hxg
    have hxdeg : 1 ≤ x.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hx)
    have := Polynomial.natDegree_le_of_dvd (hall D.natDegree) hD0
    rw [Polynomial.natDegree_pow] at this
    nlinarith
  -- `sqfree Δ = c · q`
  have hlc : q.leadingCoeff ≠ 0 := by rw [leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hP : (sqfree Δ).toPoly = Polynomial.C (q.leadingCoeff)⁻¹ * q.toPoly := by
    simp only [sqfree, monicP, ← hgdef, ← hqdef, hq0, ite_false, toPoly_mul, C_toPoly]
  have hassoc : Associated q.toPoly (sqfree Δ).toPoly := by
    rw [hP]
    exact (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hlc)))).symm
  have hsq : Squarefree (sqfree Δ).toPoly := hassoc.squarefree_iff.1 hsqQ
  refine ⟨hsq, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, hP, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← leadingCoeff_toPoly]
    exact inv_mul_cancel₀ hlc
  · -- radical D ∣ q
    have hrad : UniqueFactorizationMonoid.radical D ∣ q.toPoly := by
      unfold UniqueFactorizationMonoid.radical
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a ha b hb hab
        exact (UniqueFactorizationMonoid.pairwise_primeFactors_isRelPrime ha hb hab).isCoprime
      · intro π hπ
        rw [UniqueFactorizationMonoid.mem_primeFactors] at hπ
        exact prime_dvd_div_gcd hD0 (UniqueFactorizationMonoid.prime_of_normalized_factor _ hπ)
          (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hπ) hGD' hDQ
    obtain ⟨m, hm⟩ := (UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd hD0).2 (hrad.trans hassoc.dvd)
    exact ⟨m, hm⟩
  · have hsep : (sqfree Δ).toPoly.Separable := PerfectField.separable_iff_squarefree.2 hsq
    rw [Polynomial.separable_def] at hsep
    have hu : IsUnit (gcdB (sqfree Δ) (CPolynomial.derivative (sqfree Δ))).1.toPoly := by
      obtain ⟨a, b, hab⟩ := hsep
      refine isUnit_of_dvd_one ?_
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right (gcdB_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (by rw [← derivative_toPoly]; exact gcdB_dvd_right _ _) _)
    rw [natDegree_toPoly]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu

/-! ## A4–A5: `disc = a·w`, `a ∣ pᵉ`, `w` coprime to `p` -/

lemma splitAW_inv {p : Poly K} (hp : p ≠ 0) :
    ∀ (fuel : ℕ) (a w : Poly K), w ≠ 0 → a ≠ 0 → a.toPoly ∣ p.toPoly ^ a.natDegree → w.natDegree + 1 ≤ fuel →
      (splitAW p fuel a w).1 * (splitAW p fuel a w).2 = a * w ∧
      (gcdB (splitAW p fuel a w).2 p).1.natDegree = 0 ∧ (splitAW p fuel a w).1 ≠ 0 ∧
      (splitAW p fuel a w).1.toPoly ∣ p.toPoly ^ (splitAW p fuel a w).1.natDegree
  | 0, _, _, _, _, _, hf => by omega
  | f + 1, a, w, hw, ha, had, hf => by
    have hW : w.toPoly ≠ 0 := (toPoly_eq_zero_iff _).not.mpr hw
    have hA : a.toPoly ≠ 0 := (toPoly_eq_zero_iff _).not.mpr ha
    set q := (gcdB w p).1 with hqdef
    have hqw : q.toPoly ∣ w.toPoly := gcdB_dvd_left _ _
    have hqp : q.toPoly ∣ p.toPoly := gcdB_dvd_right _ _
    have hQ0 : q.toPoly ≠ 0 := fun h => hW (zero_dvd_iff.mp (h ▸ hqw))
    by_cases hq : q.natDegree = 0
    · have : splitAW p (f + 1) a w = (a, w) := by simp [splitAW, ← hqdef, hq]
      rw [this]
      exact ⟨rfl, hq, ha, had⟩
    · have hstep : splitAW p (f + 1) a w = splitAW p f (a * q) (w / q) := by simp [splitAW, ← hqdef, hq]
      rw [hstep]
      have hwq : (w / q).toPoly * q.toPoly = w.toPoly := by
        rw [toPoly_div', mul_comm]; exact EuclideanDomain.mul_div_cancel' hQ0 hqw
      have hwq0 : w / q ≠ 0 := fun h => hW (by rw [← hwq, h, toPoly_zero, MulZeroClass.zero_mul])
      have haq0 : a * q ≠ 0 := fun h => by
        have := congrArg toPoly h
        rw [toPoly_mul, toPoly_zero] at this
        exact mul_ne_zero hA hQ0 this
      have hqdeg : q.toPoly.natDegree ≠ 0 := by rw [← natDegree_toPoly]; exact hq
      have hdegw : (w / q).natDegree + 1 ≤ f := by
        have h1 := congrArg Polynomial.natDegree hwq
        rw [Polynomial.natDegree_mul ((toPoly_eq_zero_iff _).not.mpr hwq0) hQ0] at h1
        rw [natDegree_toPoly] at hf ⊢
        omega
      have had' : (a * q).toPoly ∣ p.toPoly ^ (a * q).natDegree := by
        rw [natDegree_toPoly, toPoly_mul, Polynomial.natDegree_mul hA hQ0, pow_add]
        refine mul_dvd_mul (by rw [← natDegree_toPoly]; exact had) ?_
        exact hqp.trans (dvd_pow_self _ hqdeg)
      obtain ⟨h1, h2, h3, h4⟩ := splitAW_inv hp f (a * q) (w / q) hwq0 haq0 had' hdegw
      refine ⟨?_, h2, h3, h4⟩
      rw [h1]
      apply toPoly_injective
      rw [toPoly_mul, toPoly_mul, toPoly_mul, mul_assoc, mul_comm q.toPoly, hwq]

/-- **A4.** `splitAW p (deg dT + 1) 1 dT = (a, w)`: `a·w = dT`, `w` coprime to `p` (constant `gcdB`), `a ≠ 0`, and
`a ∣ p^{deg a}`. -/
theorem splitAW_spec {p dT : Poly K} (hp : p ≠ 0) (hdT : dT ≠ 0) :
    (splitAW p (dT.natDegree + 1) 1 dT).1 * (splitAW p (dT.natDegree + 1) 1 dT).2 = dT ∧
      (gcdB (splitAW p (dT.natDegree + 1) 1 dT).2 p).1.natDegree = 0 ∧
      (splitAW p (dT.natDegree + 1) 1 dT).1 ≠ 0 ∧
      (splitAW p (dT.natDegree + 1) 1 dT).1.toPoly ∣
        p.toPoly ^ (splitAW p (dT.natDegree + 1) 1 dT).1.natDegree := by
  have h1 : (1 : Poly K) ≠ 0 := fun h => by
    have := congrArg toPoly h; rw [toPoly_one, toPoly_zero] at this; exact one_ne_zero this
  obtain ⟨e1, e2, e3, e4⟩ := splitAW_inv hp (dT.natDegree + 1) 1 dT hdT h1
    (by rw [toPoly_one]; exact one_dvd _) le_rfl
  exact ⟨by rw [e1, one_mul], e2, e3, e4⟩

/-- **A5.** `a ∣ p^{deg a}` ⇒ `a · (p^e / a) = p^e` for `e := expOf p a` (the checker's `c.a * c.a₂ == c.p ^ c.e`). -/
theorem expOf_spec {p a : Poly K} (ha : a ≠ 0) (had : a.toPoly ∣ p.toPoly ^ a.natDegree) :
    a * ((p ^ expOf p a) / a) = p ^ expOf p a := by
  have hA : a.toPoly ≠ 0 := (toPoly_eq_zero_iff _).not.mpr ha
  unfold expOf
  cases hf : (List.range (a.natDegree + 1)).find? (fun e => (p ^ e) - ((p ^ e) / a) * a == 0) with
  | some e =>
    have := List.find?_some hf
    simp only [beq_iff_eq, sub_eq_zero] at this
    simp only [Option.getD_some]
    rw [mul_comm]; exact this.symm
  | none =>
    simp only [Option.getD_none]
    apply toPoly_injective
    rw [toPoly_mul, toPoly_div', toPoly_pow]
    exact EuclideanDomain.mul_div_cancel' hA had

/-! ## P3: the stop case's `ΨΦ = 1 + p·R` -/

open Matrix in
/-- The matrix core of P3. `A = [Φr ; p·I]` (`N + n` rows), `U·A·V = Dg` diagonal, `Vi·V = 1`, and `uₗ·Dₗ + vₗ·p = 1`
for the top diagonal entries `Dₗ`. With `W₁`, `W₂` the top `n` rows of `U` split at column `N`,
`Ψ := V·diag(u)·W₁` satisfies `Ψ·(Φr + p·Q) = 1 + p·(V·diag(u)·(W₁·Q − W₂) − V·diag(v)·Vi)`. -/
lemma stop_core {n N : ℕ} (A : Matrix (Fin (N + n)) (Fin n) (Poly K)) (Φr Q : Matrix (Fin N) (Fin n) (Poly K))
    (p : Poly K) (hA1 : ∀ r m, A (Fin.castAdd n r) m = Φr r m)
    (hA2 : ∀ t m, A (Fin.natAdd N t) m = if t = m then p else 0)
    (U : Matrix (Fin (N + n)) (Fin (N + n)) (Poly K)) (V Vi : Matrix (Fin n) (Fin n) (Poly K))
    (Dg : Matrix (Fin (N + n)) (Fin n) (Poly K)) (h1 : U * A * V = Dg) (h2 : Vi * V = 1)
    (h3 : ∀ a b, a.1 ≠ b.1 → Dg a b = 0) (u v : Fin n → Poly K)
    (huv : ∀ l : Fin n, u l * Dg (Fin.castLE (by omega) l) l + v l * p = 1) :
    V * diagonal u * (Matrix.of fun l r => U (Fin.castLE (by omega) l) (Fin.castAdd n r)) * (Φr + p • Q) =
      1 + p • (V * diagonal u * ((Matrix.of fun l r => U (Fin.castLE (by omega) l) (Fin.castAdd n r)) * Q -
        Matrix.of fun l t => U (Fin.castLE (by omega) l) (Fin.natAdd N t)) - V * diagonal v * Vi) := by
  set top : Fin n → Fin (N + n) := fun l => Fin.castLE (by omega) l with htop
  set W1 : Matrix (Fin n) (Fin N) (Poly K) := Matrix.of fun l r => U (top l) (Fin.castAdd n r) with hW1
  set W2 : Matrix (Fin n) (Fin n) (Poly K) := Matrix.of fun l t => U (top l) (Fin.natAdd N t) with hW2
  set D : Fin n → Poly K := fun l => Dg (top l) l with hD
  have hUA : ∀ l m, (U * A) (top l) m = (W1 * Φr + p • W2) l m := by
    intro l m
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [hA1, hA2, mul_ite, MulZeroClass.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hW1, hW2, Matrix.of_apply]
    ring
  have hXV : (W1 * Φr + p • W2) * V = diagonal D := by
    refine Matrix.ext fun l j => ?_
    have := congrFun (congrFun h1 (top l)) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [← hUA]
    rw [this]
    split_ifs with hlj
    · subst hlj; rfl
    · exact h3 _ _ (by rw [htop, Fin.coe_castLE]; exact fun h => hlj (Fin.ext h))
  have hVVi : V * Vi = 1 := mul_eq_one_comm.1 h2
  have hX : W1 * Φr = diagonal D * Vi - p • W2 := by
    have : W1 * Φr + p • W2 = diagonal D * Vi := by
      rw [← hXV, Matrix.mul_assoc, hVVi, Matrix.mul_one]
    rw [← this]; abel
  have hdiag : diagonal u * diagonal D = 1 - p • diagonal v := by
    rw [diagonal_mul_diagonal]
    refine Matrix.ext fun a b => ?_
    simp only [diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; have := huv a; simp only [hD, htop] at this ⊢; linear_combination this
    · ring
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc (V * diagonal u) W1 Φr, hX, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.mul_assoc (V * diagonal u) (diagonal D) Vi, Matrix.mul_assoc V (diagonal u),
    hdiag, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hVVi, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc (V * diagonal u) W1 Q]
  simp only [Matrix.mul_sub, smul_sub]
  abel

lemma lsum_eq_sum (l : List (Poly K)) : lsum l = l.sum := by
  suffices ∀ a : Poly K, l.foldl (· + ·) a = a + l.sum from by rw [lsum, this, zero_add]
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

lemma lsum_range_fin {n : ℕ} (f : ℕ → Poly K) :
    lsum ((List.range n).map f) = ∑ l : Fin n, f l := by
  rw [lsum_eq_sum, Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma zero_div' (p : Poly K) : (0 : Poly K) / p = 0 := by
  apply toPoly_injective; rw [toPoly_div', toPoly_zero, EuclideanDomain.zero_div]

open Matrix in
/-- **P3.** The stop case gives (c5)'s last identity: `ΨΦ = 1 + p·R`, entrywise. -/
theorem stopPR_spec {Phi : Mat K} {p : Poly K} {n : ℕ} (hp : p ≠ 0) (hlen : Phi.length = n * n)
    {Psi R : Mat K} (h : stopPR Phi p n = some (Psi, R)) :
    ∀ i < n, ∀ j < n, mget (mmul Psi Phi n (n * n) n) i j = (if i = j then 1 else 0) + p * mget R i j := by
  unfold stopPR at h
  dsimp only at h
  split at h
  case isFalse => exact absurd h (by simp)
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hPsi, hR⟩ := h
  set N := n * n with hN
  set Phir : Mat K := Phi.map fun row => row.map fun x => x - (x / p) * p with hPhir
  set Sst : Mat K := Phir ++ (List.range n).map fun i => (List.range n).map fun j => if i = j then p else 0
    with hSst
  set s2 := Risch.Diag.diag eucPoly (ofL Sst (N + n) n) with hs2
  obtain ⟨h1, h2, h3⟩ := Risch.Diag.diag_spec eucPoly (ofL Sst (N + n) n)
  rw [← hs2] at h1 h2 h3
  set top : Fin n → Fin (N + n) := fun l => Fin.castLE (by omega) l with htop
  set D : Fin n → Poly K := fun l => s2.A (top l) l with hD
  set u : Fin n → Poly K := fun l => (gcdB (D l) p).2.1 with hu
  set v : Fin n → Poly K := fun l => (gcdB (D l) p).2.2 with hv
  -- the stop test: every gcd(Dₗ, p) is constant
  have hD2 : ∀ l : Fin n, lget (List.ofFn fun i : Fin n => s2.A ⟨i, by omega⟩ i) l = D l := by
    intro l; simp [lget, List.getD_eq_getElem?_getD, hD, htop, Fin.castLE]
  have huv : ∀ l : Fin n, u l * s2.A (top l) l + v l * p = 1 := by
    intro l
    have hl : (gcdB (D l) p).1.natDegree = 0 := by
      simp only [List.all_eq_true, List.mem_map, List.mem_ofFn, beq_iff_eq] at hc
      exact hc _ ⟨D l, ⟨l, by simp [hD, htop, Fin.castLE]⟩, rfl⟩
    exact gcdB_bezout_one hl (Or.inr hp)
  have hinv : ∀ l : Fin n,
      lget (List.map (fun x => (gcdB x p).2.1) (List.ofFn fun i : Fin n => s2.A ⟨i, by omega⟩ i)) l = u l := by
    intro l; simp [lget, List.getD_eq_getElem?_getD, hu, hD, htop, Fin.castLE]
  -- the blocks of the stacked matrix
  have hPhirlen : Phir.length = N := by rw [hPhir, List.length_map, hlen]
  have hA1 : ∀ (r : Fin N) (m : Fin n), ofL Sst (N + n) n (Fin.castAdd n r) m =
      (Matrix.of fun r m => mget Phi r m - (mget Phi r m / p) * p : Matrix (Fin N) (Fin n) (Poly K)) r m := by
    intro r m
    simp only [ofL, Matrix.of_apply, Fin.coe_castAdd, mget, hSst]
    rw [List.getD_append _ _ _ _ (by rw [hPhirlen]; exact r.2), hPhir]
    rw [show ([] : List (Poly K)) = (fun row : List (Poly K) => row.map fun x => x - (x / p) * p) [] from rfl,
      List.getD_map]
    have h0 : (0 : Poly K) = (fun x : Poly K => x - (x / p) * p) 0 := by
      simp only [zero_div', MulZeroClass.zero_mul, sub_zero]
    rw [h0, List.getD_map, ← h0]
    rfl
  have hA2 : ∀ (t m : Fin n), ofL Sst (N + n) n (Fin.natAdd N t) m = if t = m then p else 0 := by
    intro t m
    simp only [ofL, Matrix.of_apply, Fin.coe_natAdd, mget, hSst]
    rw [List.getD_append_right _ _ _ _ (by rw [hPhirlen]; omega), hPhirlen, Nat.add_sub_cancel_left]
    have := mget_map_range (fun i j => if i = j then p else (0 : Poly K)) t.2 m.2
    simp only [mget] at this
    rw [this]; simp [Fin.ext_iff]
  set Q : Matrix (Fin N) (Fin n) (Poly K) := Matrix.of fun r m => mget Phi r m / p with hQ
  set W1 : Matrix (Fin n) (Fin N) (Poly K) := Matrix.of fun l r => s2.U (top l) (Fin.castAdd n r) with hW1
  have core := stop_core (ofL Sst (N + n) n) _ Q p hA1 hA2 s2.U s2.V s2.Vi s2.A h1 h2 h3 u v huv
  have hPhiM : (Matrix.of fun r m => mget Phi r m - (mget Phi r m / p) * p : Matrix (Fin N) (Fin n) (Poly K)) +
      p • Q = ofL Phi N n := by
    refine Matrix.ext fun r m => ?_
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hQ, ofL]; ring
  rw [hPhiM] at core
  -- Ψ's entries
  have hPsiE : ∀ (i : Fin n) (t : Fin N), mget Psi i t = (s2.V * diagonal u * W1) i t := by
    intro i t
    rw [← hPsi, mget_map_range _ i.2 t.2, lsum_range_fin, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, mget_toL _ _ _ i.2 l.2, mget_toL _ _ _ (by omega) (by omega), hinv]
    rfl
  have hPP : ∀ (i : Fin n) (j : Fin n), mget (mmul Psi Phi n N n) i j = (s2.V * diagonal u * W1 * ofL Phi N n) i j :=
    fun i j => mget_mmul_of Psi Phi _ _ hPsiE (fun _ _ => rfl) i j
  intro i hi j hj
  set Y := s2.V * diagonal u * (W1 * Q - Matrix.of fun l t => s2.U (top l) (Fin.natAdd N t)) - s2.V * diagonal v * s2.Vi
  have hent : mget (mmul Psi Phi n N n) i j = (if i = j then 1 else 0) + p * Y ⟨i, hi⟩ ⟨j, hj⟩ := by
    rw [hPP ⟨i, hi⟩ ⟨j, hj⟩, core, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp [Fin.ext_iff]
  rw [hPsi] at hR
  rw [← hR, mget_map_range _ hi hj, hent]
  congr 1
  rw [add_sub_cancel_left]
  apply toPoly_injective
  rw [toPoly_mul, toPoly_mul, toPoly_div', toPoly_mul, mul_div_cancel_left₀ _
    ((toPoly_eq_zero_iff _).not.mpr hp)]

/-- **P3, the checker's form.** `checkMaxAt`'s last (c5) conjunct holds for the stop case's `Ψ`, `R`. -/
theorem stopPR_meq {Phi : Mat K} {p : Poly K} {n : ℕ} (hp : p ≠ 0) (hlen : Phi.length = n * n)
    {Psi R : Mat K} (h : stopPR Phi p n = some (Psi, R)) :
    meq (mmul Psi Phi n (n * n) n)
      ((List.range n).map fun i => (List.range n).map fun j =>
        (if i = j then (1 : Poly K) else 0) + p * mget R i j) n n = true := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi j hj
  rw [stopPR_spec hp hlen h i hi j hj,
    mget_map_range (fun i j => (if i = j then (1 : Poly K) else 0) + p * mget R i j) hi hj]

end Risch.GC.R2
