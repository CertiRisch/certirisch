import Risch.P11b.Spec.LiFromParam

/-!
# P11b: LimitedIntegrateReduce at an exp level (`liReduceExp`, p.248, Cor. 7.2.1)

Helpers:
* `intDegree_sum_le`: `deg(Σ xᵢ) ≤ B` (as `intDegree`) when every nonzero `xᵢ` has degree `≤ B`.
* `not_X_dvd_lcmL`: the lcm of polynomials prime to `t` is prime to `t`.
-/

namespace Risch.P11b

open Polynomial Risch Risch.Exp Risch.Run Risch.Rde WithZero
open CompPoly (CPolynomial)
open scoped Differential

set_option linter.unusedSectionVars false

/-- `intDegree` of a sum. -/
theorem intDegree_sum_le {k : Type*} [Field k] {ι : Type*} (s : Finset ι) (x : ι → RatFunc k)
    (B : ℤ) (h : ∀ i ∈ s, x i ≠ 0 → (x i).intDegree ≤ B) (hs : ∑ i ∈ s, x i ≠ 0) :
    (∑ i ∈ s, x i).intDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    by_cases hS : ∑ i ∈ s, x i = 0
    · rw [hS, add_zero] at hs ⊢
      exact h a (Finset.mem_insert_self a s) hs
    by_cases hxa : x a = 0
    · rw [hxa, zero_add]
      exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS
    have h1 := RatFunc.intDegree_add_le hS hs
    exact h1.trans (max_le (h a (Finset.mem_insert_self a s) hxa)
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) hS))

section LcmX

variable {K : Type} [Field K] [DecidableEq K] {k : Type*} [Field k] [CharZero k] [DecidableEq k]
  (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)

/-- The lcm of polynomials prime to `t` is prime to `t`. -/
theorem not_X_dvd_lcmX (a b : Poly K) (ha : ¬ X ∣ pm φ a) (hb : ¬ X ∣ pm φ b) :
    ¬ X ∣ pm φ (lcmX a b) := by
  have hX := irreducible_X (R := k)
  rw [← valuation_algebraMap_eq_one_iff hX] at ha hb ⊢
  have ha0 : pm φ a ≠ 0 := fun h => by rw [h, map_zero, map_zero] at ha; exact zero_ne_one ha
  have hb0 : pm φ b ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hb; exact zero_ne_one hb
  rw [lcmX, pm_divR, pm_mul, pm_gcdU]
  have hgd : normalize (EuclideanDomain.gcd (pm φ a) (pm φ b)) ∣ pm φ a * pm φ b :=
    (normalize_associated _).dvd.trans ((EuclideanDomain.gcd_dvd_left _ _).trans
      (dvd_mul_right _ _))
  have hg0 : normalize (EuclideanDomain.gcd (pm φ a) (pm φ b)) ≠ 0 :=
    normalize_gcd_ne_zero (F := k) ha0
  rw [val_div_exact hX hg0 hgd, map_mul, map_mul, ha, hb, mul_one, val_normalize hX, val_gcd hX,
    ha, hb, max_self, div_one]

theorem not_X_dvd_lcmL {m : ℕ} (d : Fin m → Poly K) (h : ∀ i, ¬ X ∣ pm φ (d i)) :
    ¬ X ∣ pm φ (lcmL d) := by
  unfold lcmL
  induction (List.finRange m) with
  | nil =>
    simp only [List.foldr_nil, pm_one]
    exact fun h1 => not_isUnit_X (isUnit_of_dvd_one h1)
  | cons j l ih => exact not_X_dvd_lcmX φ _ _ (h j) ih

end LcmX

section Front

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K] {Q : Type}
  {k : Type*} [Field k] [CharZero k] [Differential k] [DecidableEq k] (φ : K →+* k)

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

theorem dvd_lcmL {m : ℕ} (d : Fin m → Poly K) (i : Fin m) :
    (d i).toPoly ∣ (lcmL d).toPoly := by
  unfold lcmL
  have : ∀ l : List (Fin m), i ∈ l → (d i).toPoly ∣
      (l.foldr (fun i acc => lcmX (d i) acc) 1).toPoly := by
    intro l hl
    induction l with
    | nil => exact absurd hl List.not_mem_nil
    | cons j l ih =>
      obtain ⟨h1, h2, -⟩ := lcmX_spec (d j) (l.foldr (fun i acc => lcmX (d i) acc) 1)
      rcases List.mem_cons.mp hl with rfl | hl
      · exact h1
      · exact (ih hl).trans h2
  exact this _ (List.mem_finRange i)

/-- `0` is weakly normalized. -/
theorem isWeaklyNormalized_zero (η : k[X]) : IsWeaklyNormalized η (0 : RatFunc k) := by
  intro p hp _ _ hpd
  rw [RatFunc.denom_zero] at hpd
  exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit

set_option maxHeartbeats 1600000 in
/-- **LimitedIntegrateReduce establishes `CoreFront`** (p.248, Cor. 7.2.1; no question). -/
theorem liFront_spec (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (hnc : ModelNoNewConstants (Polynomial.C (φ η₀) * X)) (hη : ¬ IsLogDerivRadical (φ η₀))
    {m : ℕ} (g : Fin m → Frac K) :
    CoreFront φ (Kind.exp.tp η₀) 0 g (liReduceExp η₀ g) := by
  have hpη : pm φ (Kind.exp.tp η₀) = Polynomial.C (φ η₀) * X := by
    simp [Kind.tp, pm_mul, pm_C, pm_X]
  intro c y hc hy
  have hy' : (Δ (Polynomial.C (φ η₀) * X)) y =
      ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i) := by
    rw [← hpη]; simpa using hy
  simp only [hpη]
  -- the pieces of `liReduceExp`
  obtain ⟨ks, hks⟩ : ∃ ks : Fin m → ℕ, ks = fun i => ordX (g i).1.den := ⟨_, rfl⟩
  obtain ⟨dns, hdns⟩ : ∃ dns : Fin m → Poly K,
      dns = fun i => CPolynomial.divR (g i).1.den (CPolynomial.X ^ ks i) := ⟨_, rfl⟩
  have hsplit : ∀ i, pm φ (g i).1.den = X ^ ks i * pm φ (dns i) ∧ ¬ X ∣ pm φ (dns i) := by
    intro i; rw [hdns, hks]; exact pm_split_X φ _ (g i).1.den_ne_zero
  obtain ⟨cc, hcc⟩ : ∃ cc : Poly K, cc = lcmL dns := ⟨_, rfl⟩
  have hXE : ¬ X ∣ pm φ cc := by rw [hcc]; exact not_X_dvd_lcmL φ dns fun i => (hsplit i).2
  have hE0 : pm φ cc ≠ 0 := fun h0 => hXE (h0 ▸ dvd_zero X)
  have hcc0 : cc ≠ 0 := (pm_eq_zero_iff φ _).not.mp hE0
  obtain ⟨hn, hhn⟩ : ∃ hn : Poly K,
      hn = monicP (CPolynomial.gcdU cc (CPolynomial.derivative cc)) := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ, kk = Finset.univ.sup ks := ⟨_, rfl⟩
  have hli : liReduceExp η₀ g = ⟨hn, -(Poly.polyDM (CPolynomial.C η₀ * CPolynomial.X) hn +
      CPolynomial.C ((kk : K) * η₀) * hn),
      fun i => ⟨hn ^ 2 * CPolynomial.X ^ kk * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩,
      hn * CPolynomial.X ^ kk, (hn.natDegree + kk + max 0 (-muX fun i => (g i).1)).toNat⟩ := by
    rw [hhn, hkk, hcc, hdns, hks]; rfl
  rw [hli]
  -- `h_n`: a unit multiple of `gcd(E, E′)`
  have hx0 : CPolynomial.gcdU cc (CPolynomial.derivative cc) ≠ 0 := by
    intro h0
    have := congrArg (pm φ) h0
    rw [pm_gcdU, pm_zero, normalize_eq_zero] at this
    exact hE0 (EuclideanDomain.gcd_eq_zero_iff.mp this).1
  have hlc0 : (CPolynomial.gcdU cc (CPolynomial.derivative cc)).leadingCoeff ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr ((pm_eq_zero_iff φ _).not.mpr hx0)
    rw [leadingCoeff_pm] at this
    exact fun h => this (by rw [h, map_zero])
  have hpmh : pm φ hn = normalize (EuclideanDomain.gcd (pm φ cc) (derivative (pm φ cc))) *
      Polynomial.C (φ (CPolynomial.gcdU cc (CPolynomial.derivative cc)).leadingCoeff)⁻¹ := by
    rw [hhn, pm_monicP φ _ hx0, pm_gcdU, pm_derivative]
  have hvh : ∀ (π : k[X]) (hπ : Irreducible π) (e : ℤ),
      valuationAt hπ (φk (pm φ cc)) = exp (-e) →
      valuationAt hπ (φk (pm φ hn)) = exp (-(max (e - 1) 0)) := fun π hπ e he => by
    rw [hpmh, val_mul_C hπ (inv_ne_zero ((map_ne_zero φ).mpr hlc0)), val_normalize hπ,
      val_gcd_derivative hπ hE0 he]
  have hh0 : pm φ hn ≠ 0 := fun h0 => by
    obtain ⟨e, -, he⟩ := val_eq_exp_of_ne_zero irreducible_X hE0
    have := hvh X irreducible_X e he
    rw [h0, map_zero, map_zero] at this; exact exp_ne_zero this.symm
  have hXh : ¬ X ∣ pm φ hn := by
    rw [← valuation_algebraMap_eq_one_iff irreducible_X]
    have he : valuationAt irreducible_X (φk (pm φ cc)) = exp (-0) := by
      rw [neg_zero, exp_zero]; exact (valuation_algebraMap_eq_one_iff _ _).mpr hXE
    rw [hvh X irreducible_X 0 he]; simp
  have hX : φk X ≠ 0 := RatFunc.algebraMap_ne_zero X_ne_zero
  have hhk : φk (pm φ hn) ≠ 0 := RatFunc.algebraMap_ne_zero hh0
  set g' := ∑ i, algebraMap k (RatFunc k) (c i) * psiF φ (g i) with hg'
  -- (A) the normal part: `y·h_n` has poles only at `t`
  have hloc : ∀ (π : k[X]) (hπ : Irreducible π), ¬ π ∣ X →
      valuationAt hπ (y * φk (pm φ hn)) ≤ 1 := by
    intro π hπ hπX
    have hπn : IsNormalPoly (Polynomial.C (φ η₀) * X) π :=
      (Irreducible.coprime_iff_not_dvd hπ).mpr
        (not_dvd_implicitDeriv_of_hyperexp (φ η₀) hnc hπ hπX)
    have hXπ : valuationAt hπ (φk X) = 1 := (valuation_algebraMap_eq_one_iff hπ _).mpr hπX
    obtain ⟨e, -, he⟩ := val_eq_exp_of_ne_zero hπ hE0
    have hδ : valuationAt hπ (φk (0 : RatFunc k).denom) = exp (-0) := by
      rw [RatFunc.denom_zero, map_one, map_one, neg_zero, exp_zero]
    have hgε : valuationAt hπ g' ≤ exp e := by
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      refine (mul_le_of_le_one_left' (val_const_le_one hπ _)).trans ?_
      have hdvd : pm φ (dns i) ∣ pm φ cc := by
        obtain ⟨u, hu⟩ := (show (dns i).toPoly ∣ cc.toPoly by rw [hcc]; exact dvd_lcmL dns i)
        exact ⟨u.map φ, by
          show (CPolynomial.toPoly cc).map φ = (CPolynomial.toPoly (dns i)).map φ * u.map φ
          rw [hu, Polynomial.map_mul]⟩
      have hve : valuationAt hπ (φk (pm φ cc)) ≤ valuationAt hπ (φk (pm φ (g i).1.den)) := by
        rw [(hsplit i).1, map_mul, map_mul, map_pow, map_pow, hXπ, one_pow, one_mul]
        obtain ⟨u, hu⟩ := hdvd
        rw [hu, map_mul, map_mul]
        exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hπ _)
      rw [he] at hve
      rw [psiF_apply, rm_eq, map_div₀]
      have hnum := valuation_algebraMap_le_one hπ (pm φ (g i).1.num)
      calc valuationAt hπ (φk (pm φ (g i).1.num)) / valuationAt hπ (φk (pm φ (g i).1.den))
          ≤ 1 / valuationAt hπ (φk (pm φ (g i).1.den)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
        _ ≤ 1 / exp (-e) := by
            rw [one_div, one_div]; exact inv_anti₀ (zero_lt_iff.mpr exp_ne_zero) hve
        _ = exp e := by rw [one_div, ← exp_neg, neg_neg]
    have hy0 : (Δ (Polynomial.C (φ η₀) * X)) y + 0 * y = g' := by rw [zero_mul, add_zero, hy']
    refine valuation_mul_le_one_param _ 0 g' (isWeaklyNormalized_zero _) y hy0 hπ hπn hδ hgε
      (φk (pm φ hn)) (valuation_algebraMap_le_one hπ _) fun n hn' hne => ?_
    rw [hvh π hπ e he, exp_le_exp]
    omega
  set q := y * φk (pm φ hn) with hqdef
  obtain ⟨e, hqe⟩ := denom_eq_X_pow_of_val (k := k) hloc
  have hyq : y = q / φk (pm φ hn) := by rw [hqdef, mul_div_cancel_right₀ _ hhk]
  -- the equation for `q`
  have hqeq : φk (pm φ hn) * (Δ (Polynomial.C (φ η₀) * X)) q +
      (-φk (Differential.implicitDeriv (Polynomial.C (φ η₀) * X) (pm φ hn))) * q =
      φk (pm φ hn ^ 2) * g' := by
    rw [← hy', hyq, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
      monomialDerivation_algebraMap_eq_implicitDeriv]
    simp only [map_pow]
    field_simp
    ring
  -- (B) the special part: `e ≤ k`
  have hek : e ≤ kk := by
    rcases Nat.eq_zero_or_pos e with he0 | hepos
    · omega
    have ha0 : (pm φ hn).eval 0 ≠ 0 := fun h => hXh (X_dvd_iff.mpr (by
      rwa [coeff_zero_eq_eval_zero]))
    set b : RatFunc k := -φk (Differential.implicitDeriv (Polynomial.C (φ η₀) * X) (pm φ hn))
      with hbdef
    have hbd : b.denom = X ^ 0 := by
      rw [hbdef, ← map_neg, RatFunc.denom_algebraMap, pow_zero]
    have hcd : (φk (pm φ hn ^ 2) * g').denom = X ^ (e) ∨ True := Or.inr trivial
    obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, (φk (pm φ hn ^ 2) * g').denom = X ^ γ := by
      rw [← hqeq]
      have hq : q = φk q.num / φk (X ^ e) := by rw [← hqe, RatFunc.num_div_denom]
      rw [hq, map_pow, monomialDerivation_div_X_pow]
      refine denom_X_pow_of_div (P := pm φ hn * (Differential.implicitDeriv
        (Polynomial.C (φ η₀) * X) q.num - Polynomial.C (φ η₀ * e) * q.num) -
          Differential.implicitDeriv (Polynomial.C (φ η₀) * X) (pm φ hn) * q.num) (j := e) ?_
      simp only [map_mul, map_sub, map_pow]
      field_simp
      ring
    rcases sd_bound hη (pm φ hn) ha0 b _ q hbd hγ hqe hepos hqeq with ⟨hc0, hcb⟩ | ⟨hb0, hbt, hz, hal⟩
    · -- `ordT c ≥ −k`
      have hbt : 0 ≤ ordT b := by
        rw [hbdef, ← map_neg]
        unfold ordT
        rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
          Polynomial.rootMultiplicity_eq_zero (by simp : ¬ (1 : k[X]).IsRoot 0)]
        omega
      have hg0 : g' ≠ 0 := fun h => hc0 (by rw [h, mul_zero])
      have hgk : -(kk : ℤ) ≤ ordT g' := by
        refine ordT_sum_ge c (fun i => psiF φ (g i)) (-(kk : ℤ)) (fun i hi => ?_) hg0
        have hnum : (g i).1.num ≠ 0 := fun h0 => hi (by rw [psiF_apply, rm_eq, h0, pm_zero,
          map_zero, zero_div])
        rw [psiF_apply, rm_eq, ordT_pm_div φ hnum (g i).1.den_ne_zero]
        have : ordX (g i).1.den ≤ kk := by
          rw [hkk]
          exact Finset.le_sup (f := ks) (Finset.mem_univ i) |>.trans_eq' (by rw [hks])
        omega
      have hmul : ordT (φk (pm φ hn ^ 2) * g') = ordT g' := by
        have hh2 : φk (pm φ hn ^ 2) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hh0)
        have hv1 : valuationAt irreducible_X (φk (pm φ hn ^ 2)) = 1 := by
          rw [map_pow, map_pow, (valuation_algebraMap_eq_one_iff _ _).mpr hXh, one_pow]
        have e1 := val_X_eq_ordT (mul_ne_zero hh2 hg0)
        rw [map_mul, val_X_eq_ordT hg0, hv1, one_mul] at e1
        have := exp_injective e1
        omega
      rw [hmul] at hcb
      have : min 0 (ordT b) = 0 := min_eq_left hbt
      omega
    · -- the question would make `η₀` a radical logarithmic derivative
      exfalso
      apply hη
      have hh00 : (pm φ hn).coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact ha0
      set h0 := (pm φ hn).coeff 0
      set z := q.num.coeff 0
      have hα : alphaSD (pm φ hn) b = h0′ / h0 := by
        unfold alphaSD
        rw [hbdef, ← map_neg, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, eval_one,
          div_one, eval_neg, ← coeff_zero_eq_eval_zero, coeff_implicitDeriv_C_mul_X,
          ← coeff_zero_eq_eval_zero]
        simp
        rfl
      rw [hα] at hal
      refine ⟨e, z / h0, by exact_mod_cast hepos.ne', div_ne_zero hz hh00, ?_⟩
      rw [Differential.logDeriv_div _ _ hz hh00]
      simp only [Differential.logDeriv]
      push_cast at hal ⊢
      linear_combination hal
  -- (C) `p = q·tᵏ`, `y = p/(h_n·tᵏ)`
  obtain ⟨p, hpdef⟩ : ∃ p : k[X], p = q.num * X ^ (kk - e) := ⟨_, rfl⟩
  have hqk : q = φk p / φk (X ^ kk) := by
    have hXs : (X : k[X]) ^ kk = X ^ e * X ^ (kk - e) := by rw [← pow_add]; congr 1; omega
    have hq : q = φk q.num / φk (X ^ e) := by rw [← hqe, RatFunc.num_div_denom]
    rw [hq, hpdef, hXs, map_mul, map_mul]
    have : φk (X ^ (kk - e)) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
    field_simp
  have hXk : φk (X ^ kk : k[X]) ≠ 0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  have hyp : y = φk p / φk (pm φ hn * X ^ kk) := by
    rw [hyq, hqk, map_mul]; field_simp
  -- (D) the equation for `p`
  have hDW : (Δ (Polynomial.C (φ η₀) * X)) (φk (pm φ hn * X ^ kk)) =
      φk ((Differential.implicitDeriv (Polynomial.C (φ η₀) * X) (pm φ hn) +
        Polynomial.C ((kk : k) * φ η₀) * pm φ hn) * X ^ kk) := by
    have hXpow : Differential.implicitDeriv (Polynomial.C (φ η₀) * X) (X ^ kk : k[X]) =
        X ^ kk * Polynomial.C ((kk : k) * φ η₀) := by
      ext i
      rw [coeff_implicitDeriv_C_mul_X, coeff_mul_C, coeff_X_pow]
      split_ifs with h
      · subst h
        have : ((1 : k))′ = 0 := Derivation.map_one_eq_zero _
        rw [this]; ring
      · have : ((0 : k))′ = 0 := Derivation.map_zero _
        rw [this]; ring
    rw [monomialDerivation_algebraMap_eq_implicitDeriv, Risch.implicitDeriv_mul, hXpow]
    congr 1; ring
  have hgG : ∑ i, algebraMap k (RatFunc k) (c i) *
      rm φ (⟨hn ^ 2 * CPolynomial.X ^ kk * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩ :
        RatFn K) = φk (pm φ hn ^ 2 * X ^ kk) * g' := by
    rw [hg', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rm_eq, psiF_apply, rm_eq]
    simp only [pm_mul, pm_pow, pm_X, map_mul, map_pow]
    ring
  have heqP : φk (pm φ hn) * (Δ (Polynomial.C (φ η₀) * X)) (φk p) +
      φk (pm φ (-(Poly.polyDM (CPolynomial.C η₀ * CPolynomial.X) hn +
        CPolynomial.C ((kk : K) * η₀) * hn))) * φk p =
      ∑ i, algebraMap k (RatFunc k) (c i) *
        rm φ (⟨hn ^ 2 * CPolynomial.X ^ kk * (g i).1.num, (g i).1.den, (g i).1.den_ne_zero⟩ :
          RatFn K) := by
    rw [hgG, ← hy', hyp, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, hDW]
    simp only [pm_neg, pm_add, pm_polyDM φ hD, pm_mul, pm_C, pm_X, map_mul, map_natCast,
      map_add, map_neg, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    have hhk' : φk (pm φ hn) ≠ 0 := hhk
    field_simp
    ring
  -- (E) the degree bound
  set B' : k[X] := Differential.implicitDeriv (Polynomial.C (φ η₀) * X) (pm φ hn) +
    Polynomial.C ((kk : k) * φ η₀) * pm φ hn with hB'
  have hBpm : pm φ (-(Poly.polyDM (CPolynomial.C η₀ * CPolynomial.X) hn +
      CPolynomial.C ((kk : K) * η₀) * hn)) = -B' := by
    rw [hB']
    simp only [pm_neg, pm_add, pm_polyDM φ hD, pm_mul, pm_C, pm_X, map_mul, map_natCast]
  set P : k[X] := pm φ hn * Differential.implicitDeriv (Polynomial.C (φ η₀) * X) p - B' * p
    with hPdef
  have hPeq : φk P = φk (pm φ hn ^ 2 * X ^ kk) * g' := by
    rw [← hgG, ← heqP, hBpm, hPdef, map_sub, map_mul, map_mul, map_neg,
      ← monomialDerivation_algebraMap_eq_implicitDeriv]
    ring
  -- `h_n` is monic
  have hmon : (pm φ hn).Monic := by
    have hx1 : (pm φ (CPolynomial.gcdU cc (CPolynomial.derivative cc))).Monic := by
      rw [pm_gcdU]
      exact Polynomial.monic_normalize (EuclideanDomain.gcd_eq_zero_iff.not.mpr
        (fun h => hE0 h.1))
    have hlc1 : (CPolynomial.gcdU cc (CPolynomial.derivative cc)).leadingCoeff = 1 := by
      have := hx1.leadingCoeff
      rw [leadingCoeff_pm] at this
      exact φ.injective (this.trans (map_one φ).symm)
    rw [Monic, hpmh, leadingCoeff_mul, leadingCoeff_C, hlc1, map_one, inv_one, mul_one]
    exact Polynomial.monic_normalize (EuclideanDomain.gcd_eq_zero_iff.not.mpr
      (fun h => hE0 h.1))
  set mh := (pm φ hn).natDegree
  set μ := muX fun i => (g i).1
  have hbound : p = 0 ∨ (p.natDegree : ℤ) ≤ mh + kk + max 0 (-μ) := by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    right
    set d := p.natDegree
    by_cases hdk : (d : ℤ) = mh + kk
    · omega
    have hpd : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    -- the coefficient of `P` at `mh + d`
    have hD1 : (Differential.implicitDeriv (Polynomial.C (φ η₀) * X) p).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_implicitDeriv_C_mul_X, coeff_eq_zero_of_natDegree_lt hN]
      simp
    have hB1 : B'.natDegree ≤ mh := by
      rw [hB', natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_add, coeff_implicitDeriv_C_mul_X, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hN]
      simp
    have hcoef : P.coeff (mh + d) = (p.leadingCoeff)′ + ((d : k) - mh - kk) * φ η₀ *
        p.leadingCoeff := by
      rw [hPdef, coeff_sub, coeff_mul_add_eq_of_natDegree_le le_rfl hD1,
        show mh + d = mh + d from rfl, coeff_mul_add_eq_of_natDegree_le hB1 le_rfl]
      rw [coeff_implicitDeriv_C_mul_X, hB', coeff_add, coeff_implicitDeriv_C_mul_X, coeff_C_mul]
      have h1 : (pm φ hn).coeff mh = 1 := hmon.leadingCoeff
      rw [h1]
      have : ((1 : k))′ = 0 := Derivation.map_one_eq_zero _
      rw [this]
      simp only [leadingCoeff]
      ring
    have hP0 : P.coeff (mh + d) ≠ 0 := by
      rw [hcoef]
      intro h0
      apply hη
      refine ⟨(mh : ℤ) + kk - d, p.leadingCoeff, by omega, hpd, ?_⟩
      simp only [Differential.logDeriv]
      field_simp
      push_cast
      linear_combination -h0
    have hPne : P ≠ 0 := fun h => hP0 (by rw [h, coeff_zero])
    have hdegP : mh + d ≤ P.natDegree := le_natDegree_of_ne_zero hP0
    have hg0 : g' ≠ 0 := fun h => hPne (by
      have := hPeq; rw [h, mul_zero] at this
      exact (map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mp this)
    have hint : (φk P).intDegree = 2 * mh + kk + g'.intDegree := by
      rw [hPeq, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero
        (mul_ne_zero (pow_ne_zero 2 hh0) (pow_ne_zero _ X_ne_zero))) hg0,
        RatFunc.intDegree_polynomial, natDegree_mul (pow_ne_zero 2 hh0)
          (pow_ne_zero _ X_ne_zero), natDegree_pow, natDegree_X_pow]
      push_cast; ring
    rw [RatFunc.intDegree_polynomial] at hint
    have hgμ : g'.intDegree ≤ -μ := by
      refine intDegree_sum_le _ _ (-μ) (fun i _ hi => ?_) hg0
      have hci : c i ≠ 0 := fun h => hi (by rw [h, map_zero, zero_mul])
      have hgi : psiF φ (g i) ≠ 0 := fun h => hi (by rw [h, mul_zero])
      rw [RatFunc.intDegree_mul (by simpa using hci) hgi, RatFunc.algebraMap_eq_C,
        RatFunc.intDegree_C, zero_add]
      have := (limIntBoundX_agree φ (1 : Poly K) (fun i => (g i).1)).1 i hgi
      unfold RatFunc.intDegree
      rw [psiF_apply]
      omega
    omega
  refine ⟨p, ?_, ?_, hc, heqP⟩
  · rcases hbound with h0 | hle
    · exact Or.inl h0
    · right
      show p.natDegree ≤ ((hn.natDegree : ℤ) + kk + max 0 (-muX fun i => (g i).1)).toNat
      rw [← natDegree_pm φ hn]
      omega
  · rw [hyp, pm_mul, pm_pow, pm_X]

end Front

end Risch.P11b
