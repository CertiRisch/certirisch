import Risch.Exp.Spec.OracleDefs

/-!
# P11a item (3), Group D: `candG_correct` (Bronstein SI-I Lemma 7.3.1, p.251)

Helpers (namespace `Risch.Exp.OracleSpec.GD`):
* `Proper`, `IsPP` (model polynomial parts in `RatFunc K`), `isPP_div`, `isPP_unique`, `isPP_add`,
  `isPP_sub`, `isPP_C_mul`, `isPP_logDeriv` (deg `Dt` ≤ 1: the polynomial part of `Dy/y` has
  degree 0, and is 0 when `D = d/dt`);
* `val_logDeriv_le`, `special_of_assoc_X`, `dvd_key` (Lemma 7.3.1(ii)'s divisibility).
-/

set_option linter.unusedSectionVars false

open Risch Risch.Exp Risch.Run Polynomial
open scoped Differential

namespace Risch.Exp.OracleSpec.GD

open WithZero

variable {K : Type} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)


/-- Proper: zero or negative degree. -/
def Proper (x : RatFunc K) : Prop := x = 0 ∨ x.intDegree < 0

lemma proper_zero : Proper (0 : RatFunc K) := Or.inl rfl

lemma proper_add {x y : RatFunc K} (hx : Proper x) (hy : Proper y) : Proper (x + y) := by
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  right
  have hx' := hx.resolve_left hx0
  have hy' := hy.resolve_left hy0
  exact (RatFunc.intDegree_add_le hy0 hxy).trans_lt (max_lt hx' hy')

lemma proper_neg {x : RatFunc K} (hx : Proper x) : Proper (-x) := by
  rcases hx with h | h
  · left; simp [h]
  · right; rwa [RatFunc.intDegree_neg]

lemma proper_sub {x y : RatFunc K} (hx : Proper x) (hy : Proper y) : Proper (x - y) := by
  rw [sub_eq_add_neg]; exact proper_add hx (proper_neg hy)

lemma proper_C_mul (c : K) {x : RatFunc K} (hx : Proper x) : Proper (ι (C c) * x) := by
  by_cases hc : c = 0
  · left; simp [hc]
  rcases hx with h | h
  · left; simp [h]
  · by_cases hx0 : x = 0
    · left; simp [hx0]
    right
    have hC : ι (C c) ≠ 0 := RatFunc.algebraMap_ne_zero (by simpa using hc)
    rw [RatFunc.intDegree_mul hC hx0, RatFunc.intDegree_polynomial, natDegree_C]
    simpa using h

lemma proper_div {N D : K[X]} (hD : D ≠ 0) (h : N.degree < D.degree) : Proper (ι N / ι D) := by
  by_cases hN : N = 0
  · left; simp [hN]
  right
  rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hN) (RatFunc.algebraMap_ne_zero hD),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have := natDegree_lt_natDegree hN h
  omega

lemma eq_zero_of_proper_poly {P : K[X]} (h : Proper (ι P)) : P = 0 := by
  rcases h with h | h
  · exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp h
  · rw [RatFunc.intDegree_polynomial] at h; omega

/-- `P` is the polynomial part of `x`. -/
def IsPP (x : RatFunc K) (P : K[X]) : Prop := Proper (x - ι P)

lemma isPP_div (N D : K[X]) (hD : D ≠ 0) : IsPP (ι N / ι D) (N / D) := by
  have hD' : ι D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have key : ι N / ι D - ι (N / D) = ι (N % D) / ι D := by
    rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD', ← map_mul, ← map_sub]
    congr 1
    rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm]
  unfold IsPP
  rw [key]
  exact proper_div hD (degree_mod_lt _ hD)

lemma isPP_unique {x : RatFunc K} {P Q : K[X]} (hP : IsPP x P) (hQ : IsPP x Q) : P = Q := by
  have h := proper_sub hQ hP
  have : x - ι Q - (x - ι P) = ι (P - Q) := by rw [map_sub]; ring
  rw [this] at h
  exact sub_eq_zero.mp (eq_zero_of_proper_poly h)

lemma isPP_add {x y : RatFunc K} {P Q : K[X]} (hP : IsPP x P) (hQ : IsPP y Q) :
    IsPP (x + y) (P + Q) := by
  have h := proper_add hP hQ
  unfold IsPP; convert h using 1; rw [map_add]; ring

lemma isPP_sub {x y : RatFunc K} {P Q : K[X]} (hP : IsPP x P) (hQ : IsPP y Q) :
    IsPP (x - y) (P - Q) := by
  have h := proper_sub hP hQ
  unfold IsPP; convert h using 1; rw [map_sub]; ring

lemma isPP_C_mul (c : K) {x : RatFunc K} {P : K[X]} (hP : IsPP x P) :
    IsPP (ι (C c) * x) (C c * P) := by
  have h := proper_C_mul c hP
  unfold IsPP; convert h using 1; rw [map_mul]; ring


section LogDeriv

variable [Differential K]

local notation "Δ" T => monomialDerivation (algebraMap K[X] (RatFunc K) T)
local notation "𝒟" T => Differential.implicitDeriv T

lemma isPP_logDeriv_poly (T a : K[X]) (ha : a ≠ 0) :
    IsPP ((Δ T) (ι a) / ι a) ((𝒟 T) a / a) := by
  rw [monomialDerivation_algebraMap_eq_implicitDeriv]
  exact isPP_div _ _ ha

lemma logDeriv_num_denom (T : K[X]) {y : RatFunc K} (hy : y ≠ 0) :
    (Δ T) y / y = (Δ T) (ι y.num) / ι y.num - (Δ T) (ι y.denom) / ι y.denom := by
  have hn : ι y.num ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hy)
  have hd : ι y.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)
  conv_lhs => rw [← RatFunc.num_div_denom y]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma natDegree_div_eq_zero {F G : K[X]} (hG : G ≠ 0) (h : F.natDegree ≤ G.natDegree) :
    (F / G).natDegree = 0 := by
  rcases lt_or_eq_of_le h with h | h
  · by_cases hF : F = 0
    · simp [hF]
    rw [(Polynomial.div_eq_zero_iff hG).mpr (degree_lt_degree h), natDegree_zero]
  · have := Risch.Poly.natDegree_div_add_le F G hG h.ge
    omega

lemma natDegree_implicitDeriv_le {T : K[X]} (hT : T.natDegree ≤ 1) (a : K[X]) :
    ((𝒟 T) a).natDegree ≤ a.natDegree := by
  rw [Risch.Rde.implicitDeriv_apply]
  refine natDegree_add_le_of_degree_le (Risch.Rde.natDegree_mapCoeffs_le a) ?_
  rcases Nat.eq_zero_or_pos a.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, natDegree_zero]; exact Nat.zero_le _
  · refine (natDegree_mul_le).trans ?_
    have := natDegree_derivative_le a
    omega

/-- The polynomial part of a logarithmic derivative, for `deg T ≤ 1`. -/
theorem isPP_logDeriv {T : K[X]} (hT : T.natDegree ≤ 1) {y : RatFunc K} (hy : y ≠ 0) :
    ∃ R : K[X], IsPP ((Δ T) y / y) R ∧ R.natDegree = 0 ∧
      (T = 1 → (∀ c : K, c′ = 0) → R = 0) := by
  have hn := RatFunc.num_ne_zero hy
  have hd := RatFunc.denom_ne_zero y
  refine ⟨(𝒟 T) y.num / y.num - (𝒟 T) y.denom / y.denom, ?_, ?_, ?_⟩
  · rw [logDeriv_num_denom T hy]
    exact isPP_sub (isPP_logDeriv_poly T _ hn) (isPP_logDeriv_poly T _ hd)
  · refine Nat.le_zero.mp ((natDegree_sub_le _ _).trans ?_)
    rw [natDegree_div_eq_zero hn (natDegree_implicitDeriv_le hT _),
      natDegree_div_eq_zero hd (natDegree_implicitDeriv_le hT _)]; simp
  · intro h1 hc
    have hD : Risch.Rde.IsDdt T := ⟨h1, hc⟩
    rw [Risch.Rde.implicitDeriv_of_isDdt hD, Risch.Rde.implicitDeriv_of_isDdt hD,
      (Polynomial.div_eq_zero_iff hn).mpr (degree_derivative_lt hn),
      (Polynomial.div_eq_zero_iff hd).mpr (degree_derivative_lt hd), sub_zero]

end LogDeriv


section Val


variable [CharZero K] [Differential K]

local notation "Δ" T => monomialDerivation (algebraMap K[X] (RatFunc K) T)
local notation "𝒟" T => Differential.implicitDeriv T


lemma val_le_of_dvd {p : K[X]} (hp : Irreducible p) {A B : K[X]} (h : B ∣ A) :
    valuationAt hp (ι A) ≤ valuationAt hp (ι B) := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_right' (valuation_algebraMap_le_one hp _)

lemma val_int_le_one {p : K[X]} (hp : Irreducible p) (e : ℤ) :
    valuationAt hp (e : RatFunc K) ≤ 1 := by
  rw [show (e : RatFunc K) = ι (C (e : K)) by simp]
  exact valuation_algebraMap_le_one hp _

/-- `Dy/y` has at most a simple pole at `p`, none at a special `p`. -/
lemma val_logDeriv_le (T : K[X]) {p : K[X]} (hp : Irreducible p) {y : RatFunc K} (hy : y ≠ 0) :
    valuationAt hp ((Δ T) y / y) ≤ exp 1 ∧
      (p ∣ (𝒟 T) p → valuationAt hp ((Δ T) y / y) ≤ 1) := by
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hy
  have h1 := valuation_logDeriv_sub_le_one hp T hy he
  set ν := valuationAt hp
  have hsplit : (Δ T) y / y = ((Δ T) y / y - e * ((Δ T) (ι p) / ι p)) + e * ((Δ T) (ι p) / ι p) := by
    ring
  have hP : ν (ι p) = exp (-1 : ℤ) := valuation_algebraMap_self hp
  have hP0 : ι p ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hDp : ν ((Δ T) (ι p) / ι p) ≤ exp 1 := by
    rw [map_div₀, monomialDerivation_algebraMap_eq_implicitDeriv, hP, div_eq_mul_inv, ← exp_neg,
      neg_neg]
    exact mul_le_of_le_one_left' (valuation_algebraMap_le_one hp _)
  have h1e : (1 : ℤᵐ⁰) ≤ exp 1 := by rw [← exp_zero, exp_le_exp]; norm_num
  refine ⟨?_, fun hs => ?_⟩
  · rw [hsplit]
    refine (Valuation.map_add _ _ _).trans (max_le (h1.trans h1e) ?_)
    rw [map_mul]
    exact mul_le_of_le_one_left' (val_int_le_one hp e) |>.trans hDp
  · obtain ⟨c, hc⟩ := hs
    have : (Δ T) (ι p) / ι p = ι c := by
      rw [monomialDerivation_algebraMap_eq_implicitDeriv, hc, map_mul, mul_div_cancel_left₀ _ hP0]
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans (max_le h1 ?_)
    rw [map_mul, this]
    exact mul_le_one' (val_int_le_one hp e) (valuation_algebraMap_le_one hp _)

/-- If `p ~ X` and `DX = η₀·X`, then `p` is special. -/
lemma special_of_assoc_X {T : K[X]} (hT : ∃ η₀ : K, T = C η₀ * X) {p : K[X]}
    (hpX : Associated p X) : p ∣ (𝒟 T) p := by
  obtain ⟨η₀, rfl⟩ := hT
  obtain ⟨u, hu⟩ := id hpX
  have hp : p = (X : K[X]) * ((u⁻¹ : K[X]ˣ) : K[X]) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  have hX : X ∣ (𝒟 (C η₀ * X)) p := by
    rw [hp, Derivation.leibniz, Differential.implicitDeriv_X, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  exact hpX.dvd.trans hX

/-- **Lemma 7.3.1(ii)'s divisibility** (p.251). -/
theorem dvd_key (T : K[X]) (special : Bool)
    (hT : special = true → ∃ η₀ : K, T = C η₀ * X)
    (hN : ∀ p : K[X], Irreducible p → p ∣ (𝒟 T) p → special = true ∧ Associated p X)
    {L LN : K[X]} (k : ℕ) (hL : L ≠ 0) (hLk : L = X ^ k * LN) (hk : special = false → k = 0)
    (hXLN : special = true → ¬ X ∣ LN)
    {y : RatFunc K} (hy : y ≠ 0) {W : K[X]} (hW : ι W = ι L * ((Δ T) y / y))
    {G : K[X]} (hG1 : G ∣ LN) (hG2 : G ∣ (𝒟 T) LN) :
    X ^ k * G ∣ W := by
  by_cases hW0 : W = 0
  · rw [hW0]; exact dvd_zero _
  have hLN : LN ≠ 0 := by rintro rfl; exact hL (by rw [hLk, mul_zero])
  have hG0 : G ≠ 0 := by rintro rfl; exact hLN (zero_dvd_iff.mp hG1)
  have hZ0 : X ^ k * G ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hG0
  have hιZ : ι (X ^ k * G) ≠ 0 := RatFunc.algebraMap_ne_zero hZ0
  set x := ι W / ι (X ^ k * G) with hx
  suffices hv : ∀ (p : K[X]) (hp : Irreducible p), valuationAt hp x ≤ 1 by
    have := eq_algebraMap_num_of_valuation_le_one hv
    refine ⟨x.num, ?_⟩
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_mul, ← this, hx, mul_div_cancel₀ _ hιZ]
  intro p hp
  set ν := valuationAt hp
  have hνZ : ν (ι (X ^ k * G)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hιZ
  rw [hx, map_div₀, div_le_one₀ (zero_lt_iff.mpr hνZ)]
  have hνW : ν (ι W) = ν (ι L) * ν ((Δ T) y / y) := by rw [hW, map_mul]
  have hνL : ν (ι L) = ν (ι (X ^ k)) * ν (ι LN) := by rw [hLk, map_mul, map_mul]
  have hνZ' : ν (ι (X ^ k * G)) = ν (ι (X ^ k)) * ν (ι G) := by rw [map_mul, map_mul]
  have hlog := val_logDeriv_le T hp hy
  by_cases hs : p ∣ (𝒟 T) p
  · -- special: `p ~ t`
    obtain ⟨hst, hpX⟩ := hN p hp hs
    have hpLN : ¬ p ∣ LN := fun h => hXLN hst (hpX.dvd_iff_dvd_left.mp h)
    have hGv : ν (ι G) = 1 :=
      (valuation_algebraMap_eq_one_iff hp _).mpr fun h => hpLN (h.trans hG1)
    have hLNv : ν (ι LN) = 1 := (valuation_algebraMap_eq_one_iff hp _).mpr hpLN
    rw [hνW, hνZ', hGv, mul_one, hνL, hLNv, mul_one]
    exact mul_le_of_le_one_right' (hlog.2 hs)
  · -- normal
    have hpXk : ¬ p ∣ X ^ k := by
      intro h
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, pow_zero] at h; exact hp.not_isUnit (isUnit_of_dvd_one h)
      · have hst : special = true := by
          by_contra hc; simp only [Bool.not_eq_true] at hc; have := hk hc; omega
        have hpX := hp.associated_of_dvd irreducible_X (hp.prime.dvd_of_dvd_pow h)
        exact hs (special_of_assoc_X (hT hst) hpX)
    have hXv : ν (ι (X ^ k)) = 1 := (valuation_algebraMap_eq_one_iff hp _).mpr hpXk
    rw [hνW, hνZ', hXv, one_mul, hνL, hXv, one_mul]
    by_cases hpLN : p ∣ LN
    · have hlt := (valuation_algebraMap_lt_one_iff hp LN).mpr hpLN
      obtain ⟨e, he⟩ := exists_valuation_eq_exp hp (RatFunc.algebraMap_ne_zero hLN)
      have he0 : 0 < e := by
        rw [he, ← exp_zero, exp_lt_exp] at hlt; omega
      have hnorm : IsNormalPoly T p := (Irreducible.coprime_iff_not_dvd hp).mpr hs
      have hD := Risch.Rde.valuation_implicitDeriv_poly hp hnorm hLN he he0
      have hGD := val_le_of_dvd hp hG2
      rw [hD] at hGD
      refine le_trans ?_ hGD
      rw [he, show -(e - 1) = -e + 1 by ring, exp_add]
      exact mul_le_mul_right hlog.1 _
    · have hGv : ν (ι G) = 1 :=
        (valuation_algebraMap_eq_one_iff hp _).mpr fun h => hpLN (h.trans hG1)
      have h3 : ν (ι LN) * ν ((Δ T) y / y) = ν (ι W) := by rw [hνW, hνL, hXv, one_mul]
      rw [hGv, h3]
      exact valuation_algebraMap_le_one hp _


end Val

end Risch.Exp.OracleSpec.GD

namespace Risch.Exp.OracleSpec.GD

open CompPoly

variable {K : Type} [Field K] [DecidableEq K]

local notation "ι" => algebraMap K[X] (RatFunc K)

lemma toRF_eq (f : Frac K) :
    Frac.toRF f = ι (f.1.num : K[X]) / ι (f.1.den : K[X]) := rfl

lemma den_toPoly_ne_zero (f : Frac K) : (f.1.den : K[X]) ≠ 0 := fun h =>
  f.1.den_ne_zero ((CPolynomial.toPoly_eq_zero_iff _).mp h)

lemma isPP_frac (f : Frac K) :
    IsPP (Frac.toRF f) (CPolynomial.divR f.1.num f.1.den : K[X]) := by
  rw [toPoly_divR, toRF_eq]
  exact isPP_div _ _ (den_toPoly_ne_zero f)

lemma toRF_of_asPoly {f : Frac K} {r : Poly K} (h : asPoly f = some r) :
    Frac.toRF f = ι (r : K[X]) := by
  unfold asPoly at h
  split_ifs at h with hd
  cases h
  rw [toRF_eq, hd, CPolynomial.toPoly_one, map_one, div_one]

end Risch.Exp.OracleSpec.GD

namespace Risch.Exp.OracleSpec


section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

open CompPoly GD

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- `intOfG` reads integers (Group A's `intOfG_int`, reproved here). -/
theorem GD.intOfG_intCast (hL : ToRatLawful K) (m : ℤ) : intOfG (m : K) = some m := by
  unfold intOfG
  have h : ToRat.toRat? (m : K) = some (m : ℚ) := by
    have := hL.2 (m : ℚ); rwa [Rat.cast_intCast] at this
  rw [h]; simp [Rat.den_intCast, Rat.num_intCast]

/-- `candG` is `m` or "failed", in model terms. -/
theorem GD.candG_cases (hL : ToRatLawful K) (exact special : Bool) (tp : Poly K)
    (hTdeg : (tp : K[X]).natDegree ≤ 1)
    (hTsp : special = true → ∃ η₀ : K, (tp : K[X]) = C η₀ * X)
    (hTex : exact = true → (tp : K[X]) = 1 ∧ ∀ c : K, c′ = 0)
    (hN : ∀ p : K[X], Irreducible p → p ∣ Differential.implicitDeriv (tp : K[X]) p →
        special = true ∧ Associated p X)
    {η α : Frac K} {m : ℤ} {y : RatFunc K} (hy : y ≠ 0)
    (hmod : Frac.toRF α =
      (m : RatFunc K) * Frac.toRF η + monomialDerivation (ι (tp : K[X])) y / y) :
    candG exact special tp η α = some (some m) ∨ candG exact special tp η α = none := by
  obtain ⟨R, hRpp, hR0, hRe⟩ := isPP_logDeriv hTdeg hy
  have hRe' : exact = true → R = 0 := fun he => hRe (hTex he).1 (hTex he).2
  have hint : intOfG (m : K) = some m := intOfG_intCast hL m
  dsimp only [candG]
  set p := CPolynomial.divR α.1.num α.1.den with hp
  set q := CPolynomial.divR η.1.num η.1.den with hq
  have hPQ : (p : K[X]) = C (m : K) * q + R := by
    refine isPP_unique (isPP_frac α) ?_
    rw [hmod, show (m : RatFunc K) = ι (C (m : K)) by simp]
    exact isPP_add (isPP_C_mul _ (isPP_frac η)) hRpp
  have hcoeff : ∀ i, p.coeff i = (m : K) * q.coeff i + R.coeff i := fun i => by
    rw [CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, hPQ, coeff_add, coeff_C_mul]
  by_cases hb1 : (exact = true ∧ q ≠ 0) ∨ 0 < q.natDegree
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb1)]
    left
    have hQ0 : q ≠ 0 := by
      rcases hb1 with h | h
      · exact h.2
      · intro h0; rw [h0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero] at h; simp at h
    have hR1 : ∀ i, (i < if exact = true then 0 else 1) ∨ R.coeff i = 0 := fun i => by
      by_cases he : exact = true
      · right; rw [hRe' he, coeff_zero]
      · rcases Nat.eq_zero_or_pos i with hi | hi
        · left; simp [he, hi]
        · right; exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hRn : R.coeff q.natDegree = 0 := by
      rcases hb1 with h | h
      · rw [hRe' h.1, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hlc : q.leadingCoeff ≠ 0 := by
      rw [CPolynomial.leadingCoeff_toPoly]
      exact leadingCoeff_ne_zero.mpr ((CPolynomial.toPoly_eq_zero_iff _).not.mpr hQ0)
    have hs : q.leadingCoeff⁻¹ * p.coeff q.natDegree = (m : K) := by
      rw [hcoeff, hRn, add_zero]
      have : q.coeff q.natDegree = q.leadingCoeff := by
        rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.coeff_toPoly,
          CPolynomial.natDegree_toPoly]; rfl
      rw [this]; field_simp
    have hall : ((List.range (max p.natDegree q.natDegree + 1)).all fun i =>
        decide (i < if exact = true then 0 else 1) ||
          decide (p.coeff i = q.leadingCoeff⁻¹ * p.coeff q.natDegree * q.coeff i)) = true := by
      rw [List.all_eq_true]
      intro i _
      rw [hs]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hR1 i with h | h
      · exact Or.inl h
      · right; rw [hcoeff, h, add_zero]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), hs, hint]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hb1)]
  have hb2 : ¬ ((exact = true ∧ p ≠ 0) ∨ 0 < p.natDegree) := by
    rintro (⟨he, hp0⟩ | hpos)
    · have hq0 : q = 0 := by
        by_contra hq0; exact hb1 (Or.inl ⟨he, hq0⟩)
      apply hp0
      apply (CPolynomial.toPoly_eq_zero_iff _).mp
      rw [hPQ, hRe' he, hq0, CPolynomial.toPoly_zero, mul_zero, add_zero]
    · have hq0 : (q : K[X]).natDegree = 0 := by
        rw [← CPolynomial.natDegree_toPoly]; omega
      rw [CPolynomial.natDegree_toPoly, hPQ] at hpos
      have := natDegree_add_le (C (m : K) * (q : K[X])) R
      have := natDegree_C_mul_le (m : K) (q : K[X])
      omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hb2)]
  set l := lcmX α.1.den η.1.den with hl
  set k := (if special = true then ordX l else 0) with hkdef
  set ln := CPolynomial.divR l (CPolynomial.X ^ k) with hln
  set Z := CPolynomial.X ^ k * CPolynomial.gcdU ln (Poly.polyDM tp ln) with hZ
  split_ifs with hz0
  · right; rfl
  -- the model data
  set T : K[X] := (tp : K[X]) with hT
  set L : K[X] := (l : K[X]) with hLdef
  have hl0 : l ≠ 0 := (lcmX_spec _ _).2.2 α.1.den_ne_zero η.1.den_ne_zero
  have hL : L ≠ 0 := (CPolynomial.toPoly_eq_zero_iff _).not.mpr hl0
  have hk : special = false → k = 0 := fun h => by simp [hkdef, h]
  have hdvdk : (X : K[X]) ^ k ∣ L := by
    by_cases hs : special = true
    · have : k = L.natTrailingDegree := by simp only [hkdef, hs, ite_true]; exact ordX_eq l
      rw [this]
      exact X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
    · rw [hk (by simpa using hs), pow_zero]; exact one_dvd _
  have hLN : (ln : K[X]) = L / X ^ k := by
    rw [hln, toPoly_divR, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  have hLk : L = X ^ k * (ln : K[X]) := by
    rw [hLN, EuclideanDomain.mul_div_cancel' (pow_ne_zero _ X_ne_zero) hdvdk]
  have hXLN : special = true → ¬ X ∣ (ln : K[X]) := by
    rintro hs ⟨c, hc⟩
    have hkt : k = L.natTrailingDegree := by simp only [hkdef, hs, ite_true]; exact ordX_eq l
    have h1 : L.coeff k = 0 := by
      rw [hLk, hc, ← mul_assoc, ← pow_succ, coeff_X_pow_mul']
      simp
    rw [hkt] at h1
    exact hL (trailingCoeff_eq_zero.mp h1)
  set G : K[X] := (CPolynomial.gcdU ln (Poly.polyDM tp ln) : K[X]) with hGdef
  have hG : G = normalize (EuclideanDomain.gcd (ln : K[X]) (Differential.implicitDeriv T ln)) := by
    rw [hGdef, CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
      Poly.toPoly_polyDM]
  have hG1 : G ∣ (ln : K[X]) := by rw [hG, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_left _ _
  have hG2 : G ∣ Differential.implicitDeriv T ln := by
    rw [hG, normalize_dvd_iff]; exact EuclideanDomain.gcd_dvd_right _ _
  have hZP : (Z : K[X]) = X ^ k * G := by
    rw [hZ, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]
  have hZ0 : Z ≠ 0 := by rintro h0; rw [h0] at hz0; exact hz0 (by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, natDegree_zero])
  have hZP0 : (Z : K[X]) ≠ 0 := (CPolynomial.toPoly_eq_zero_iff _).not.mpr hZ0
  rcases hA : asPoly (ofP l * α) with _ | lu
  · right; rfl
  rcases hB : asPoly (ofP l * η) with _ | lw
  · right; rfl
  dsimp only
  have hLU : ι (lu : K[X]) = ι L * Frac.toRF α := by
    rw [← toRF_of_asPoly hA, Frac.toRF_mul, toRF_ofP]
  have hLW : ι (lw : K[X]) = ι L * Frac.toRF η := by
    rw [← toRF_of_asPoly hB, Frac.toRF_mul, toRF_ofP]
  have hW : ι ((lu : K[X]) - C (m : K) * lw) =
      ι L * (monomialDerivation (ι T) y / y) := by
    rw [map_sub, map_mul, hLU, hLW, hmod]; simp; ring
  have hdiv := dvd_key T special hTsp hN k hL hLk hk hXLN hy hW hG1 hG2
  rw [← hZP] at hdiv
  have hr : CPolynomial.modU lu Z = CPolynomial.C (m : K) * CPolynomial.modU lw Z := by
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.modU_toPoly _ _ hZ0,
      CPolynomial.modU_toPoly _ _ hZ0]
    refine sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (p := (Z : K[X])) ?_ ?_)
    · have : (lu : K[X]) % Z - C (m : K) * ((lw : K[X]) % Z) =
          ((lu : K[X]) - C (m : K) * lw) - Z * ((lu : K[X]) / Z - C (m : K) * ((lw : K[X]) / Z)) := by
        rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div]; ring
      rw [this]
      exact dvd_sub hdiv (dvd_mul_right _ _)
    · refine (degree_sub_le _ _).trans_lt (max_lt (degree_mod_lt _ hZP0) ?_)
      rw [← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt (degree_mod_lt _ hZP0)
  rcases hF : List.find? (fun i => decide ((CPolynomial.modU lw Z).coeff i ≠ 0))
      (List.range Z.natDegree) with _ | i
  · right; rfl
  left
  dsimp only
  have hi := List.find?_some hF
  simp only [decide_eq_true_eq] at hi
  have hs : ((CPolynomial.modU lw Z).coeff i)⁻¹ * (CPolynomial.modU lu Z).coeff i = (m : K) := by
    rw [CPolynomial.coeff_toPoly] at hi
    rw [hr, CPolynomial.coeff_toPoly, CPolynomial.coeff_toPoly, CPolynomial.toPoly_mul,
      CPolynomial.C_toPoly, coeff_C_mul]
    field_simp
  rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hr), hint]

/-- **Lemma 7.3.1's candidate is correct** (p.251): if `α = m·η + Dz/z`, the candidate is `m` or
"failed", never "no". Shapes: `special = false` is a primitive level (`tp = C η₀`), `special =
true` a hyperexponential one (`tp = C η₀·t`); `exact` needs `Dt = 1` over constants. `hN`: the only
special irreducibles are `t` (and none at a primitive level). -/
theorem candG_correct (hL : ToRatLawful K) (exact special : Bool) (tp : Poly K)
    (hshape : (special = false ∧ ∃ η₀ : K, tp = CompPoly.CPolynomial.C η₀) ∨
      (special = true ∧ ∃ η₀ : K, tp = CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X))
    (hexact : exact = true → special = false ∧ tp = CompPoly.CPolynomial.C 1 ∧ ∀ c : K, c′ = 0)
    (hN : ∀ p : K[X], Irreducible p →
      p ∣ Differential.implicitDeriv (CompPoly.CPolynomial.toPoly tp) p →
        special = true ∧ Associated p X)
    {η α z : Frac K} {m : ℤ} (hz : z ≠ 0)
    (h : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
      α = (m : Frac K) * η + z′ / z) :
    candG exact special tp η α ≠ some none ∧
      ∀ M : ℤ, candG exact special tp η α = some (some M) → M = m := by
  have hTdeg : (tp : K[X]).natDegree ≤ 1 := by
    rcases hshape with ⟨-, η₀, rfl⟩ | ⟨-, η₀, rfl⟩
    · rw [CPolynomial.C_toPoly, natDegree_C]; exact Nat.zero_le _
    · rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.X_toPoly]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hTsp : special = true → ∃ η₀ : K, (tp : K[X]) = C η₀ * X := by
    intro hs
    rcases hshape with ⟨hs', -⟩ | ⟨-, η₀, rfl⟩
    · rw [hs] at hs'; exact absurd hs' (by decide)
    · exact ⟨η₀, by rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.X_toPoly]⟩
  have hTex : exact = true → (tp : K[X]) = 1 ∧ ∀ c : K, c′ = 0 := by
    intro he
    obtain ⟨-, htp, hc⟩ := hexact he
    exact ⟨by rw [htp, CPolynomial.C_toPoly, C_1], hc⟩
  have hy : Frac.toRF z ≠ 0 := fun h0 => hz (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm))
  have h' : α = (m : Frac K) * η + Frac.derivation tp z / z := h
  have hmod : Frac.toRF α = (m : RatFunc K) * Frac.toRF η +
      monomialDerivation (ι (tp : K[X])) (Frac.toRF z) / Frac.toRF z := by
    rw [h', Frac.toRF_add, Frac.toRF_mul, Frac.toRF_intCast, Frac.toRF_div, Frac.toRF_derivation,
      monomialDerivation_apply]
    rfl
  rcases GD.candG_cases hL exact special tp hTdeg hTsp hTex hN hy hmod with hc | hc <;> rw [hc]
  · exact ⟨by simp, fun M hM => by simp only [Option.some.injEq] at hM; exact hM.symm⟩
  · exact ⟨by simp, fun M hM => by simp at hM⟩


end Generic

end Risch.Exp.OracleSpec

