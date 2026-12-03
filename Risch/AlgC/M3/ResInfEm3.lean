import Risch.AlgC.M3.InfDefs
import Risch.AlgC.M3.ResInfAt3

/-!
# ADR 0060 stage S3: `infCoef` read as a power-series coefficient, and the residue of `a·y^{e·m}` at a
place over `∞` (cyclic-specific)

`infCoef_eq`: `infCoef n T num den m = −e·Σ_j/lc den`, `Σ = rev(num)·Dn⁻¹·Q^m` (`Dn = rev(den)/lc den`,
`Qᵍ = rev(T)/lc T`, `Q(0) = 1`), `j = deg num + d·m/g + 1 − deg den`.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5

local notation "tp" => CPolynomial.toPoly

lemma sget_revP (a : PQ) (i : ℕ) : sget (revP a) i = (Polynomial.reverse (tp a)).coeff i := by
  rw [Polynomial.coeff_reverse, ← CPolynomial.natDegree_toPoly]
  by_cases hi : i ≤ a.natDegree
  · rw [Polynomial.revAt_le hi, sget, revP, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
      List.getElem_range, CPolynomial.coeff_toPoly]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), sget, revP,
      List.getD_eq_default _ _ (by simp; omega), Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [← CPolynomial.natDegree_toPoly]; omega)]

lemma psL_revP (a : PQ) : psL (revP a) = ((Polynomial.reverse (tp a) : ℚ[X]) : PowerSeries ℚ) := by
  ext i; rw [psL, PowerSeries.coeff_mk, sget_revP, Polynomial.coeff_coe]

lemma sget_map_div (l : List ℚ) (c : ℚ) (i : ℕ) : sget (l.map (· / c)) i = sget l i / c := by
  simp only [sget, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

lemma psL_map_div (l : List ℚ) (c : ℚ) : psL (l.map (· / c)) = PowerSeries.C c⁻¹ * psL l := by
  ext i; rw [psL, psL, PowerSeries.coeff_mk, sget_map_div, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
    div_eq_inv_mul]

/-- `sMul` reads products. -/
lemma sMul_read (K : ℕ) (a b : List ℚ) (A B : PowerSeries ℚ) (ha : ∀ i < K, sget a i = PowerSeries.coeff i A)
    (hb : ∀ i < K, sget b i = PowerSeries.coeff i B) (k : ℕ) (hk : k < K) :
    sget (sMul K a b) k = PowerSeries.coeff k (A * B) := by
  rw [sMul, sget, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [ha i (by omega), hb (k - i) (by omega)]

/-- `Dn = rev(den)/lc den` (ℚ⟦t⟧), `Dn(0) = 1`. -/
noncomputable def dnPS (den : PQ) : PowerSeries ℚ :=
  PowerSeries.C den.leadingCoeff⁻¹ * ((Polynomial.reverse (tp den) : ℚ[X]) : PowerSeries ℚ)

/-- `Q = (rev(T)/lc T)^{1/g}`, `Q(0) = 1`. -/
noncomputable def qPS (g : ℕ) (T : PQ) : PowerSeries ℚ :=
  PowerSeries.mk (rootC g 1 (sget ((revP T).map (· / T.leadingCoeff))))

/-- `Σ = rev(num)·Dn⁻¹·Q^m`. -/
noncomputable def sigPS (g : ℕ) (T num den : PQ) (m : ℕ) : PowerSeries ℚ :=
  ((Polynomial.reverse (tp num) : ℚ[X]) : PowerSeries ℚ) * (dnPS den)⁻¹ * qPS g T ^ m

lemma sget_revP_zero_div {a : PQ} (ha : a ≠ 0) : sget ((revP a).map (· / a.leadingCoeff)) 0 = 1 := by
  rw [sget_map_div, sget_revP, Polynomial.coeff_zero_reverse, ← CPolynomial.leadingCoeff_toPoly]
  have : a.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly, ne_eq, Polynomial.leadingCoeff_eq_zero]
    intro h0; exact ha (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  exact div_self this

/-- **`infCoef` as a coefficient** (nondegenerate case). -/
lemma infCoef_eq (n : ℕ) (T num den : PQ) (m : ℕ) (hg : 1 ≤ Nat.gcd n T.natDegree) (hT : T ≠ 0)
    (hnum : num ≠ 0) (hden : den ≠ 0)
    (hj : 0 ≤ (num.natDegree : ℤ) + ((T.natDegree * m / Nat.gcd n T.natDegree : ℕ) : ℤ) + 1 - den.natDegree) :
    infCoef n T num den m = -(((n / Nat.gcd n T.natDegree : ℕ) : ℚ) *
      PowerSeries.coeff ((num.natDegree : ℤ) + ((T.natDegree * m / Nat.gcd n T.natDegree : ℕ) : ℤ) + 1 -
        den.natDegree).toNat (sigPS (Nat.gcd n T.natDegree) T num den m)) / den.leadingCoeff := by
  set g := Nat.gcd n T.natDegree
  set jz : ℤ := (num.natDegree : ℤ) + ((T.natDegree * m / g : ℕ) : ℤ) + 1 - den.natDegree with hjz
  have hif : (num == 0 || den == 0 || decide (jz < 0)) = false := by
    simp [hnum, hden, not_lt.2 hj]
  simp only [infCoef, ← hjz]
  rw [if_neg (by rw [hif]; exact Bool.false_ne_true)]
  congr 3
  set j := jz.toNat
  have hDn0 := sget_revP_zero_div hden
  have hTn0 := sget_revP_zero_div hT
  have hA : ∀ i < j + 1, sget (revP num) i = PowerSeries.coeff i
      ((Polynomial.reverse (tp num) : ℚ[X]) : PowerSeries ℚ) := fun i _ => by
    rw [← psL_revP, psL, PowerSeries.coeff_mk]
  have hD : ∀ i < j + 1, sget (powSer (-1) ((revP den).map (· / den.leadingCoeff)) (j + 1)) i =
      PowerSeries.coeff i (dnPS den)⁻¹ := fun i hi => by
    rw [powSer_inv _ hDn0 _ _ hi, psL_map_div, psL_revP]; rfl
  have hQ : ∀ i < j + 1, sget (powSer ((m : ℚ) / g) ((revP T).map (· / T.leadingCoeff)) (j + 1)) i =
      PowerSeries.coeff i (qPS g T ^ m) := fun i hi => powSer_root g hg _ hTn0 m _ i hi
  rw [sMul_read (j + 1) _ _ _ _ (fun i hi => sMul_read (j + 1) _ _ _ _ hA hD i hi) hQ j (by omega)]
  rfl

section Congr

variable {Ck : Type} [Field Ck] [CharZero Ck]

lemma eval₂_ι₀_eq_aeval (P : ℚ[X]) (σ : LaurentSeries Ck) :
    P.eval₂ (ι₀ Ck) σ = Polynomial.aeval σ (P.map (algebraMap ℚ Ck)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext q
  simp [ι₀, Risch.GCInt.C_eq_algebraMap']

/-- Polynomials agreeing below `K` differ at `σ` (order `≥ E ≥ 0`) by order `≥ K·E`. -/
lemma eval_congr {σ : LaurentSeries Ck} {E : ℤ} (hE : 0 ≤ E) (hσ : (E : WithTop ℤ) ≤ σ.orderTop) (K : ℕ)
    (P₁ P₂ : ℚ[X]) (h : ∀ i < K, P₁.coeff i = P₂.coeff i) :
    ((K * E : ℤ) : WithTop ℤ) ≤ (P₁.eval₂ (ι₀ Ck) σ - P₂.eval₂ (ι₀ Ck) σ).orderTop := by
  rw [← Polynomial.eval₂_sub]
  exact eval_pos_orderTop hE hσ _ K fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]

/-- `trunc` congruences: `(trunc f)ᵃ ≡ fᵃ`, `trunc(f)·trunc(g) ≡ f·g` below `K`. -/
lemma coeff_trunc_pow_lt (f : PowerSeries ℚ) (K a i : ℕ) (hi : i < K) :
    ((PowerSeries.trunc K f) ^ a).coeff i = PowerSeries.coeff i (f ^ a) := by
  have h := congrArg (fun P : ℚ[X] => P.coeff i) (PowerSeries.trunc_trunc_pow f K a)
  simp only [PowerSeries.coeff_trunc, if_pos hi] at h
  rw [← h, ← Polynomial.coeff_coe, Polynomial.coe_pow]

lemma coeff_mul_trunc_lt (P : ℚ[X]) (f : PowerSeries ℚ) (K i : ℕ) (hi : i < K) :
    (P * PowerSeries.trunc K f).coeff i = PowerSeries.coeff i ((P : PowerSeries ℚ) * f) := by
  rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h2 : ij.2 ≤ i := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega
  rw [PowerSeries.coeff_trunc, if_pos (by omega), Polynomial.coeff_coe]

end Congr

end Risch.AlgC.M3
