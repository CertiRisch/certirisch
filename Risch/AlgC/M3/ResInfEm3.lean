import Risch.AlgC.M3.InfDefs
import Risch.AlgC.M3.ResInfAt3

/-!
# ADR 0060 stage S3: `infCoef` read as a power-series coefficient, and the residue of `a·y^{e·m}` at a
place over `∞` (cyclic-specific)

`infCoef_eq`: `infCoef n T num den m = −e·Σ_j/lc den`, `Σ = rev(num)·Dn⁻¹·Q^m` (`Dn = rev(den)/lc den`,
`Qᵍ = rev(T)/lc T`, `Q(0) = 1`), `j = deg num + d·m/g + 1 − deg den`.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Risch.Hyp Risch.Hyp.Laurent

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

section Main

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] {L : Type} [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] {inp : AlgInput}

/-- `Q(0) = 1`, `Qᵍ = rev(T)/lc T`. -/
lemma qPS_facts {g : ℕ} (hg : 1 ≤ g) {T : PQ} (hT : T ≠ 0) :
    PowerSeries.coeff 0 (qPS g T) = 1 ∧
      qPS g T ^ g = PowerSeries.C T.leadingCoeff⁻¹ * ((Polynomial.reverse (tp T) : ℚ[X]) : PowerSeries ℚ) := by
  have hTn0 := sget_revP_zero_div hT
  refine ⟨by rw [qPS, PowerSeries.coeff_mk, rootC_zero], ?_⟩
  rw [qPS, rootC_pow g 1 _ (by rw [one_pow, hTn0]) (by rw [one_pow, mul_one]; exact_mod_cast (show g ≠ 0 by omega))]
  rw [← psL_revP, ← psL_map_div]; rfl

/-- **The residue of `num/den·y^{e·m}` at a place over `∞`** (cyclic-specific): with `s = φ(x)` of order
`−E < 0`, `V = φ(y)ᵉ·s^{−d/g}`, `u = V(0)` and `c = deg num − deg den + (d/g)·m`, it is
`ord(s)·u^m·lc(den)⁻¹·Σ_{c+1}` (`Σ = rev(num)·Dn⁻¹·Q^m`; `0` if `c + 1 < 0`). -/
theorem res_inf_em (hS : kumSqf inp.C = true) {T : PQ} (hT : superF inp.C = some T) (R : AlgReal inp Ck L)
    (p : DPlace Ck L) {E : ℤ} (hE : 0 < E) (hx : (p.φ R.x).orderTop = ((-E : ℤ) : WithTop ℤ))
    (num den : PQ) (hden : den ≠ 0) (m : ℕ) :
    p.res (R.vx num / R.vx den * R.y ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree * m)) =
      ((p.φ R.x).order : Ck) *
        (p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) *
          p.φ R.x ^ (-((T.natDegree / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ))).coeff 0 ^ m *
        algebraMap ℚ Ck den.leadingCoeff⁻¹ *
        (if 0 ≤ (num.natDegree : ℤ) - den.natDegree + ((T.natDegree / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ) * m + 1
          then algebraMap ℚ Ck (PowerSeries.coeff ((num.natDegree : ℤ) - den.natDegree +
            ((T.natDegree / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ) * m + 1).toNat
              (sigPS (Nat.gcd inp.C.n T.natDegree) T num den m)) else 0) := by
  classical
  obtain ⟨hVg, hVo, heE, hug⟩ := infV_facts hS hT R p hE hx
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hS hT
  set n := inp.C.n
  set g := Nat.gcd n T.natDegree with hgdef
  set e := n / g
  set d' := T.natDegree / g
  set s := p.φ R.x with hsdef
  set Y := p.φ R.y with hYdef
  set V := Y ^ e * s ^ (-(d' : ℤ)) with hVdef
  set u := V.coeff 0 with hudef
  set c : ℤ := (num.natDegree : ℤ) - den.natDegree + (d' : ℤ) * m with hc
  have hs0 : s ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at hx; exact WithTop.top_ne_coe hx
  set σ := s⁻¹ with hσdef
  have hσo : σ.orderTop = ((E : ℤ) : WithTop ℤ) := by
    have h1 := Risch.GC.orderTop_zpow hx (-1)
    rw [zpow_neg_one] at h1; rw [h1]; congr 1; ring
  have hσE : ((E : ℤ) : WithTop ℤ) ≤ σ.orderTop := hσo.ge
  have hσ1 : ((1 : ℤ) : WithTop ℤ) ≤ σ.orderTop := le_trans (by exact_mod_cast hE) hσE
  have hE0 : (0 : ℤ) ≤ E := hE.le
  letI : Invertible s := invertibleOfNonzero hs0
  -- the pieces as series in `σ`
  set A : ℚ[X] := Polynomial.reverse (tp num) with hA
  set Dr : ℚ[X] := Polynomial.reverse (tp den) with hDr
  have hrevE : ∀ q : PQ, p.φ (R.vx q) = (Polynomial.reverse (tp q)).eval₂ (ι₀ Ck) σ * s ^ q.natDegree := by
    intro q
    rw [φ_vx, ← Polynomial.eval₂_reverse_mul_pow (ι₀ Ck) s (tp q), invOf_eq_inv, CPolynomial.natDegree_toPoly]
  have hlcD : den.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly, ne_eq, Polynomial.leadingCoeff_eq_zero]
    intro h0; exact hden (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hDr0 : (Dr.eval₂ (ι₀ Ck) σ).orderTop = 0 := by
    have hc0 : (Dr.eval₂ (ι₀ Ck) σ).coeff 0 = algebraMap ℚ Ck den.leadingCoeff := by
      rw [eval_pos_coeff_zero hσ1, hDr, Polynomial.coeff_zero_reverse, ← CPolynomial.leadingCoeff_toPoly]
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc0]; exact (_root_.map_ne_zero _).2 hlcD)
    · simpa using eval_pos_orderTop (le_refl 0) (le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by norm_num)) hσ1)
        Dr 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hDrne : Dr.eval₂ (ι₀ Ck) σ ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hDr0; exact WithTop.top_ne_coe hDr0
  -- `Y^{e m} = V^m·s^{d' m}`
  have hYe : Y ^ e = V * s ^ (d' : ℤ) := by
    rw [hVdef, mul_assoc, ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, mul_one]
  have hYem : Y ^ (e * m) = V ^ m * s ^ ((d' : ℤ) * m) := by
    rw [pow_mul, hYe, mul_pow, ← zpow_natCast (s ^ (d' : ℤ)), ← zpow_mul]
  -- the integrand
  set I := p.φ (R.vx num / R.vx den * R.y ^ (e * m)) with hIdef
  have hI : I = s ^ c * (A.eval₂ (ι₀ Ck) σ * V ^ m / Dr.eval₂ (ι₀ Ck) σ) := by
    rw [hIdef, map_mul, map_div₀, hrevE, hrevE, map_pow, ← hYdef, hYem]
    rw [hc, zpow_add₀ hs0, zpow_sub₀ hs0, zpow_natCast, zpow_natCast, ← hA, ← hDr]
    field_simp
  -- the truncations
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hT0 : T ≠ 0 := by
    intro h0; rw [h0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero] at hd2; omega
  obtain ⟨hQ0, hQg⟩ := qPS_facts hg1 hT0
  set K : ℕ := (c + 2).toNat + 1 with hK
  set Q := qPS g T with hQdef
  set Qt : ℚ[X] := PowerSeries.trunc K Q with hQt
  set Qm : ℚ[X] := PowerSeries.trunc K (Q ^ m) with hQm
  set Sg := sigPS g T num den m with hSg
  set Pi : ℚ[X] := PowerSeries.trunc K Sg with hPi
  set F : ℚ[X] := Polynomial.C T.leadingCoeff⁻¹ * Polynomial.reverse (tp T) with hF
  set Dn : ℚ[X] := Polynomial.C den.leadingCoeff⁻¹ * Dr with hDn
  have hKE : ((K * E : ℤ) : WithTop ℤ) ≥ ((K * E : ℤ) : WithTop ℤ) := le_rfl
  -- (1) `V ≈ u·Qt(σ)`
  have hlcT : T.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly, ne_eq, Polynomial.leadingCoeff_eq_zero]
    intro h0; exact hT0 (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hug; exact (_root_.map_ne_zero _).2 hlcT hug.symm
  set W := HahnSeries.C u * (Qt.eval₂ (ι₀ Ck) σ) with hW
  have hev0 : ∀ P : ℚ[X], ((0 : ℤ) : WithTop ℤ) ≤ ((P.eval₂ (ι₀ Ck) σ)).orderTop := fun P => by
    simpa using eval_pos_orderTop (le_refl 0) (le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by norm_num)) hσ1) P 0
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hC0 : ∀ a : Ck, ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C a).orderTop := fun a => by
    by_cases ha : a = 0
    · rw [ha, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · rw [HahnSeries.C_apply, HahnSeries.orderTop_single ha]
  have hW0 : ((0 : ℤ) : WithTop ℤ) ≤ W.orderTop := by
    rw [hW, HahnSeries.orderTop_mul]; exact le_trans (by simp) (add_le_add (hC0 u) (hev0 Qt))
  have hWc : W.coeff 0 = u := by
    rw [hW, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, eval_pos_coeff_zero hσ1, hQt,
      PowerSeries.coeff_trunc, if_pos (by omega), hQ0, map_one, mul_one]
  have hι : ∀ q : ℚ, ι₀ Ck q = HahnSeries.C (algebraMap ℚ Ck q) := fun q => rfl
  have hFc : ∀ i < K, F.coeff i = (Qt ^ g).coeff i := fun i hi => by
    rw [hQt, coeff_trunc_pow_lt _ _ _ _ hi, hQg, hF, ← Polynomial.coeff_coe, Polynomial.coe_mul, Polynomial.coe_C]
  have hVgW : V ^ g - W ^ g = ι₀ Ck T.leadingCoeff * ((F.eval₂ (ι₀ Ck) σ) - ((Qt ^ g).eval₂ (ι₀ Ck) σ)) := by
    have h1 : V ^ g = ι₀ Ck T.leadingCoeff * (F.eval₂ (ι₀ Ck) σ) := by
      rw [hVg, hF, Polynomial.eval₂_mul, Polynomial.eval₂_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlcT,
        map_one, one_mul]
    have h2 : W ^ g = ι₀ Ck T.leadingCoeff * ((Qt ^ g).eval₂ (ι₀ Ck) σ) := by
      rw [hW, mul_pow, ← map_pow, hug, Polynomial.eval₂_pow]; rfl
    rw [h1, h2, mul_sub]
  have hVWg : ((K * E : ℤ) : WithTop ℤ) ≤ (V ^ g - W ^ g).orderTop := by
    rw [hVgW, HahnSeries.orderTop_mul]
    calc ((K * E : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + ((K * E : ℤ) : WithTop ℤ) := by simp
      _ ≤ _ := add_le_add (by rw [hι]; exact hC0 _) (eval_congr hE0 hσE K F (Qt ^ g) hFc)
  have hVW : ((K * E : ℤ) : WithTop ℤ) ≤ (V - W).orderTop :=
    orderTop_sub_of_pow (by rw [hVo]) hW0 (by rw [hWc]) hu0 hg1 hVWg
  -- nonnegative orders are closed under products and sums
  have hnn_mul : ∀ X Y : LaurentSeries Ck, ((0 : ℤ) : WithTop ℤ) ≤ X.orderTop → ((0 : ℤ) : WithTop ℤ) ≤ Y.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ (X * Y).orderTop := fun X Y hX hY => by
    rw [HahnSeries.orderTop_mul]; exact le_trans (by simp) (add_le_add hX hY)
  have hnn_pow : ∀ (X : LaurentSeries Ck) (k : ℕ), ((0 : ℤ) : WithTop ℤ) ≤ X.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ (X ^ k).orderTop := fun X k hX => by
    induction k with
    | zero => rw [pow_zero, HahnSeries.orderTop_one]; simp
    | succ k ih => rw [pow_succ]; exact hnn_mul _ _ ih hX
  have hmul_ge : ∀ (X Y : LaurentSeries Ck) (B : ℤ), ((0 : ℤ) : WithTop ℤ) ≤ X.orderTop →
      (B : WithTop ℤ) ≤ Y.orderTop → (B : WithTop ℤ) ≤ (X * Y).orderTop := fun X Y B hX hY => by
    rw [HahnSeries.orderTop_mul]
    calc (B : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) + (B : WithTop ℤ) := by simp
      _ ≤ _ := add_le_add hX hY
  have hV0' : ((0 : ℤ) : WithTop ℤ) ≤ V.orderTop := by rw [hVo]; rfl
  -- (2) `V^m ≈ W^m`
  have hVWm : ((K * E : ℤ) : WithTop ℤ) ≤ (V ^ m - W ^ m).orderTop := by
    rw [← (Commute.all V W).geom_sum₂_mul m]
    refine hmul_ge _ _ _ ?_ hVW
    refine le_orderTop_sum _ _ _ fun i _ => hnn_mul _ _ (hnn_pow _ _ hV0') (hnn_pow _ _ hW0)
  -- (3) `W^m ≈ u^m·Qm(σ)`
  have hWm : ((K * E : ℤ) : WithTop ℤ) ≤
      (W ^ m - HahnSeries.C (u ^ m) * Qm.eval₂ (ι₀ Ck) σ).orderTop := by
    have h1 : W ^ m - HahnSeries.C (u ^ m) * Qm.eval₂ (ι₀ Ck) σ =
        HahnSeries.C (u ^ m) * ((Qt ^ m).eval₂ (ι₀ Ck) σ - Qm.eval₂ (ι₀ Ck) σ) := by
      rw [hW, mul_pow, ← map_pow, Polynomial.eval₂_pow, mul_sub]
    rw [h1]
    refine hmul_ge _ _ _ (hC0 _) (eval_congr hE0 hσE K _ _ fun i hi => ?_)
    rw [hQt, coeff_trunc_pow_lt _ _ _ _ hi, hQm, PowerSeries.coeff_trunc, if_pos hi]
  -- (4) `A·Qm ≈ Dn·Π`
  have hDnPS : ((Dn : ℚ[X]) : PowerSeries ℚ) = dnPS den := by
    rw [hDn, Polynomial.coe_mul, Polynomial.coe_C, dnPS, hDr]
  have hDninv : dnPS den * (dnPS den)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [dnPS, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_reverse, ← CPolynomial.leadingCoeff_toPoly,
      inv_mul_cancel₀ hlcD]
    exact one_ne_zero
  have hAD : ∀ i < K, (A * Qm).coeff i = (Dn * Pi).coeff i := fun i hi => by
    rw [hQm, coeff_mul_trunc_lt _ _ _ _ hi, hPi, coeff_mul_trunc_lt _ _ _ _ hi, hDnPS, hSg, sigPS, ← hA,
      ← hQdef]
    congr 1
    rw [show dnPS den * ((A : PowerSeries ℚ) * (dnPS den)⁻¹ * Q ^ m) =
      (A : PowerSeries ℚ) * (dnPS den * (dnPS den)⁻¹) * Q ^ m by ring, hDninv, mul_one]
  -- (5) the remainder `B`
  set Mn := s ^ c * (HahnSeries.C (u ^ m) * ι₀ Ck den.leadingCoeff⁻¹ * Pi.eval₂ (ι₀ Ck) σ) with hMn
  set B := A.eval₂ (ι₀ Ck) σ * V ^ m / Dr.eval₂ (ι₀ Ck) σ -
    HahnSeries.C (u ^ m) * ι₀ Ck den.leadingCoeff⁻¹ * Pi.eval₂ (ι₀ Ck) σ with hB
  have hDnE : Dn.eval₂ (ι₀ Ck) σ = ι₀ Ck den.leadingCoeff⁻¹ * Dr.eval₂ (ι₀ Ck) σ := by
    rw [hDn, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hBD : B * Dr.eval₂ (ι₀ Ck) σ = A.eval₂ (ι₀ Ck) σ * (V ^ m - W ^ m) +
      A.eval₂ (ι₀ Ck) σ * (W ^ m - HahnSeries.C (u ^ m) * Qm.eval₂ (ι₀ Ck) σ) +
      HahnSeries.C (u ^ m) * ((A * Qm).eval₂ (ι₀ Ck) σ - (Dn * Pi).eval₂ (ι₀ Ck) σ) := by
    rw [hB, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hDnE]
    field_simp
    ring
  have hBDo : ((K * E : ℤ) : WithTop ℤ) ≤ (B * Dr.eval₂ (ι₀ Ck) σ).orderTop := by
    rw [hBD]
    refine le_trans (le_min (le_min ?_ ?_) ?_) (le_trans (min_le_min_right _ HahnSeries.min_orderTop_le_orderTop_add)
      HahnSeries.min_orderTop_le_orderTop_add)
    · exact hmul_ge _ _ _ (hev0 A) hVWm
    · exact hmul_ge _ _ _ (hev0 A) hWm
    · exact hmul_ge _ _ _ (hC0 _) (eval_congr hE0 hσE K _ _ hAD)
  have hBo : ((K * E : ℤ) : WithTop ℤ) ≤ B.orderTop := by
    rw [HahnSeries.orderTop_mul, hDr0, add_zero] at hBDo; exact hBDo
  -- (6) `I − Mn` has order `≥ E + 1`
  have hIM : ((E + 1 : ℤ) : WithTop ℤ) ≤ (I - Mn).orderTop := by
    have h1 : I - Mn = s ^ c * B := by rw [hI, hMn, hB, mul_sub]
    rw [h1, HahnSeries.orderTop_mul, Risch.GC.orderTop_zpow hx c]
    have hKc : (c + 2 : ℤ) < K := by rw [hK]; omega
    calc ((E + 1 : ℤ) : WithTop ℤ) ≤ ((-E * c + K * E : ℤ) : WithTop ℤ) := by
          exact_mod_cast (show E + 1 ≤ -E * c + K * E by nlinarith)
      _ = ((-E * c : ℤ) : WithTop ℤ) + ((K * E : ℤ) : WithTop ℤ) := by rw [← WithTop.coe_add]
      _ ≤ _ := add_le_add le_rfl hBo
  -- (7) the residue
  have hw : p.w = ld s := by
    have := p.deriv R.x; rw [R.x_deriv, map_one, one_mul] at this; exact this.symm
  rw [DPlace.res, ← hIdef, hw, res_ld_congr hx (by omega) hIM, hMn]
  have hMn' : s ^ c * (HahnSeries.C (u ^ m) * ι₀ Ck den.leadingCoeff⁻¹ * Pi.eval₂ (ι₀ Ck) σ) * ld s =
      HahnSeries.C (u ^ m * algebraMap ℚ Ck den.leadingCoeff⁻¹) *
        (s ^ c * Polynomial.aeval s⁻¹ (Pi.map (algebraMap ℚ Ck)) * ld s) := by
    rw [eval₂_ι₀_eq_aeval, map_mul, show ι₀ Ck den.leadingCoeff⁻¹ = HahnSeries.C (algebraMap ℚ Ck den.leadingCoeff⁻¹)
      from rfl]
    ring
  rw [hMn', Laurent.res_smul, res_poly_inv_ld hs0 c]
  have hcoef : ∀ j : ℕ, j < K → (Pi.map (algebraMap ℚ Ck)).coeff j = algebraMap ℚ Ck (PowerSeries.coeff j Sg) :=
    fun j hj => by rw [Polynomial.coeff_map, hPi, PowerSeries.coeff_trunc, if_pos hj]
  split_ifs with hc1
  · rw [hcoef _ (by rw [hK]; omega)]; ring
  · ring

end Main

end Risch.AlgC.M3
