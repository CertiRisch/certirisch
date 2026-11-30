import Risch.AlgC.M1.LP

/-!
# ADR 0054 stage P4 (M1⁰): exact orders at the place at infinity

On `yⁿ = T` (`gcd(n, deg T) = 1`) the orders `ord∞(u(x) yᵏ) = −(n·deg u + deg T·k)` are distinct
for distinct `k < n`, so `ord∞(Σ uₖ yᵏ)` is the least of them (`ord_phi_vec`). Consequences: `ordInf`
on `fibreInfOf C` always returns the exact order (`ordInf_powB`), whatever the integrand: the
numerator's order is at most `n·E·(n − 1)`, below the witness's precision.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5 Polynomial

section Sums

variable {K : Type} [Field K]

lemma lt_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries K) (a : ℤ)
    (h : ∀ i ∈ s, (a : WithTop ℤ) < (f i).orderTop) : (a : WithTop ℤ) < (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) HahnSeries.min_orderTop_le_orderTop_add

/-- A finite sum whose term `i₀` has the strictly least order has that order. -/
lemma orderTop_sum_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → LaurentSeries K) {i₀ : ι}
    (hi₀ : i₀ ∈ s) {o : ℤ} (ho : (f i₀).orderTop = o)
    (h : ∀ i ∈ s, i ≠ i₀ → (o : WithTop ℤ) < (f i).orderTop) : (∑ i ∈ s, f i).orderTop = o := by
  rw [← Finset.add_sum_erase s f hi₀, HahnSeries.orderTop_add_eq_left, ho]
  rw [ho]
  exact lt_orderTop_sum _ _ _ fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

end Sums

/-- `n·a + d·k = n·b + d·k'` with `k, k' < n`, `gcd(n, d) = 1` forces `k = k'`. -/
lemma eq_of_ord_eq {n d a b k k' : ℕ} (hg : Nat.gcd n d = 1) (hk : k < n) (hk' : k' < n)
    (h : n * a + d * k = n * b + d * k') : k = k' := by
  have hdvd : (n : ℤ) ∣ (d : ℤ) * ((k : ℤ) - k') := ⟨(b : ℤ) - a, by push_cast at h ⊢; linarith⟩
  have hcop : IsCoprime (n : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.2 hg
  have h2 := hcop.dvd_of_dvd_mul_left hdvd
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
  omega

section AtInf

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck C.atInf Bi pX w)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

include pc hε in
/-- **The order at infinity of `Σ uₖ(x) yᵏ`** (some `uₖ ≠ 0`): `−(n·deg u_{k₀} + deg T·k₀)` for the
`k₀` maximizing `n·deg uₖ + deg T·k`. -/
theorem ord_phi_vec {T : PQ} (hT : superF C = some T) (hT0 : CPolynomial.toPoly T ≠ 0)
    (hg : Nat.gcd C.n T.natDegree = 1) (he : w.e = C.n) (hn : 0 < C.n) (u : List PQ)
    (hu : ∃ k < C.n, lget u k ≠ 0) :
    ∃ k₀ < C.n, lget u k₀ ≠ 0 ∧
      (∀ k < C.n, lget u k ≠ 0 → C.n * (lget u k).natDegree + T.natDegree * k ≤
        C.n * (lget u k₀).natDegree + T.natDegree * k₀) ∧
      (ε (phiInf C (∑ k ∈ Finset.range C.n, ιA (CPolynomial.toPoly (lget u k)) * yF C ^ k))).orderTop =
        ((-(C.n * (lget u k₀).natDegree + T.natDegree * k₀ : ℕ) : ℤ) : WithTop ℤ) := by
  classical
  set S := (Finset.range C.n).filter fun k => lget u k ≠ 0
  have hS : S.Nonempty := by obtain ⟨k, hk, hk0⟩ := hu; exact ⟨k, by simp [S, hk, hk0]⟩
  obtain ⟨k₀, hk₀S, hmax⟩ := Finset.exists_max_image S
    (fun k => C.n * (lget u k).natDegree + T.natDegree * k) hS
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk₀S hmax
  refine ⟨k₀, hk₀S.1, hk₀S.2, fun k hk hk0 => hmax k ⟨hk, hk0⟩, ?_⟩
  have hterm : ∀ k, lget u k ≠ 0 → (ε (phiInf C (ιA (CPolynomial.toPoly (lget u k)) * yF C ^ k))).orderTop =
      ((-(C.n * (lget u k).natDegree + T.natDegree * k : ℕ) : ℤ) : WithTop ℤ) := by
    intro k hk0
    have hp : CPolynomial.toPoly (lget u k) ≠ 0 := fun h0 => hk0 (CPolynomial.toPoly_injective
      (by rw [h0, CPolynomial.toPoly_zero]))
    rw [map_mul, map_mul, HahnSeries.orderTop_mul, ord_phi_poly hε pc _ hp, map_pow, map_pow,
      ← zpow_natCast, orderTop_zpow (ord_phi_y hε pc hT hT0 he hn), ← WithTop.coe_add, he,
      ← CPolynomial.natDegree_toPoly]
    congr 1; push_cast; ring
  rw [map_sum, map_sum]
  refine orderTop_sum_eq _ _ (Finset.mem_range.2 hk₀S.1) (hterm k₀ hk₀S.2) fun k hk hne => ?_
  by_cases hk0 : lget u k = 0
  · rw [hk0, CPolynomial.toPoly_zero, map_zero, zero_mul, map_zero, map_zero, HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top _
  rw [hterm k hk0, WithTop.coe_lt_coe]
  have hle := hmax k ⟨Finset.mem_range.1 hk, hk0⟩
  have hne' : C.n * (lget u k).natDegree + T.natDegree * k ≠
      C.n * (lget u k₀).natDegree + T.natDegree * k₀ := fun h =>
    hne (eq_of_ord_eq hg (Finset.mem_range.1 hk) hk₀S.1 h)
  have : C.n * (lget u k).natDegree + T.natDegree * k < C.n * (lget u k₀).natDegree + T.natDegree * k₀ :=
    lt_of_le_of_ne hle hne'
  omega

end AtInf

/-- The run's support passes `checkSuppP` on G5's curves (M1-S4c, M1-S6). -/
theorem checkSuppP_fibreInfOf (C : Curve) (h : superM1 C = true) :
    checkSuppP C ⟨[], fibreInfOf C⟩ = true := by
  simp only [checkSuppP, h, checkC01_mcPow C h, checkC01_mcInf C h, checkFibre_fibreInfOf C h,
    List.all_nil, List.map_nil, List.length_nil, List.range_zero, Bool.true_and, Bool.and_true]
  rfl

lemma foldl_max_mem {α : Type*} [LinearOrder α] (l : List α) (a : α) : l.foldl max a ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 (ih (max a x)) with h | h
    · rw [h]; rcases max_choice a x with h' | h' <;> rw [h'] <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-! ### `ordInf` on the run's witness is exact -/


/-- The denominator exponent of `ordInf`'s column: `n·S ≤ X − n·deg Q` when every
`n·(deg uᵢ + E·i)` (and `n·E·(n − 1)`) is at most `X`. -/
lemma ordS_le (C : Curve) (δ : PQ) (u : List PQ) (X : ℕ) (hn0 : 0 < C.n)
    (hX0 : C.n * (C.infExp * (C.n - 1)) ≤ X)
    (hX : ∀ i < C.n, C.n * ((lget u i).natDegree + C.infExp * i) ≤ X) :
    (C.n : ℤ) * (infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).1 ≤
      X - C.n * (δ * denExcept (powB C.n) C.n C.n).natDegree := by
  set B : ℤ := ((X / C.n : ℕ) : ℤ) - (δ * denExcept (powB C.n) C.n C.n).natDegree
  have hK : ∀ j < C.n, ((List.range C.n).foldl (fun a i => max a
      ((lget (numPolyL (powB C.n) C.n (colN (u.map fun c => [c]) C.n j)) i).natDegree + C.infExp * i)) 0 : ℕ)
      ≤ X / C.n := by
    intro j hj
    refine foldl_max_le _ _ 0 _ (Nat.zero_le _) fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [lget_numPolyL_powB _ _ i hi, Nat.le_div_iff_mul_le hn0]
    have hcol : lget (colN (u.map fun c => [c]) C.n j) i = if j = 0 then lget u i else 0 := by
      simp only [colN, lget, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      cases h : u[i]? <;> rcases j with _ | j <;> simp
    rw [hcol]
    split_ifs
    · have := hX i hi; rw [mul_comm]; exact this
    · rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero, zero_add]
      have : C.infExp * i ≤ C.infExp * (C.n - 1) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
  have hS : (infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).1 ≤ B := by
    simp only [infCoords]
    refine foldl_max_le _ id _ _ ?_ fun x hx => ?_
    · rw [getD_map_range _ _ hn0]
      have := hK 0 hn0
      simp only [List.map_map, getD_map_range _ _ hn0, Function.comp, List.getD_cons_zero, B]
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have hj := List.mem_range.1 hj
      have := hK j hj
      have h0 : ([0] : List ℤ).getD j 0 = 0 := by rcases j with _ | j <;> simp
      simp only [id, List.map_map, getD_map_range _ _ hj, Function.comp, h0, B]
      omega
  have h1 : (C.n : ℤ) * ((X / C.n : ℕ) : ℤ) ≤ X := by exact_mod_cast Nat.mul_div_le X C.n
  have h2 := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ C.n by omega)
  simp only [B] at h2
  linarith

/-- The precision arithmetic: `k ≤ n·E·(n − 1) < n·Σa + r + 2 + n²·E`. -/
lemma prec_bound (n E sumA r k M dδ : ℕ) (S : ℤ) (hn0 : 0 < n) (hE1 : 1 ≤ E)
    (hS : (n : ℤ) * S ≤ M + n * (E * ((n : ℤ) - 1)) - n * dδ) (hk : (k : ℤ) = -(M : ℤ) + n * dδ + n * S) :
    k < n * sumA + r + 2 + n * n * E := by
  have h1 : (k : ℤ) ≤ n * (E * ((n : ℤ) - 1)) := by rw [hk]; linarith
  have h2 : (n : ℤ) * (E * ((n : ℤ) - 1)) < n * n * E := by
    have : (0 : ℤ) < n * E := by positivity
    nlinarith
  have h3 : (0 : ℤ) ≤ n * sumA + r + 2 := by positivity
  zify; linarith

/-- **`ordInf` on `fibreInfOf C` returns the exact order** of `vecL u / δ` (some `uₖ ≠ 0`), for every
expansion of the witness: the numerator's order is at most `n·E·(n − 1)`, below the precision. -/
theorem ordInf_powB (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (δ : PQ)
    (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hu : ∃ k < C.n, lget u k ≠ 0)
    [Fact (Irreducible (CPolynomial.toPoly (infWOf (infData C)).μ))]
    (ε : FF C.atInf →+* LaurentSeries (Kμ (infWOf (infData C)).μ))
    (hε : IsExpansion C.atInf (infWOf (infData C)) (RingEquiv.refl _) ε) :
    ∃ o : ℤ, ordInf C (powB C.n) δ (infWOf (infData C)) u = some o ∧
      (ε (phiInf C (vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly δ)))).orderTop
        = o := by
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, hdat⟩ := infData_facts hS
  have hWe : (infWOf (infData C)).e = C.n := by simp only [hdat]
  have hWN : (infWOf (infData C)).ys.length =
      C.n * (infData C).sumA + (infData C).r + 2 + C.n * C.n * C.infExp := by
    rw [length_infW_ys, infN, hdat]
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hn0 : 0 < C.n := by omega
  have hE1 : 1 ≤ C.infExp := by
    by_contra h0; have : C.infExp = 0 := by omega
    rw [this, mul_zero] at hdk; omega
  have sf := checkSuppP_facts (checkSuppP_fibreInfOf C hS)
  have pc : PlaceCheck C.atInf (biInf C) pX (infWOf (infData C)) :=
    placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (by simp [fibreInfOf]))
  have hμm : (CPolynomial.toPoly (infWOf (infData C)).μ).Monic := monic_of_checkIrrQZ pc.μIrr
  have hQeq : δ * denExcept (powB C.n) C.n C.n = δ := by rw [denExcept_powB, mul_one]
  have hQ : CPolynomial.toPoly (δ * denExcept (powB C.n) C.n C.n) ≠ 0 := by rw [hQeq]; exact hδ
  have hQ0 := coeff_zero_recip _ hQ
  -- the identity at infinity
  have hlu : ∀ i < C.n, lget (colN (u.map fun c => [c]) C.n 0) i = lget u i := by
    intro i hi
    simp only [colN, lget, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases h : u[i]? <;> simp
  have hb : (xF C) ^ (([0] : List ℤ).getD 0 0) * (vecL (powB C.n) C (colN (u.map fun c => [c]) C.n 0) /
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly δ)) =
      vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly δ) := by
    rw [List.getD_cons_zero, zpow_zero, one_mul, vecL_powB, vecL_powB]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hlu i (Finset.mem_range.1 hi)]
  have hid := phiInf_basis C sf.fin (u.map fun c => [c]) δ hδ [0] 0 hn0
  rw [hb] at hid
  have hmul := fun (hε' : IsExpansion C.atInf (infWOf (infData C)) (RingEquiv.refl _) ε) =>
    (show ε (phiInf C (vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly δ))) *
      (ε (xF C.atInf) ^ (infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).1 *
        ε (algebraMap (Polynomial ℚ) (FF C.atInf) (CPolynomial.toPoly (recip (δ * denExcept (powB C.n) C.n C.n)
          (δ * denExcept (powB C.n) C.n C.n).natDegree)))) =
      HahnSeries.ofPowerSeries ℤ _ (numP hε' ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 []))
      by rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid, eps_vecL_powB])
  have hmul := hmul hε
  -- the order of `b`
  obtain ⟨k₀, hk₀, hk₀0, hmax, hordv⟩ := ord_phi_vec hε pc hT hT0 hgcd hWe hn0 u hu
  have hordb : (ε (phiInf C (vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C)
      (CPolynomial.toPoly δ)))).orderTop =
      ((-((C.n * (lget u k₀).natDegree + T.natDegree * k₀ : ℕ) : ℤ) + C.n * δ.natDegree : ℤ) : WithTop ℤ) := by
    rw [map_div₀, map_div₀, vecL_powB, div_eq_mul_inv, HahnSeries.orderTop_mul, hordv, ← zpow_neg_one,
      orderTop_zpow (ord_phi_poly hε pc _ hδ), ← WithTop.coe_add, hWe, ← CPolynomial.natDegree_toPoly]
    congr 1; ring
  -- the bound on `S`
  set S := (infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).1 with hSdef
  set M : ℕ := C.n * (lget u k₀).natDegree + T.natDegree * k₀ with hMdef
  have hSle := ordS_le C δ u (M + C.n * (C.infExp * (C.n - 1))) hn0 (Nat.le_add_left _ _) (fun i hi => by
    by_cases hui : lget u i = 0
    · rw [hui, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero, zero_add]
      have : C.infExp * i ≤ C.infExp * (C.n - 1) := Nat.mul_le_mul_left _ (by omega)
      exact le_add_left (Nat.mul_le_mul_left _ this)
    · have h1 := hmax i hi hui
      have : C.infExp * i ≤ C.infExp * (C.n - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add]
      exact Nat.add_le_add (le_trans (Nat.le_add_right _ _) h1) (Nat.mul_le_mul_left _ this))
  rw [← hSdef, hQeq] at hSle
  -- the numerator's order
  have hden := orderTop_den hε pc S _ hQ0
  have hordN : (HahnSeries.ofPowerSeries ℤ _ (numP hε ((infCoords C (powB C.n) (u.map fun c => [c]) δ
      [0]).2.getD 0 []))).orderTop = ((-(M : ℤ) + C.n * δ.natDegree + C.n * S : ℤ) : WithTop ℤ) := by
    rw [← hmul, HahnSeries.orderTop_mul, hordb, hden, ← WithTop.coe_add, hWe]
  set k : ℤ := -(M : ℤ) + C.n * δ.natDegree + C.n * S with hkdef
  set P := numP hε ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])
  have hcoefk : (HahnSeries.ofPowerSeries ℤ _ P).coeff k ≠ 0 :=
    HahnSeries.coeff_orderTop_ne hordN
  have hk0 : 0 ≤ k := by
    by_contra hneg
    exact hcoefk (coeff_ofPS_neg P (by omega))
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le hk0
  have hP0 : ∀ j < k', PowerSeries.coeff j P = 0 := fun j hj => by
    rw [← coeff_ofPS_nat]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hordN, WithTop.coe_lt_coe]; omega)
  have hPk : PowerSeries.coeff k' P ≠ 0 := by rw [← coeff_ofPS_nat, ← hk']; exact hcoefk
  have hkN : k' < (infWOf (infData C)).ys.length := by
    rw [hWN]
    exact prec_bound C.n C.infExp (infData C).sumA (infData C).r k' M δ.natDegree S hn0 hE1
      (by push_cast [Nat.cast_sub (show 1 ≤ C.n by omega)] at hSle; exact hSle) hk'.symm
  have hsord := sord_eq_of_coeff hμm (approx_numP hμm hε
    (T := max ((infWOf (infData C)).M + 1) ((infWOf (infData C)).ys.length + 1)) (by omega) _)
    hP0 hPk hkN hkN
  refine ⟨-(M : ℤ) + C.n * δ.natDegree, ?_, by rw [hordb]⟩
  simp only [ordInf]
  rw [← hSdef]
  change (if sord (infWOf (infData C)).μ (infWOf (infData C)).ys.length
      ((infWOf (infData C)).elemSeries C.atInf (powB C.n)
        (max ((infWOf (infData C)).M + 1) ((infWOf (infData C)).ys.length + 1))
        ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 <
      (infWOf (infData C)).ys.length then some (((sord (infWOf (infData C)).μ (infWOf (infData C)).ys.length
      ((infWOf (infData C)).elemSeries C.atInf (powB C.n)
        (max ((infWOf (infData C)).M + 1) ((infWOf (infData C)).ys.length + 1))
        ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 : ℕ) : ℤ) -
        (infWOf (infData C)).e * S) else none) = _
  have hsord' : sord (infWOf (infData C)).μ (infWOf (infData C)).ys.length
      ((infWOf (infData C)).elemSeries C.atInf (powB C.n)
        (max ((infWOf (infData C)).M + 1) ((infWOf (infData C)).ys.length + 1))
        ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 = k' := hsord
  rw [hsord', if_pos hkN, hWe]
  congr 1
  omega

end Risch.AlgC.M1
