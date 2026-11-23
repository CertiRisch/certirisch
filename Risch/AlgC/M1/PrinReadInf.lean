import Risch.AlgC.M1.PrinRead

/-!
# ADR 0054 stage M1e: `ordInf` is exact on any checked support with `precPInf` (for M1-S11)

M1⁰'s `ordInf_powB` (on `fibreInfOf C`), for any witnessed place at infinity of a support passing
`checkSuppP` with precision above `e·E·(n − 1)` (amendment D's `precPInf`, review M-1).
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5 Polynomial

set_option maxHeartbeats 800000 in
theorem ordInf_powB_gen (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (i : ℕ) (hi : i < s.inf.places.length)
    (hprec : (s.inf.places[i]).e * C.infExp * (C.n - 1) < (s.inf.places[i]).ys.length) (δ : PQ)
    (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hu : ∃ k < C.n, lget u k ≠ 0)
    [Fact (Irreducible (CPolynomial.toPoly (s.inf.places[i]).μ))]
    (ε : FF C.atInf →+* LaurentSeries (Kμ (s.inf.places[i]).μ))
    (hε : IsExpansion C.atInf (s.inf.places[i]) (RingEquiv.refl _) ε) :
    ∃ o : ℤ, ordInf C (powB C.n) δ (s.inf.places[i]) u = some o ∧
      (ε (phiInf C (vecL (powB C.n) C u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly δ)))).orderTop
        = o := by
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, hdat⟩ := infData_facts hS
  have hWe : (s.inf.places[i]).e = C.n := inf_e_eq_n_of C hS s hs i hi
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hn0 : 0 < C.n := by omega
  have hE1 : 1 ≤ C.infExp := by
    by_contra h0; have : C.infExp = 0 := by omega
    rw [this, mul_zero] at hdk; omega
  have sf := checkSuppP_facts hs
  have pc : PlaceCheck C.atInf (biInf C) pX (s.inf.places[i]) := by
    have := placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (List.getElem_mem hi)); rwa [sf.piInf] at this
  have hμm : (CPolynomial.toPoly (s.inf.places[i]).μ).Monic := monic_of_checkIrrQZ pc.μIrr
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
  have hmul := fun (hε' : IsExpansion C.atInf (s.inf.places[i]) (RingEquiv.refl _) ε) =>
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
  have hkN : k' < (s.inf.places[i]).ys.length := by
    have hkk : (k' : ℤ) = -(M : ℤ) + C.n * δ.natDegree + C.n * S := hk'.symm.trans hkdef
    have hkle : (k' : ℤ) ≤ C.n * (C.infExp * ((C.n : ℤ) - 1)) := by
      push_cast [Nat.cast_sub (show 1 ≤ C.n by omega)] at hSle
      linarith
    rw [hWe] at hprec
    have : ((C.n * C.infExp * (C.n - 1) : ℕ) : ℤ) = C.n * (C.infExp * ((C.n : ℤ) - 1)) := by
      push_cast [Nat.cast_sub (show 1 ≤ C.n by omega)]; ring
    omega
  have hsord := sord_eq_of_coeff hμm (approx_numP hμm hε
    (T := max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1)) (by omega) _)
    hP0 hPk hkN hkN
  refine ⟨-(M : ℤ) + C.n * δ.natDegree, ?_, by rw [hordb]⟩
  simp only [ordInf]
  rw [← hSdef]
  change (if sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length
      ((s.inf.places[i]).elemSeries C.atInf (powB C.n)
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
        ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 <
      (s.inf.places[i]).ys.length then some (((sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length
      ((s.inf.places[i]).elemSeries C.atInf (powB C.n)
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
        ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 : ℕ) : ℤ) -
        (s.inf.places[i]).e * S) else none) = _
  have hsord' : sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length
      ((s.inf.places[i]).elemSeries C.atInf (powB C.n)
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
        ((infCoords C (powB C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 = k' := hsord
  rw [hsord', if_pos hkN, hWe]
  congr 1
  omega

end Risch.AlgC.M1
