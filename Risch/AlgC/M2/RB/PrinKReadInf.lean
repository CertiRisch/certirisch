import Risch.AlgC.M2.RB.PrinKInfVal
import Risch.GC.K.InfBand
import Risch.G5.K.RedDeg
import Risch.G5.K.PlaceWit
import Risch.AlgC.M1.OrdInf

/-!
# ADR 0058 part B, B3: `ordInf` is exact on any `SuppFacts` support (M2-S11K completeness)

Milestone 1's `ordInf_powB_gen` (`PrinReadInf`, with `OrdInf`'s `ordS_le`) over `K`: at a listed
place at infinity with `e·E·(n − 1) < N′` (`precPK`'s clause), `ordInf` in `powBK` returns the exact
order of `vecL u / δ`. The order itself comes from the values at infinity (`vInf_vecL`, `vInf_poly`)
through the place's bridge, instead of milestone 1's expansions (`ord_phi_vec`, `ord_phi_poly`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The denominator exponent of `ordInf`'s column (milestone 1's `ordS_le` over `K`). -/
lemma ordS_leK (C : Curve K) (δ : Poly K) (u : List (Poly K)) (X : ℕ) (hn0 : 0 < C.n)
    (hX0 : C.n * (C.infExp * (C.n - 1)) ≤ X)
    (hX : ∀ i < C.n, C.n * ((lget u i).natDegree + C.infExp * i) ≤ X) :
    (C.n : ℤ) * (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 ≤
      X - C.n * (δ * denExcept (powBK C.n) C.n C.n).natDegree := by
  set B : ℤ := ((X / C.n : ℕ) : ℤ) - (δ * denExcept (powBK C.n) C.n C.n).natDegree
  have hK : ∀ j < C.n, ((List.range C.n).foldl (fun a i => max a
      ((lget (numPolyL (powBK C.n) C.n (colN (u.map fun c => [c]) C.n j)) i).natDegree + C.infExp * i)) 0 : ℕ)
      ≤ X / C.n := by
    intro j hj
    refine M1.foldl_max_le _ _ 0 _ (Nat.zero_le _) fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [Risch.GC.K.lget_numPolyL_powB _ _ i hi, Nat.le_div_iff_mul_le hn0]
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
  have hS : (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 ≤ B := by
    simp only [Risch.GC.K.infCoords]
    refine M1.foldl_max_le _ id _ _ ?_ fun x hx => ?_
    · rw [Risch.GC.K.getD_map_range _ _ hn0]
      have := hK 0 hn0
      simp only [List.map_map, Risch.GC.K.getD_map_range _ _ hn0, Function.comp, List.getD_cons_zero, B]
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have hj := List.mem_range.1 hj
      have := hK j hj
      have h0 : ([0] : List ℤ).getD j 0 = 0 := by rcases j with _ | j <;> simp
      simp only [id, List.map_map, Risch.GC.K.getD_map_range _ _ hj, Function.comp, h0, B]
      omega
  have h1 : (C.n : ℤ) * ((X / C.n : ℕ) : ℤ) ≤ X := by exact_mod_cast Nat.mul_div_le X C.n
  have h2 := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ C.n by omega)
  simp only [B] at h2
  linarith

section Exact

variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

set_option maxHeartbeats 800000 in
/-- **`ordInf` is exact** at a listed place at infinity with `e·E·(n − 1) < N′` (mixed bases). -/
theorem ordInf_exactK (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowK C))
    (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (hd2 : 2 ≤ f.natDegree) (hdk : f.natDegree ≤ C.n * C.infExp)
    (gw : Risch.GC.K.GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (i : ℕ) (hi : i < s.inf.places.length)
    (hprec : (s.inf.places[i]).e * C.infExp * (C.n - 1) < (s.inf.places[i]).ys.length) (δ : Poly K)
    (hδ : tp δ ≠ 0) (u : List (Poly K)) (hu : ∃ k < C.n, lget u k ≠ 0) (d : ℤ)
    (hz : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) = WithZero.exp (-d)) :
    Risch.GC.K.ordInf C (powBK C.n) δ (s.inf.places[i]) u = some d := by
  have hn2 : 2 ≤ C.n := Risch.G5.K.two_le_n_of_superFK hf
  have hWe : (s.inf.places[i]).e = C.n := Risch.G5.K.inf_e_eq_n_of C f hf gw hgw hgcd hs i hi
  have hn0 : 0 < C.n := by omega
  have hE1 : 1 ≤ C.infExp := by
    by_contra h0; have : C.infExp = 0 := by omega
    rw [this, mul_zero] at hdk; omega
  have pc : Risch.GC.K.PlaceCheck S C.atInf Bi pXK (s.inf.places[i]) := by
    have := Risch.GC.K.placeCheck_of ((Risch.GC.K.checkFibre_spec hs.fibInf).1 _ (List.getElem_mem hi))
    rwa [hs.piInf] at this
  have : Fact (Irreducible (tp (s.inf.places[i]).μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm : (tp (s.inf.places[i]).μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨w, ε, hε, -, huniq, hbr⟩ :=
    Risch.GC.K.val_bridge_inf_of C Bi mci hs.inf s.inf hs.piInf hs.fibInf ⟨i, hi⟩
  have hε' : Risch.GC.K.IsExpansion C.atInf (s.inf.places[i]) (RingEquiv.refl _) ε := hε
  have hQeq : δ * denExcept (powBK C.n) C.n C.n = δ := by rw [Risch.GC.K.denExcept_powB, mul_one]
  have hQ : tp (δ * denExcept (powBK C.n) C.n C.n) ≠ 0 := by rw [hQeq]; exact hδ
  have hQ0 := Risch.GC.K.coeff_zero_recip _ hQ
  have hlu : ∀ i < C.n, lget (colN (u.map fun c => [c]) C.n 0) i = lget u i := by
    intro i hi
    simp only [colN, lget, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases h : u[i]? <;> simp
  have hb : (xF C) ^ (([0] : List ℤ).getD 0 0) * (Risch.GC.K.vecL (powBK C.n) C (colN (u.map fun c => [c]) C.n 0) /
      ιA (tp δ)) = Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ) := by
    rw [List.getD_cons_zero, zpow_zero, one_mul, Risch.GC.K.vecL_powB, Risch.GC.K.vecL_powB]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hlu i (Finset.mem_range.1 hi)]
  have hid := Risch.GC.K.phiInf_basis C hmax (u.map fun c => [c]) δ hδ [0] 0 hn0
  rw [hb] at hid
  have hmul : ε (Risch.GC.K.phiInf C (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ))) *
      (ε (xF C.atInf) ^ (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 *
        ε (algebraMap (Polynomial K) (FF C.atInf) (tp (recip (δ * denExcept (powBK C.n) C.n C.n)
          (δ * denExcept (powBK C.n) C.n C.n).natDegree)))) =
      HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.numP hε'
        ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid]
    exact Risch.GC.K.eps_vecL_powB hε' _
  -- the order of `b`, from the values at infinity
  obtain ⟨k₀, hk₀, hk₀0, hmaxw, hvv⟩ := vInf_vecL f hf hgcd gw hgw w u hu
  have hvd := vInf_poly f hf hgcd gw hgw w (tp δ) hδ
  set M : ℕ := C.n * (lget u k₀).natDegree + f.natDegree * k₀ with hMdef
  have hval : Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) =
      WithZero.exp (-(-(M : ℤ) + C.n * δ.natDegree)) := by
    rw [← Risch.G5.K.vInf_applyK, map_div₀, hvv, hvd, ← WithZero.exp_sub, ← CPolynomial.natDegree_toPoly]
    congr 1; push_cast; ring
  have hordb := M1.orderTop_of_val (-(M : ℤ) + C.n * δ.natDegree) hval (hbr _)
  have hdeq : d = -(M : ℤ) + C.n * δ.natDegree := by
    have h1 := hz w ((huniq w).2 rfl)
    rw [hval] at h1
    have := WithZero.exp_injective h1
    omega
  -- the bound on `S`
  set Sx := (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 with hSdef
  have hSle := ordS_leK C δ u (M + C.n * (C.infExp * (C.n - 1))) hn0 (Nat.le_add_left _ _) (fun i hi => by
    by_cases hui : lget u i = 0
    · rw [hui, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero, zero_add]
      have : C.infExp * i ≤ C.infExp * (C.n - 1) := Nat.mul_le_mul_left _ (by omega)
      exact le_add_left (Nat.mul_le_mul_left _ this)
    · have h1 := hmaxw i hi hui
      have : C.infExp * i ≤ C.infExp * (C.n - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add]
      exact Nat.add_le_add (le_trans (Nat.le_add_right _ _) h1) (Nat.mul_le_mul_left _ this))
  rw [← hSdef, hQeq] at hSle
  -- the numerator's order
  have hden := Risch.GC.K.orderTop_den hε' pc Sx _ hQ0
  have hordN : (HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.numP hε'
      ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 []))).orderTop =
      ((-(M : ℤ) + C.n * δ.natDegree + C.n * Sx : ℤ) : WithTop ℤ) := by
    rw [← hmul, HahnSeries.orderTop_mul, hordb, hden, ← WithTop.coe_add, hWe]
  set k : ℤ := -(M : ℤ) + C.n * δ.natDegree + C.n * Sx with hkdef
  set P := Risch.GC.K.numP hε' ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])
  have hcoefk : (HahnSeries.ofPowerSeries ℤ _ P).coeff k ≠ 0 :=
    HahnSeries.coeff_orderTop_ne hordN
  have hk0 : 0 ≤ k := by
    by_contra hneg
    exact hcoefk (Risch.GC.K.coeff_ofPS_neg P (by omega))
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le hk0
  have hP0 : ∀ j < k', PowerSeries.coeff j P = 0 := fun j hj => by
    rw [← Risch.GC.K.coeff_ofPS_nat]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hordN, WithTop.coe_lt_coe]; omega)
  have hPk : PowerSeries.coeff k' P ≠ 0 := by rw [← Risch.GC.K.coeff_ofPS_nat, ← hk']; exact hcoefk
  have hkN : k' < (s.inf.places[i]).ys.length := by
    have hkk : (k' : ℤ) = -(M : ℤ) + C.n * δ.natDegree + C.n * Sx := hk'.symm.trans hkdef
    have hkle : (k' : ℤ) ≤ C.n * (C.infExp * ((C.n : ℤ) - 1)) := by
      push_cast [Nat.cast_sub (show 1 ≤ C.n by omega)] at hSle
      linarith
    rw [hWe] at hprec
    have : ((C.n * C.infExp * (C.n - 1) : ℕ) : ℤ) = C.n * (C.infExp * ((C.n : ℤ) - 1)) := by
      push_cast [Nat.cast_sub (show 1 ≤ C.n by omega)]; ring
    omega
  have hsord := Risch.G5.K.sord_eq_of_coeff hμm (Risch.GC.K.approx_numP hμm hε'
    (T := max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1)) (by omega) _)
    hP0 hPk hkN hkN
  rw [hdeq]
  simp only [Risch.GC.K.ordInf]
  rw [← hSdef]
  change (if sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length
      ((s.inf.places[i]).elemSeries C.atInf (powBK C.n)
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
        ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 <
      (s.inf.places[i]).ys.length then some (((sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length
      ((s.inf.places[i]).elemSeries C.atInf (powBK C.n)
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
        ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 : ℕ) : ℤ) -
        (s.inf.places[i]).e * Sx) else none) = _
  have hsord' : sord (s.inf.places[i]).μ (s.inf.places[i]).ys.length
      ((s.inf.places[i]).elemSeries C.atInf (powBK C.n)
        (max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1))
        ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 [])).1 = k' := hsord
  rw [hsord', if_pos hkN, hWe]
  congr 1
  omega

end Exact

end Risch.AlgC.M2
