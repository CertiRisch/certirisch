import Risch.AlgC.M2.RB.PrinKReadInf

/-!
# ADR 0060 stage S5a: `ordInf` is exact at every listed place at infinity (milestone 2's `ordInf_exactK` on K1)

Milestone 2's `ordInf_exactK` without `gcd(n, deg f) = 1`: the ramification `e` stays general, and the order of
`vecL u / δ` at the place is a hypothesis (`hz`), not computed from the single place at infinity. The read index is
`d + e·S`, and `S ≤ Kb − deg δ` once every coordinate has `deg u_j + E·j ≤ Kb` and `E·(n − 1) ≤ Kb` (`ordS_leK`:
zero coordinates count `E·j`). `precPK3`'s clause with `infReadK'` (§11w) is `e·(Kb − deg δ) + d < N′`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain Risch.AlgC.M2

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K W}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

set_option maxHeartbeats 800000 in
/-- **`ordInf` is exact** at a listed place at infinity, any `e` (K1), given the read index itself below `#ys`:
`d + e·S < N` with `S = infCoords`'s shift (§11au: the form `exactAt3_mono` needs). -/
theorem ordInf_exact3_S (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB) (hn0 : 0 < C.n)
    (i : ℕ) (hi : i < s.inf.places.length) (δ : Poly K) (hδ : tp δ ≠ 0) (u : List (Poly K)) (d : ℤ)
    (hz : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) = WithZero.exp (-d))
    (hprec : d + ((s.inf.places[i]).e : ℤ) * (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 <
      (s.inf.places[i]).ys.length) :
    Risch.GC.K.ordInf C (powBK C.n) δ (s.inf.places[i]) u = some d := by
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
  -- the order of `b` is the hypothesis
  have hordb := M1.orderTop_of_val d (hz w ((huniq w).2 rfl)) (hbr _)
  set Sx := (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 with hSdef
  -- the numerator's order
  have hden := Risch.GC.K.orderTop_den hε' pc Sx _ hQ0
  have hordN : (HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.numP hε'
      ((Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).2.getD 0 []))).orderTop =
      ((d + (s.inf.places[i]).e * Sx : ℤ) : WithTop ℤ) := by
    rw [← hmul, HahnSeries.orderTop_mul, hordb, hden, ← WithTop.coe_add]
  set k : ℤ := d + (s.inf.places[i]).e * Sx with hkdef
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
    have hkk : (k' : ℤ) = d + (s.inf.places[i]).e * Sx := hk'.symm.trans hkdef
    omega
  have hsord := Risch.G5.K.sord_eq_of_coeff hμm (Risch.GC.K.approx_numP hμm hε'
    (T := max ((s.inf.places[i]).M + 1) ((s.inf.places[i]).ys.length + 1)) (by omega) _)
    hP0 hPk hkN hkN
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
  rw [hsord', if_pos hkN]
  congr 1
  omega

set_option maxHeartbeats 800000 in
/-- **`ordInf` is exact** at a listed place at infinity, any `e` (K1). -/
theorem ordInf_exact3 (hs : Risch.GC.K.SuppFacts S C B mc Bi mci s)
    {mcB : MaxCert K} (hmax : Risch.GC.K.BasisFacts C (powBK C.n) mcB) (hn0 : 0 < C.n)
    (i : ℕ) (hi : i < s.inf.places.length) (δ : Poly K) (hδ : tp δ ≠ 0) (u : List (Poly K))
    (Kb : ℕ) (hKE : C.infExp * (C.n - 1) ≤ Kb)
    (hKb : ∀ j < C.n, lget u j ≠ 0 → (lget u j).natDegree + C.infExp * j ≤ Kb) (d : ℤ)
    (hz : ∀ w : Risch.GC.K.InfPlace C, Risch.GC.K.PlaceIs C.atInf (s.inf.places[i]) w.1.asIdeal →
      Risch.GC.K.Place.val C (.inr w) (Risch.GC.K.vecL (powBK C.n) C u / ιA (tp δ)) = WithZero.exp (-d))
    (hprec : ((s.inf.places[i]).e : ℤ) * ((Kb : ℤ) - δ.natDegree) + d < (s.inf.places[i]).ys.length) :
    Risch.GC.K.ordInf C (powBK C.n) δ (s.inf.places[i]) u = some d := by
  have hQeq : δ * denExcept (powBK C.n) C.n C.n = δ := by rw [Risch.GC.K.denExcept_powB, mul_one]
  set Sx := (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 with hSdef
  have hSle := ordS_leK C δ u (C.n * Kb) hn0 (Nat.mul_le_mul_left _ hKE) (fun j hj => by
    refine Nat.mul_le_mul_left _ ?_
    by_cases huj : lget u j = 0
    · rw [huj, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero, zero_add]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hKE
    · exact hKb j hj huj)
  rw [← hSdef, hQeq] at hSle
  have hSle' : Sx ≤ (Kb : ℤ) - δ.natDegree := by
    have hn0' : (0 : ℤ) < C.n := by exact_mod_cast hn0
    have h2 : (C.n : ℤ) * Sx ≤ C.n * ((Kb : ℤ) - δ.natDegree) := by
      have h3 : ((C.n * Kb : ℕ) : ℤ) = C.n * (Kb : ℤ) := by push_cast; ring
      rw [h3] at hSle
      linarith
    exact le_of_mul_le_mul_left h2 hn0'
  refine ordInf_exact3_S hs hmax hn0 i hi δ hδ u d hz ?_
  have he0 : (0 : ℤ) ≤ (s.inf.places[i]).e := by positivity
  have := mul_le_mul_of_nonneg_left hSle' he0
  rw [← hSdef]
  linarith

/-- A present reading's read index is below `#ys`: `ordInf … = some d` gives `d + e·S < N`. -/
lemma ordInf_some_read {δ : Poly K} {w : Risch.GC.K.PlaceWK K W} {u : List (Poly K)} {d : ℤ}
    (h : Risch.GC.K.ordInf C (powBK C.n) δ w u = some d) :
    d + (w.e : ℤ) * (Risch.GC.K.infCoords C (powBK C.n) (u.map fun c => [c]) δ [0]).1 < w.ys.length := by
  simp only [Risch.GC.K.ordInf] at h
  split_ifs at h with hk
  cases h
  omega

end Risch.AlgC.M3
