import Risch.AlgC.M1.P3
import Risch.AlgC.M1.HermOf

/-!
# ADR 0054 stage P4 (M1⁰): the `L(D)` certificate (M1-D16, M1-S14 as amended)

With no finite fibre (`s = ⟨[], fibreInfOf C⟩`, amendment A item 3), `L(D)` is the set of
`Σ pⱼ(x) yʲ` with `ord∞ ≥ −D(∞)`. The orders `ord∞(xⁱ yʲ) = −(n i + d j)` (`d = deg T`) are distinct
mod `n`, so the power basis is already reduced: `N = S = I`, `dⱼ = ⌊(m − d j)/n⌋`, and the band
matrix at infinity is invertible (its column `j` has its first nonzero entry in row
`(m − d j) mod n`); `Linf` is its left inverse, computed by `Risch/Linear`'s `solve`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.G5

/-- A left inverse of the square matrix given by its columns: row `a` solves `Ψᵀ x = e_a`
(`Risch/Linear`'s `solve`; an empty row if the system is inconsistent). -/
def leftInvOf (cols : List (List ℚ)) : List (List ℚ) :=
  let c := cols.length
  let M : Matrix (Fin c) (Fin c) ℚ := fun i j => (cols.getD i []).getD j 0
  (List.range c).map fun a =>
    match Risch.Linear.solveF c c M (fun i => if (i : ℕ) = a then 1 else 0) with
    | .inl x => (List.range c).map fun j => if h : j < c then x ⟨j, h⟩ else 0
    | .inr _ => []

/-- `deg T` for `yⁿ = T` (`0` off G5's scope). -/
def lcDeg (C : Curve) : ℤ := match superF C with | some T => T.natDegree | none => 0

/-- The exponents `dⱼ = ⌊(m − deg T · j)/n⌋`, `m = D(∞)`. -/
def lcExps (C : Curve) (m : ℤ) : List ℤ := (List.range C.n).map fun j : ℕ => (m - lcDeg C * (j : ℤ)) / C.n

/-- **M1-D16. The `L(D)` certificate** on the support `⟨[], fibreInfOf C⟩` (amendment A): `N = S = I`,
the exponents `lcExps`, and `Linf` the left inverse of the computed band matrix at infinity. -/
def lcOf (C : Curve) (s : WSupp) (mD : Mults) : LCert :=
  let n := C.n
  let d := lcExps C (mD.inf.getD 0 0)
  let SA := infCoords C (powB n) (mid n) 1 d
  ⟨mid n, d, mid n, [], [], [], [], leftInvOf (psiInf C SA.1 SA.2 s.inf mD.inf)⟩

/-! ### At a place over `t` of `C.atInf`: membership and band entries from exact orders -/

section AtInf

open Polynomial

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck C.atInf Bi pX w)

local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

include hμm pc hε in
/-- **K2∞ complete.** With enough precision, an element of order `≥ −m` passes `memInf`. -/
lemma memInf_of_ord (b : FF C) (S : ℤ) (a : List PQ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powB C.atInf.n) C.atInf a) {m : ℤ}
    (hord : ((-m : ℤ) : WithTop ℤ) ≤ (ε (phiInf C b)).orderTop)
    (hN : (w.e : ℤ) * S - m + w.e ≤ w.ys.length) :
    memInf C S w m a = true := by
  have hmul : ε (phiInf C b) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) = HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (numP hε a) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid, eps_vecL_powB]
  have hc := (orderTop_iff_of_mulL (orderTop_den hε pc S Qt hQ0) hmul (-m)).1 hord
  have he := pc.e_pos
  simp only [memInf, infBand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  refine ⟨hN, fun k hk => ?_⟩
  have hkN : k < w.ys.length := by omega
  have hap := approx_numP hμm hε (T := max (w.M + 1) (w.ys.length + 1)) (by omega) a k hkN
  rw [← ev_nred_eq_zero hμm, ev_nred hμm]
  exact hap.trans (hc k (by omega))

include hμm pc hε in
/-- **The band entries of an element of exact order `−o`** (`0 ≤ m − o`, enough precision): the
reduced numerator coefficient at `lo + r` (`lo = e·S − m`) vanishes for `r < m − o` and not at
`r = m − o`. -/
lemma band_entry (b : FF C) (S : ℤ) (a : List PQ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powB C.atInf.n) C.atInf a) {m o : ℤ}
    (hord : (ε (phiInf C b)).orderTop = ((-o : ℤ) : WithTop ℤ)) (r : ℕ)
    (hN : (w.e : ℤ) * S - m + r < w.ys.length) (hmo : (r : ℤ) ≤ m - o) :
    (nred w.μ (iget (infBand C S w m a).2.1 ((infBand C S w m []).1 + r)) = 0 ↔ (r : ℤ) < m - o) := by
  have hmul : ε (phiInf C b) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) = HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (numP hε a) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid, eps_vecL_powB]
  have hiff := orderTop_iff_of_mulL (orderTop_den hε pc S Qt hQ0) hmul
  have h0 := (hiff (-o)).1 (le_of_eq hord.symm)
  have h1 : ¬ ∀ j : ℕ, (j : ℤ) < -o + 1 + w.e * S → PowerSeries.coeff j (numP hε a) = 0 := by
    intro h
    have := (hiff (-o + 1)).2 h
    rw [hord, WithTop.coe_le_coe] at this
    omega
  push Not at h1
  obtain ⟨j, hj1, hj2⟩ := h1
  have hj : (j : ℤ) = w.e * S - o := by
    by_contra hne
    exact hj2 (h0 j (by omega))
  set T := max (w.M + 1) (w.ys.length + 1)
  have hfst : (infBand C S w m []).1 = (w.e : ℤ) * S - m := rfl
  have hsnd : (infBand C S w m a).2.1 = (w.elemSeries C.atInf (powB C.n) T a).1 := rfl
  rw [hfst, hsnd]
  by_cases hneg : (w.e : ℤ) * S - m + r < 0
  · -- below 0: then also below the order, which is `≥ 0`
    have : (r : ℤ) < m - o := by omega
    simp only [iget, if_pos hneg, this, iff_true]
    rw [← CPolynomial.toPoly_inj, toPoly_nred_zero hμm, CPolynomial.toPoly_zero]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
  have hget : iget (w.elemSeries C.atInf (powB C.n) T a).1 ((w.e : ℤ) * S - m + r) =
      lget (w.elemSeries C.atInf (powB C.n) T a).1 k := by
    simp only [iget]; rw [if_neg hneg, hk]; rfl
  rw [hget]
  have hkN : k < w.ys.length := by omega
  have hap := approx_numP hμm hε (T := T) (by omega) a k hkN
  rw [← ev_nred_eq_zero hμm, ev_nred hμm]
  change ev w.μ (lget (w.elemSeries C.atInf (powB C.atInf.n) T a).1 k) = 0 ↔ _
  rw [hap]
  constructor
  · intro hz
    by_contra hge
    have hko : k = j := by omega
    exact hj2 (hko ▸ hz)
  · intro hlt
    exact h0 k (by omega)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

include pc hε in
/-- `ord (φ x) = −e`. -/
lemma ord_phi_x : (ε (phiInf C (xF C))).orderTop = ((-(w.e : ℤ) : ℤ) : WithTop ℤ) := by
  rw [phiInf_xF, map_inv₀, ← zpow_neg_one, orderTop_zpow (orderTop_t hε pc)]
  congr 1; ring

include pc hε in
/-- `ord (φ q(x)) = −e·deg q` for a polynomial `q ≠ 0`. -/
lemma ord_phi_poly (q : ℚ[X]) (hq : q ≠ 0) :
    (ε (phiInf C (ιA q))).orderTop = ((-(w.e * q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hx0 := xF_ne_zero C
  let _ : Invertible (xF C) := invertibleOfNonzero hx0
  have hrev : ιA q = aeval (xF C)⁻¹ (Polynomial.reverse q) * xF C ^ q.natDegree := by
    rw [← aeval_xF, aeval_def, aeval_def, ← eval₂_reverse_mul_pow, invOf_eq_inv]
  rw [hrev, map_mul, map_mul, phiInf_aeval_inv, map_pow, map_pow, HahnSeries.orderTop_mul,
    orderTop_unit hε pc _ (by rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.2 hq),
    ← zpow_natCast, orderTop_zpow (ord_phi_x hε pc), ← WithTop.coe_add]
  congr 1; ring

include pc hε in
/-- `ord (φ y) = −deg T` at a place with `e = n` (`yⁿ = T`). -/
lemma ord_phi_y {T : PQ} (hT : superF C = some T) (hT0 : CPolynomial.toPoly T ≠ 0) (he : w.e = C.n)
    (hn : 0 < C.n) : (ε (phiInf C (yF C))).orderTop = ((-(T.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have hpow := congrArg (fun z => (ε (phiInf C z)).orderTop) (yF_pow_n hT)
  simp only [map_pow] at hpow
  rw [ord_phi_poly hε pc _ hT0, ← CPolynomial.natDegree_toPoly, he] at hpow
  have hy0 : ε (phiInf C (yF C)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), HahnSeries.orderTop_zero] at hpow
    exact WithTop.top_ne_coe hpow
  have hv := (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm
  rw [← zpow_natCast, orderTop_zpow hv] at hpow
  rw [hv]
  rw [WithTop.coe_inj] at hpow ⊢
  have : (C.n : ℤ) * (HahnSeries.order (ε (phiInf C (yF C))) + T.natDegree) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · omega
  · linarith

include pc hε in
/-- `ord (φ (xᵈ yʲ)) = −(n d + deg T · j)` at a place with `e = n`. -/
lemma ord_phi_xy {T : PQ} (hT : superF C = some T) (hT0 : CPolynomial.toPoly T ≠ 0) (he : w.e = C.n)
    (hn : 0 < C.n) (d : ℤ) (j : ℕ) :
    (ε (phiInf C (xF C ^ d * yF C ^ j))).orderTop =
      ((-(C.n * d + T.natDegree * j) : ℤ) : WithTop ℤ) := by
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_pow, map_pow, HahnSeries.orderTop_mul,
    orderTop_zpow (ord_phi_x hε pc), ← zpow_natCast, orderTop_zpow (ord_phi_y hε pc hT hT0 he hn),
    ← WithTop.coe_add, he]
  congr 1; ring

end AtInf


/-! ### `leftInvOf` -/

lemma sum_zip_mul (u l : List ℚ) :
    ((u.zip l).map fun p => p.1 * p.2).sum = ∑ j ∈ Finset.range u.length, u.getD j 0 * l.getD j 0 := by
  induction u generalizing l with
  | nil => simp
  | cons a u ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
        Finset.sum_range_succ']
      simp [add_comm]

/-- **Pivots give independence.** Columns with pairwise distinct pivot rows (first nonzero entry)
are linearly independent. -/
lemma indep_of_pivot {k : ℕ} (col : Fin k → Fin k → ℚ) (r : Fin k → Fin k) (hr : Function.Injective r)
    (hpiv : ∀ i, col i (r i) ≠ 0) (hlow : ∀ i q, q < r i → col i q = 0) (c : Fin k → ℚ)
    (hc : ∀ q, ∑ i, c i * col i q = 0) : c = 0 := by
  by_contra hne
  have hS : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra h0
    apply hne
    funext i
    by_contra hi
    exact h0 ⟨i, by simpa using hi⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ r hS
  have hci : c i ≠ 0 := by simpa using hi
  have hsum := hc (r i)
  rw [Finset.sum_eq_single i] at hsum
  · exact mul_ne_zero hci (hpiv i) hsum
  · intro j _ hji
    by_cases hcj : c j = 0
    · rw [hcj, zero_mul]
    · have hle := hmin j (by simp [hcj])
      have hlt : r i < r j := lt_of_le_of_ne hle (fun h => hji (hr h).symm)
      rw [hlow j (r i) hlt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **`leftInvOf` is a left inverse** when the columns are linearly independent. -/
lemma leftInv_leftInvOf (cols : List (List ℚ))
    (hind : ∀ c : Fin cols.length → ℚ,
      (∀ q : Fin cols.length, ∑ i, c i * (cols.getD i []).getD q 0 = 0) → c = 0) :
    leftInv (leftInvOf cols) cols = true := by
  set k := cols.length with hk
  set M : Matrix (Fin k) (Fin k) ℚ := fun i j => (cols.getD i []).getD j 0 with hM
  have hinj : Function.Injective M.vecMul := by
    intro u v huv
    have h := hind (u - v) fun q => by
      have := congrFun huv q
      simp only [Matrix.vecMul, dotProduct, M] at this
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]
    funext i; have := congrFun h i; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
  have hunit : IsUnit M := Matrix.vecMul_injective_iff_isUnit.1 hinj
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.2 hunit
  have hsol : ∀ a : ℕ, ∃ x, Risch.Linear.solveF k k M (fun i : Fin k => if (i : ℕ) = a then (1 : ℚ) else 0) = .inl x ∧
      M.mulVec x = fun i : Fin k => if (i : ℕ) = a then (1 : ℚ) else 0 := fun a =>
    solve_consistent M (fun i : Fin k => if (i : ℕ) = a then (1 : ℚ) else 0) (hsurj _)
  simp only [leftInv, leftInvOf, List.length_map, List.length_range, beq_self_eq_true, Bool.true_and,
    List.all_eq_true, List.mem_range, beq_iff_eq]
  intro a ha b hb
  obtain ⟨x, hx, hMx⟩ := hsol a
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha, Option.map_some,
    Option.getD_some]
  simp only [← hk]
  rw [hx, sum_zip_mul, List.length_map, List.length_range]
  have hrow := congrFun hMx ⟨b, hb⟩
  simp only [Matrix.mulVec, dotProduct, M] at hrow
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((List.range k).map fun j => if h : j < k then x ⟨j, h⟩ else 0).getD j 0 *
    (cols.getD b []).getD j 0) k]
  rw [show (if a = b then (1 : ℚ) else 0) = if b = a then 1 else 0 by simp [eq_comm], ← hrow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some,
    Option.getD_some, dif_pos j.2, mul_comm]

/-! ### M1-S14 -/

lemma mget_mid (n i j : ℕ) (hi : i < n) (hj : j < n) : mget (mid n : Mat) i j = if i = j then 1 else 0 := by
  simp [mget, mid, List.getD_eq_getElem?_getD, hi, hj]

lemma meq_mid (n : ℕ) : meq (mmul (mid n : Mat) (mid n) n n n)
    ((mid n).map (·.map (piPow [] [] * piPow [] [] * ·))) n n = true := by
  simp only [meq, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi j hj
  have h1 : mget (mmul (mid n : Mat) (mid n) n n n) i j = if i = j then 1 else 0 := by
    simp only [mmul, mget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
    rw [Risch.GC.list_sum_range]
    simp only [← mget.eq_1, ← List.getD_eq_getElem?_getD]
    rw [Finset.sum_congr rfl fun t ht => by
      rw [mget_mid n i t hi (Finset.mem_range.1 ht), mget_mid n t j (Finset.mem_range.1 ht) hj]]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range n) i]
    simp [Finset.mem_range.2 hi]
  have h2 : mget ((mid n : Mat).map (·.map (piPow [] [] * piPow [] [] * ·))) i j = if i = j then 1 else 0 := by
    simp [mget, mid, List.getD_eq_getElem?_getD, hi, hj, piPow]
  rw [h1, h2]

lemma foldl_max_le {α β : Type*} [LinearOrder α] (l : List β) (g : β → α) (a B : α) (ha : a ≤ B)
    (hl : ∀ x ∈ l, g x ≤ B) : l.foldl (fun a x => max a (g x)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih =>
    rw [List.foldl_cons]
    exact ih _ (max_le ha (hl x List.mem_cons_self)) fun y hy => hl y (List.mem_cons_of_mem _ hy)

lemma lget_colN_mid (n i j : ℕ) (hi : i < n) (hj : j < n) :
    lget (colN (mid n : Mat) n j) i = if i = j then 1 else 0 := by
  simp only [lget, colN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  exact mget_mid n i j hi hj

/-- The denominator exponent of the closed-form certificate: `S ≤ E·(n − 1) + ⌊m/n⌋`. -/
lemma lcS_le (C : Curve) (m : ℤ) (hn : 0 < C.n) (hD : 0 ≤ lcDeg C) :
    (infCoords C (powB C.n) (mid C.n) 1 (lcExps C m)).1 ≤ C.infExp * (C.n - 1) + m / C.n := by
  set n := C.n with hndef
  set E := C.infExp
  set B : ℤ := E * (n - 1) + m / n
  have hK : ∀ j < n, ((List.range n).foldl (fun a i => max a
      ((lget (numPolyL (powB n) n (colN (mid n) n j)) i).natDegree + E * i)) 0 : ℕ) ≤ E * (n - 1) := by
    intro j hj
    refine foldl_max_le _ _ 0 _ (Nat.zero_le _) fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [lget_numPolyL_powB n _ i hi, lget_colN_mid n i j hi hj]
    have : (if i = j then (1 : PQ) else 0).natDegree = 0 := by
      split_ifs
      · rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_one, Polynomial.natDegree_one]
      · rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero]
    rw [this, zero_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hss : ∀ j < n, ((((List.range n).map fun j => numPolyL (powB n) n (colN (mid n) n j)).map fun c =>
      (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0).getD j 0 : ℤ) +
      (lcExps C m).getD j 0 - (1 * denExcept (powB n) n n).natDegree ≤ B := by
    intro j hj
    rw [List.map_map, getD_map_range _ _ hj]
    have h1 := hK j hj
    have h2 : (lcExps C m).getD j 0 ≤ m / n := by
      rw [lcExps, getD_map_range _ _ hj]
      exact Int.ediv_le_ediv (by omega) (by nlinarith)
    have h3 : ((E * (n - 1) : ℕ) : ℤ) = E * ((n : ℤ) - 1) := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
    simp only [Function.comp]
    have : ((((List.range n).foldl (fun a i => max a
        ((lget (numPolyL (powB n) n (colN (mid n) n j)) i).natDegree + E * i)) 0 : ℕ)) : ℤ) ≤ E * ((n : ℤ) - 1) := by
      rw [← h3]; exact_mod_cast h1
    have h4 : (0 : ℤ) ≤ ((1 * denExcept (powB n) n n).natDegree : ℤ) := Nat.cast_nonneg _
    simp only [B]; linarith
  simp only [infCoords]
  refine foldl_max_le _ id _ _ ?_ fun x hx => ?_
  · rw [getD_map_range _ _ hn]; exact hss 0 hn
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hss j (List.mem_range.1 hj)

lemma flatMap_single_eq_map (l : List ℕ) (g : ℕ → List ℚ) (hg : ∀ r, (g r).length = 1) :
    l.flatMap g = l.map fun r => (g r).getD 0 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hg a)
    rw [List.flatMap_cons, ih, List.map_cons, hx]
    rfl

lemma coeff_nred_eq_zero {μ : PQ} (hμm : (CPolynomial.toPoly μ).Monic)
    (h1 : (CPolynomial.toPoly μ).natDegree = 1) (a : PQ) :
    (CPolynomial.toPoly (nred μ a)).coeff 0 = 0 ↔ nred μ a = 0 := by
  have hdeg : (CPolynomial.toPoly (nred μ a)).degree ≤ 0 := by
    rw [nred, toPoly_mod_monic hμm]
    have : (CPolynomial.toPoly a % CPolynomial.toPoly μ).degree < (CPolynomial.toPoly μ).degree :=
      EuclideanDomain.mod_lt (CPolynomial.toPoly a) hμm.ne_zero
    rw [Polynomial.degree_eq_natDegree hμm.ne_zero, h1] at this
    exact Nat.WithBot.lt_one_iff_le_zero.1 this
  have hC := Polynomial.eq_C_of_degree_le_zero hdeg
  constructor
  · intro h0
    apply CPolynomial.toPoly_injective
    rw [hC, h0, map_zero, CPolynomial.toPoly_zero]
  · intro h0; rw [h0, CPolynomial.toPoly_zero, Polynomial.coeff_zero]

/-- **M1-S14 for M1⁰ (amendment A item 3).** On the run's support `⟨[], fibreInfOf C⟩`, the
produced certificate passes `checkLP`. -/
theorem checkLP_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)]
    (hs : checkSuppP C ⟨[], fibreInfOf C⟩ = true) (mD : Mults)
    (hm : checkMults ⟨[], fibreInfOf C⟩ mD = true) :
    checkLP C ⟨[], fibreInfOf C⟩ mD (lcOf C ⟨[], fibreInfOf C⟩ mD) = true := by
  -- the multiplicities: `mD = ⟨[], [m]⟩`
  have hm' := hm
  simp only [checkMults, fibreInfOf, List.length_nil, List.zip_nil_left, List.all_nil,
    Bool.and_true, Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hm'
  obtain ⟨hmf, hmi⟩ := hm'
  obtain ⟨m, hmi'⟩ : ∃ m, mD.inf = [m] := by
    match h : mD.inf, hmi with
    | [m], _ => exact ⟨m, rfl⟩
  have hmf' : mD.fin = [] := List.length_eq_zero_iff.1 hmf
  -- the curve
  have hsup : superM1 C = true := by
    simp only [checkSuppP, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1.1
  obtain ⟨T, hT, hn2, hd2, hgcd, hdk, hdat⟩ := infData_facts hsup
  set n := C.n with hndef
  set W := infWOf (infData C) with hWdef
  have hWe : W.e = n := by simp only [W, hdat]
  have hWN : W.ys.length = n * (infData C).sumA + (infData C).r + 2 + n * n * C.infExp := by
    rw [length_infW_ys, infN, hdat]
  have hDeg : lcDeg C = T.natDegree := by simp [lcDeg, hT]
  have hT0 : CPolynomial.toPoly T ≠ 0 := by
    intro h0; rw [CPolynomial.natDegree_toPoly, h0, Polynomial.natDegree_zero] at hd2; omega
  have hn0 : 0 < n := by omega
  have hE1 : 1 ≤ C.infExp := by
    by_contra h0; have : C.infExp = 0 := by omega
    rw [this, mul_zero] at hdk; omega
  -- the place at infinity and its expansion
  have sf := checkSuppP_facts hs
  have hpl : (fibreInfOf C).places = [W] := rfl
  obtain ⟨ε, hε⟩ : ∃ ε : FF C.atInf →+* LaurentSeries (Kμ W.μ), IsExpansion C.atInf W (RingEquiv.refl _) ε := by
    obtain ⟨-, ε, hε, -⟩ := fibre_place (biInf C) (mcInf C) sf.inf (fibreInfOf C) sf.fibInf ⟨0, by simp [hpl]⟩
    exact ⟨ε, hε⟩
  have pc : PlaceCheck C.atInf (biInf C) pX W :=
    placeCheck_of ((checkFibre_spec sf.fibInf).1 _ (by simp [hpl]))
  have : Fact (Irreducible (CPolynomial.toPoly W.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm : (CPolynomial.toPoly W.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  -- the certificate's data
  set d := lcExps C m with hddef
  set S := (infCoords C (powB n) (mid n) 1 d).1 with hSdef
  set As := (infCoords C (powB n) (mid n) 1 d).2 with hAsdef
  set Q := 1 * denExcept (powB n) n n with hQdef
  have hQ : CPolynomial.toPoly Q ≠ 0 := by
    rw [hQdef, CPolynomial.toPoly_mul, CPolynomial.toPoly_one, one_mul]
    exact toPoly_denAll_ne_zero sf.fin
  have hQ0 := coeff_zero_recip Q hQ
  have hAslen : As.length = n := by simp only [As, infCoords, List.length_map, List.length_range, hndef]
  have hdj : ∀ j < n, d.getD j 0 = (m - T.natDegree * j) / n := by
    intro j hj; rw [hddef, lcExps, getD_map_range _ _ hj, hDeg]
  -- the basis elements `x^{dⱼ} yʲ` and their orders
  have hbj : ∀ j < n, (xF C) ^ (d.getD j 0) * (vecL (powB n) C (colN (mid n) n j) /
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly 1)) = xF C ^ (d.getD j 0) * yF C ^ j := by
    intro j hj
    rw [CPolynomial.toPoly_one, map_one, div_one, vecL_powB, Finset.sum_eq_single j]
    · rw [lget_colN_mid n j j hj hj, if_pos rfl, CPolynomial.toPoly_one, map_one, one_mul]
    · intro i hi hij
      rw [lget_colN_mid n i j (Finset.mem_range.1 hi) hj, if_neg hij, CPolynomial.toPoly_zero, map_zero,
        zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  have hid : ∀ j < n, phiInf C (xF C ^ (d.getD j 0) * yF C ^ j) * xF C.atInf ^ S *
      algebraMap (Polynomial ℚ) (FF C.atInf) (CPolynomial.toPoly (recip Q Q.natDegree)) =
      vecL (powB C.atInf.n) C.atInf (As.getD j []) := by
    intro j hj
    rw [← hbj j hj]
    exact phiInf_basis C sf.fin (mid n) 1 (by rw [CPolynomial.toPoly_one]; exact one_ne_zero) d j hj
  have hord : ∀ j < n, (ε (phiInf C (xF C ^ (d.getD j 0) * yF C ^ j))).orderTop =
      ((-(n * d.getD j 0 + T.natDegree * j) : ℤ) : WithTop ℤ) := fun j _ =>
    ord_phi_xy hε pc hT hT0 hWe hn0 _ j
  -- the arithmetic: `0 ≤ m − oⱼ < n`, distinct mod `n`
  have hmo : ∀ j < n, m - (n * d.getD j 0 + T.natDegree * j) = (m - T.natDegree * j) % n := by
    intro j hj; rw [hdj j hj, Int.emod_def]; ring
  have hmo0 : ∀ j < n, 0 ≤ m - (n * d.getD j 0 + T.natDegree * j) := fun j hj => by
    rw [hmo j hj]; exact Int.emod_nonneg _ (by omega)
  have hmon : ∀ j < n, m - (n * d.getD j 0 + T.natDegree * j) < n := fun j hj => by
    rw [hmo j hj]; exact Int.emod_lt_of_pos _ (by omega)
  -- the precision
  have hSle := lcS_le C m hn0 (by rw [hDeg]; omega)
  have hN : (W.e : ℤ) * S - m + W.e ≤ W.ys.length := by
    rw [hWe, hWN]
    have h1 : (n : ℤ) * (m / n) ≤ m := Int.mul_ediv_self_le (by omega)
    have h2 : (n : ℤ) * S ≤ n * (C.infExp * (n - 1) + m / n) :=
      mul_le_mul_of_nonneg_left hSle (by omega)
    push_cast
    have h3 : (0 : ℤ) ≤ n * (infData C).sumA + (infData C).r + 2 := by positivity
    have h4 : (n : ℤ) ≤ n * C.infExp := by nlinarith
    nlinarith
  -- K2∞
  have hmem : ∀ a ∈ As, memInf C S W m a = true := by
    intro a ha
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 ha
    have hj' : j < n := by omega
    have : a = As.getD j [] := by rw [List.getD_eq_getElem _ _ hj, hja]
    subst this
    refine memInf_of_ord hμm hε pc _ S _ _ hQ0 (hid j hj') ?_ hN
    rw [hord j hj', WithTop.coe_le_coe]; have := hmo0 j hj'; omega
  -- K6: the band matrix's entries
  set Ψ := psiInf C S As (fibreInfOf C) [m] with hΨdef
  have hΨlen : Ψ.length = n := by rw [hΨdef, psiInf_eq, List.length_map, hAslen]
  have hμ1 : (CPolynomial.toPoly W.μ).natDegree = 1 := by
    show (CPolynomial.toPoly pX).natDegree = 1
    rw [toPoly_pX, Polynomial.natDegree_X]
  have hent : ∀ i < n, ∀ q < n, (Ψ.getD i []).getD q 0 =
      (CPolynomial.toPoly (nred W.μ (iget (infBand C S W m (As.getD i [])).2.1
        ((infBand C S W m []).1 + q)))).coeff 0 := by
    intro i hi q hq
    have hlen1 : ∀ a : PQ, (resCoords W.μ a).length = 1 := fun a => by
      rw [length_resCoords, CPolynomial.natDegree_toPoly, hμ1]
    have hiA : i < As.length := by omega
    have hΨi : Ψ.getD i [] = ((fibreInfOf C).places.zip [m]).flatMap fun wm =>
        (List.range wm.1.e).flatMap fun r : ℕ => resCoords wm.1.μ
          (iget (infBand C S wm.1 wm.2 (As.getD i [])).2.1 ((infBand C S wm.1 wm.2 []).1 + (r : ℤ))) := by
      rw [hΨdef, psiInf_eq, List.getD_eq_getElem (As.map _) [] (by rw [List.length_map]; omega),
        List.getElem_map, List.getD_eq_getElem As [] hiA]
    rw [hΨi]
    rw [show (fibreInfOf C).places.zip [m] = [(W, m)] from rfl, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, flatMap_single_eq_map _ _ fun r => hlen1 _, hWe, getD_map_range _ _ hq,
      resCoords_getD, if_pos (by rw [CPolynomial.natDegree_toPoly, hμ1]; omega)]
  have hband : ∀ i < n, ∀ q < n, (q : ℤ) ≤ m - (n * d.getD i 0 + T.natDegree * i) →
      ((Ψ.getD i []).getD q 0 = 0 ↔ (q : ℤ) < m - (n * d.getD i 0 + T.natDegree * i)) := by
    intro i hi q hq hqo
    rw [hent i hi q hq, coeff_nred_eq_zero hμm hμ1]
    exact band_entry hμm hε pc _ S _ _ hQ0 (hid i hi) (hord i hi) q (by rw [hWe] at hN ⊢; omega) hqo
  -- the pivots
  have hlt : ∀ i : Fin Ψ.length, (i : ℕ) < n := fun i => hΨlen ▸ i.2
  have hrow : ∀ i : Fin Ψ.length, ((m - T.natDegree * (i : ℕ)) % n).toNat < Ψ.length := by
    intro i
    have := hmon i (hlt i); rw [hmo i (hlt i)] at this
    have := hΨlen; omega
  have hinj : Function.Injective fun i : Fin Ψ.length => (⟨_, hrow i⟩ : Fin Ψ.length) := by
    intro i j hij
    simp only [Fin.mk.injEq] at hij
    have hi := hmo0 i (hlt i); have hj := hmo0 j (hlt j)
    rw [hmo i (hlt i)] at hi; rw [hmo j (hlt j)] at hj
    have he : (m - T.natDegree * (i : ℕ)) % n = (m - T.natDegree * (j : ℕ)) % n := by omega
    rw [Int.emod_def, Int.emod_def] at he
    have hdvd : (n : ℤ) ∣ (T.natDegree : ℤ) * ((j : ℕ) - (i : ℕ) : ℤ) :=
      ⟨(m - T.natDegree * (i : ℕ)) / n - (m - T.natDegree * (j : ℕ)) / n, by linarith⟩
    have hcop : IsCoprime (n : ℤ) (T.natDegree : ℤ) := Nat.isCoprime_iff_coprime.2 hgcd
    have h2 := hcop.dvd_of_dvd_mul_left hdvd
    have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by
      have := hlt i; have := hlt j; rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have hinv : leftInv (leftInvOf Ψ) Ψ = true := by
    apply leftInv_leftInvOf
    intro c hc
    refine indep_of_pivot (fun i q => (Ψ.getD i []).getD q 0) _ hinj (fun i => ?_) (fun i q hq => ?_) c hc
    · have hi : (i : ℕ) < n := hlt i
      have hr := hmo i hi
      have h0 := hmo0 i hi
      intro hz
      have hr' := hrow i
      have := (hband i hi ((m - T.natDegree * (i : ℕ)) % n).toNat (by have := hΨlen; omega)
        (by omega)).1 hz
      omega
    · have hi : (i : ℕ) < n := hlt i
      have hr := hmo i hi
      have h0 := hmo0 i hi
      have hq' : (q : ℕ) < ((m - T.natDegree * (i : ℕ)) % n).toNat := hq
      have hq2 := hlt q
      exact (hband i hi q hq2 (by omega)).2 (by omega)
  -- assemble
  have hA : (mid C.n : Mat).length = C.n := by simp [mid]
  have hB : (mid C.n : Mat).all (fun x => x.length == C.n) = true := by simp [mid]
  have hC : (lcExps C m).length = C.n := by simp [lcExps]
  simp only [checkLP, hs, hm, lcOf, hmf', hmi', Bool.true_and, beq_self_eq_true, List.length_nil,
    List.zip_nil_right, List.all_nil, Bool.and_true, List.map_nil, List.getD_cons_zero, meq_mid,
    hA, hB, hC, Bool.and_eq_true]
  refine ⟨?_, hinv⟩
  simp only [List.all_eq_true]
  intro wm hwm a ha
  rw [show (fibreInfOf C).places.zip [m] = [(W, m)] from rfl, List.mem_singleton] at hwm
  subst hwm
  exact hmem a ha

/-! ### Why M1-S14 takes the run's support (amendment A item 3) -/

lemma le_foldl_max' {α β : Type*} [LinearOrder α] (l : List β) (g : β → α) (a : α) :
    a ≤ l.foldl (fun a x => max a (g x)) a ∧ ∀ x ∈ l, g x ≤ l.foldl (fun a x => max a (g x)) a := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | cons y l ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max a (g y))
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

lemma le_foldl_max_getD (f : ℕ → ℤ) (n j : ℕ) (hj : j < n) :
    f j ≤ ((List.range n).map f).foldl max (((List.range n).map f).getD 0 0) :=
  le_foldl_max_list _ _ _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-- **The precision a passing certificate needs.** With no finite fibre, one place `w` at infinity
and `D(∞) = m ≥ 0`, any certificate passing `checkLP` forces `e·E·(n − 1) − m + e ≤ |ys|`: `L(D)`
contains `1`, so some `dⱼ ≥ 0` (M1-S17), and then the band at infinity starts at
`lo = e·S − m ≥ e·E·(n − 1) − m`. So `checkSuppP` (which reads no precision) does not make
`checkLP` satisfiable, and M1-S14 is stated on the run's support `⟨[], fibreInfOf C⟩`. -/
theorem checkLP_prec (C : Curve) (fw : FibreW) (w : PlaceW) (hpl : fw.places = [w]) (m : ℤ)
    (hm0 : 0 ≤ m) (lc : LCert) (h : checkLP C ⟨[], fw⟩ ⟨[], [m]⟩ lc = true) :
    (w.e : ℤ) * (C.infExp * ((C.n : ℤ) - 1)) - m + w.e ≤ w.ys.length := by
  have hs : checkSuppP C ⟨[], fw⟩ = true := by
    simp only [checkLP, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hsup : superM1 C = true := by
    simp only [checkSuppP, Bool.and_eq_true] at hs; exact hs.1.1.1.1.1.1
  have : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' C _ (checkEis_eisOf C hsup)⟩
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hsup
  obtain ⟨D, hD, hspan, -⟩ := LP_basis C _ _ lc h
  -- `1 ∈ L(D)`, so some `dⱼ ≥ 0`
  have h1 : (1 : FF C) ∈ LSpace C D := by
    intro p
    rw [show D p = wdivFun C ⟨[], fw⟩ ⟨[], [m]⟩ p from congrFun hD p]
    have hval : Place.val C p 1 = 1 := by cases p <;> simp [Place.val]
    rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp]
    cases p with
    | inl v => simp [wdivFun]
    | inr v => simp only [wdivFun, hpl]; simp; split_ifs <;> omega
  rw [hspan] at h1
  obtain ⟨ji⟩ : Nonempty (LIdx C lc) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Set.range_eq_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨j, i⟩ := ji
  have hdj : 0 ≤ lc.d.getD j 0 := by have := i.2; omega
  -- K2∞'s precision bit
  set δ := piPow (([] : List FibreW).map (·.π)) lc.dexp
  set S := (infCoords C (powB C.n) lc.N δ lc.d).1
  set As := (infCoords C (powB C.n) lc.N δ lc.d).2
  have hok : (w.e : ℤ) * S - m + w.e ≤ w.ys.length := by
    simp only [checkLP, Bool.and_eq_true] at h
    have h2 := h.2.1
    simp only [hpl, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true,
      List.all_eq_true] at h2
    have hA : As.getD 0 [] ∈ As := by
      rw [List.getD_eq_getElem _ _ (by simp [As, infCoords]; omega)]; exact List.getElem_mem _
    have := h2 _ hA
    simp only [memInf, infBand, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  -- `S ≥ E·(n − 1) + dⱼ`
  have hS : C.infExp * ((C.n : ℤ) - 1) + lc.d.getD j 0 ≤ S := by
    have hδ : δ = 1 := rfl
    have hQ : (δ * denExcept (powB C.n) C.n C.n).natDegree = 0 := by
      rw [hδ, denExcept_powB, one_mul, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_one,
        Polynomial.natDegree_one]
    simp only [S, infCoords, hQ]
    have hj : (j : ℕ) < C.n := j.2
    refine le_trans ?_ (le_foldl_max_getD _ C.n j hj)
    beta_reduce
    simp only [List.map_map, getD_map_range _ _ hj, Function.comp, Nat.cast_zero, sub_zero]
    have hK := (le_foldl_max' (List.range C.n) (fun i => (lget (numPolyL (powB C.n) C.n (colN lc.N C.n j)) i).natDegree +
      C.infExp * i) 0).2 (C.n - 1) (List.mem_range.2 (by omega))
    have : ((C.infExp * (C.n - 1) : ℕ) : ℤ) = C.infExp * ((C.n : ℤ) - 1) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ C.n)]; ring
    have hK' : C.infExp * (C.n - 1) ≤ (List.range C.n).foldl (fun a i => max a
        ((lget (numPolyL (powB C.n) C.n (colN lc.N C.n j)) i).natDegree + C.infExp * i)) 0 := by omega
    have := (Nat.cast_le (α := ℤ)).2 hK'
    push_cast [Nat.cast_sub (by omega : 1 ≤ C.n)] at this
    linarith
  have he : (0 : ℤ) ≤ w.e := Nat.cast_nonneg _
  nlinarith

end Risch.AlgC.M1
