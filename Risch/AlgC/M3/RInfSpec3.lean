import Risch.AlgC.M3.ResInfEm3
import Risch.AlgC.M3.CharpolyU3
import Risch.AlgC.M3.FibreInf3Place

/-!
# ADR 0060 stage S3: M3-S4 `rInf_spec` (the residues at infinity are read by `R∞`)

At every `DPlace` over `x = ∞` (`ord φ(x) = −E < 0`), the residue of the `y^{≥1}` part is `(E/e)·z` with
`z = Σ_m c_m·u^m` (`u = V(0)`, `uᵍ = lc T`), a root of `rInf (upper (red inp))`:
* the components `yᵏ`, `e ∤ k`, have no residue (`res_inf_y3`);
* the component `y^{e·m}` has residue `(E/e)·c_m·u^m` (`res_inf_em`, `infCoef_eq`);
* `z` is a root of `charpolyU g (lc T) (c_m)` (`charpolyU_root`).
The statement is over general place data (`DPlace`); `rInf` is the closed-form producer it judges.
-/

namespace Risch.AlgC.M3

open CompPoly Polynomial Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5

local notation "tp" => CPolynomial.toPoly

lemma red_num_getD {inp : AlgInput} (hlen : inp.num.length ≤ inp.C.n) {k : ℕ} (hk : k < inp.C.n) :
    (red inp).num.getD k 0 = inp.num.getD k 0 := by
  have h0 : inp.num.length - inp.C.n = 0 := by omega
  show (yreduce inp.C.n inp.C.low inp.num).getD k 0 = _
  simp only [yreduce, h0, List.range_zero, List.foldl_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma upper_red_num_getD {inp : AlgInput} (hlen : inp.num.length ≤ inp.C.n) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < inp.C.n) : (upper (red inp)).num.getD k 0 = inp.num.getD k 0 := by
  show (0 :: (red inp).num.drop 1).getD k 0 = _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    show 1 + k' = k' + 1 by omega, red_num_getD hlen hk]

/-- **The residue at a place over `∞`, with its value** (cyclic-specific): `−ord φ(x) = e·E'` and the
residue of the `y^{≥1}` part is `E'·β(u)`, `u = (φ(y)ᵉ·φ(x)^{−d/g})(0)`, `β` the list `rInf` reads. -/
theorem res_inf_eq {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) {T : PQ} (hT : superF inp.C = some T)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hinf : (p.φ R.x).order < 0) :
    ∃ E' : ℕ, 1 ≤ E' ∧ -(p.φ R.x).order = ((inp.C.n / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ) * E' ∧
      p.res (R.gVal - g0Val R) = (E' : Ck) * evalU (Nat.gcd inp.C.n T.natDegree)
        ((List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
          infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
            (upper (red inp)).den m)
        ((p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T.natDegree) *
          p.φ R.x ^ (-((T.natDegree / Nat.gcd inp.C.n T.natDegree : ℕ) : ℤ))).coeff 0) := by
  classical
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  -- the place
  have hx0 : p.φ R.x ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at hinf; exact lt_irrefl _ hinf
  set E : ℤ := -(p.φ R.x).order with hEdef
  have hE : 0 < E := by omega
  have hx : (p.φ R.x).orderTop = ((-E : ℤ) : WithTop ℤ) := by
    rw [hEdef, neg_neg]; exact (HahnSeries.order_eq_orderTop_of_ne_zero hx0).symm
  obtain ⟨hVg, hVo, heE, hug⟩ := infV_facts hk hT R p hE hx
  set n := inp.C.n with hn
  set g := Nat.gcd n T.natDegree with hg
  set e := n / g with he
  set d' := T.natDegree / g with hd'
  set u := (p.φ R.y ^ e * p.φ R.x ^ (-(d' : ℤ))).coeff 0 with hu
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n T.natDegree)
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at heg; omega
  obtain ⟨E', hE'⟩ := heE
  have hE'1 : 1 ≤ E' := by
    by_contra h; have : E' ≤ 0 := by omega
    have : (e : ℤ) * E' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    omega
  -- the coefficients `β_m`
  set β : List ℚ := (List.range g).map fun m =>
    if m = 0 then 0 else infCoef n T ((upper (red inp)).num.getD (e * m) 0) (upper (red inp)).den m with hβ
  refine ⟨E'.toNat, by omega, by rw [Int.toNat_of_nonneg (by omega)]; linarith, ?_⟩
  · have hvx0 : R.vx 0 = 0 := by simp [AlgReal.vx]
    -- (a) the `y^{≥1}` part as a sum over `1 ≤ k < n`
    set t : ℕ → L := fun k => if k = 0 then 0 else R.vx (inp.num.getD k 0) / R.vx inp.den * R.y ^ k with ht
    have hsplit : R.gVal - g0Val R = ∑ k ∈ Finset.range n, t k := by
      have h1 : ∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i =
          ∑ i ∈ Finset.range n, R.vx (inp.num.getD i 0) * R.y ^ i := by
        refine Finset.sum_subset (Finset.range_subset_range.2 hlen) fun i hi hni => ?_
        rw [List.getD_eq_default _ _ (by simpa using hni), hvx0, zero_mul]
      rw [AlgReal.gVal, g0Val, h1, Finset.sum_div]
      obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hn', Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, mul_one]
      simp only [ht, if_pos rfl, add_zero, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => by rw [if_neg (Nat.succ_ne_zero i), mul_div_right_comm]
    rw [hsplit, DPlace.res_sum]
    set F : ℕ → Ck := fun m => if m = 0 then 0 else ((E'.toNat : ℕ) : Ck) * algebraMap ℚ Ck (sget β m) * u ^ m with hF
    have hsβ : ∀ m, m < g → sget β m = if m = 0 then 0 else infCoef n T (inp.num.getD (e * m) 0) inp.den m := by
      intro m hm
      rw [hβ, sget, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range]
      split_ifs with hm0
      · rfl
      · rw [upper_red_num_getD hlen (by have := Nat.mul_le_mul_left e (show 1 ≤ m by omega); omega)
          (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hm (by omega)) heg)]
        rfl
    have hterm : ∀ k ∈ Finset.range n, p.res (t k) = if k % e = 0 then F (k / e) else 0 := by
      intro k hkr
      have hk' := Finset.mem_range.1 hkr
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [ht, if_pos rfl, Nat.zero_mod, Nat.zero_div, hF]
        rw [DPlace.res, map_zero, zero_mul]; rfl
      have htk : t k = R.vx (inp.num.getD k 0) / R.vx inp.den * R.y ^ k := by
        simp only [ht, if_neg (show k ≠ 0 by omega)]
      rw [htk]
      split_ifs with hek
      · -- `k = e·m`
        obtain ⟨m, rfl⟩ : e ∣ k := Nat.dvd_of_mod_eq_zero hek
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk1; omega
        have hmg : m < g := by
          by_contra h; have := Nat.mul_le_mul_left e (show g ≤ m by omega); omega
        rw [Nat.mul_div_cancel_left _ (by omega)]
        simp only [hF, if_neg (show m ≠ 0 by omega)]
        rw [hsβ m hmg, if_neg (show m ≠ 0 by omega)]
        set num := inp.num.getD (e * m) 0 with hnum
        by_cases hn0 : num = 0
        · rw [hn0, hvx0, zero_div, zero_mul, DPlace.res, map_zero, zero_mul]
          have : infCoef n T 0 inp.den m = 0 := by simp [infCoef]
          rw [this, map_zero, mul_zero, zero_mul]; rfl
        have hres := res_inf_em hk hT R p hE hx num inp.den hd m
        rw [hres]
        have hjz : ((T.natDegree * m / g : ℕ) : ℤ) = ((d' : ℕ) : ℤ) * m := by
          rw [hd', (Nat.div_mul_right_comm (Nat.gcd_dvd_right n T.natDegree) m).symm]; push_cast; ring
        have hT0 : T ≠ 0 := by
          intro h0; rw [h0, CPolynomial.natDegree_toPoly, CPolynomial.toPoly_zero, Polynomial.natDegree_zero] at hd2
          omega
        have hord : ((p.φ R.x).order : Ck) = -((e : ℤ) * E' : ℤ) := by rw [← hE']; push_cast [hEdef]; ring
        by_cases hj : 0 ≤ (num.natDegree : ℤ) - inp.den.natDegree + ((T.natDegree / g : ℕ) : ℤ) * m + 1
        · rw [if_pos hj, infCoef_eq n T num inp.den m hg1 hT0 hn0 hd (by rw [hjz]; linarith), hord]
          have hidx : ((num.natDegree : ℤ) + ((T.natDegree * m / g : ℕ) : ℤ) + 1 - inp.den.natDegree).toNat =
              ((num.natDegree : ℤ) - inp.den.natDegree + ((T.natDegree / g : ℕ) : ℤ) * m + 1).toNat := by
            rw [hjz]; congr 1; ring
          rw [hidx]
          have hlcD : inp.den.leadingCoeff ≠ 0 := by
            rw [CPolynomial.leadingCoeff_toPoly, ne_eq, Polynomial.leadingCoeff_eq_zero]
            intro h0; exact hd (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
          have he0 : ((e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
          rw [show ((E'.toNat : ℕ) : Ck) = ((E' : ℤ) : Ck) by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
          simp only [map_div₀, map_neg, map_mul, map_natCast, map_inv₀, Int.cast_neg, Int.cast_mul,
            Int.cast_natCast]
          have hlcD' : algebraMap ℚ Ck inp.den.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).2 hlcD
          field_simp
          ring
        · rw [if_neg hj]
          have : infCoef n T num inp.den m = 0 := by
            simp only [infCoef]
            rw [if_pos]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            right; rw [← hg, ← hjz] at *; push_neg at hj; linarith
          rw [this]; simp
      · -- `e ∤ k`: no residue
        have hek' : ¬ inp.C.n / Nat.gcd inp.C.n T.natDegree ∣ k := fun h => hek (Nat.mod_eq_zero_of_dvd h)
        have hψ : R.vx (inp.num.getD k 0) / R.vx inp.den =
            (R.toGd (R.deg3 hk)).ψ (algebraMap Ck[X] (RatFunc Ck) ((tp (inp.num.getD k 0)).map (algebraMap ℚ Ck)) /
              algebraMap Ck[X] (RatFunc Ck) ((tp inp.den).map (algebraMap ℚ Ck))) := by
          rw [map_div₀, ← (R.toGd (R.deg3 hk)).vx_eq_ψ, ← (R.toGd (R.deg3 hk)).vx_eq_ψ]; rfl
        rw [hψ]
        exact res_inf_y3 hk R p hE hx hT hk1 hk' hek' _
    rw [Finset.sum_congr rfl hterm, ← heg, mul_comm e g, sum_range_mul_ite e g he1 F, evalU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    split_ifs with hm0
    · rw [hm0, hsβ 0 (by omega), if_pos rfl, map_zero, zero_mul, mul_zero]
    · ring

/-- **M3-S4. The residues at infinity are read by `R∞`** (spike C3b): at every `DPlace` over
`x = ∞`, the residue of the `y^{≥1}` part is `e′·z` with `z` a root of `rInf (upper (red inp))`
(`e′ ≥ 1` a reparametrization's index; at a place's own uniformizer `e′ = 1`). -/
theorem rInf_spec {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n)
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L)
    (hinf : (p.φ R.x).order < 0) :
    ∃ (e : ℕ) (z : Ck), 1 ≤ e ∧ p.res (R.gVal - g0Val R) = (e : Ck) * z ∧
      cval z (rInf (upper (red inp))) = 0 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, superF inp.C = some T := by
    cases h : superF inp.C with
    | none => simp [kumSqf, h] at hk
    | some T => exact ⟨T, rfl⟩
  obtain ⟨E', hE'1, hEe, hres⟩ := res_inf_eq hk hd hlen hT R p hinf
  have hx0 : p.φ R.x ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at hinf; exact lt_irrefl _ hinf
  have hE : 0 < -(p.φ R.x).order := by omega
  have hx : (p.φ R.x).orderTop = ((-(-(p.φ R.x).order) : ℤ) : WithTop ℤ) := by
    rw [neg_neg]; exact (HahnSeries.order_eq_orderTop_of_ne_zero hx0).symm
  obtain ⟨-, -, -, hug⟩ := infV_facts hk hT R p hE hx
  obtain ⟨hn2, -, -⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  refine ⟨E', _, hE'1, hres, ?_⟩
  have hr : rInf (upper (red inp)) = charpolyU (Nat.gcd inp.C.n T.natDegree) T.leadingCoeff
      ((List.range (Nat.gcd inp.C.n T.natDegree)).map fun m => if m = 0 then 0 else
          infCoef inp.C.n T ((upper (red inp)).num.getD (inp.C.n / Nat.gcd inp.C.n T.natDegree * m) 0)
            (upper (red inp)).den m) := by
    show (match superF (upper (red inp)).C with
      | none => pX
      | some T => charpolyU (Nat.gcd (upper (red inp)).C.n T.natDegree) T.leadingCoeff
          ((List.range (Nat.gcd (upper (red inp)).C.n T.natDegree)).map fun m =>
            if m = 0 then 0 else infCoef (upper (red inp)).C.n T ((upper (red inp)).num.getD
              ((upper (red inp)).C.n / Nat.gcd (upper (red inp)).C.n T.natDegree * m) 0) (upper (red inp)).den m)) = _
    rw [show (upper (red inp)).C = inp.C from rfl, hT]
  rw [hr]
  exact charpolyU_root _ (Nat.gcd_pos_of_pos_left _ (by omega)) _ _ _ hug

end Risch.AlgC.M3
