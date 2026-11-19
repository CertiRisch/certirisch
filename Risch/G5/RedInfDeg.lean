import Risch.G5.RedBridge
import Risch.GC.Div.Band

/-!
# G5c milestone 2 (C2-br): the degree of the norm, through the sheets at infinity

Over an algebraically closed `K` with `n ≠ 0` in `K` and `gcd(n, deg F) = 1`: for `b ≠ 0`,
`deg N(b) = max_k (n·deg bₖ + k·deg F)` over `bₖ ≠ 0` (`natDegree_nrmK_eq`). In `K((s))` with
`x = s⁻ⁿ`, `F(s⁻ⁿ) = Yⁿ` with `Y = s^{−deg F}·U(s)`, `U` a unit power series (`U ⁿ = F*`, the reversed
`F` at `sⁿ`); the norm is the product of the `n` sheet sums `Σₖ bₖ(s⁻ⁿ)(ζʲY)ᵏ`, whose terms have the
distinct orders `−(n·deg bₖ + k·deg F)` (`gcd = 1`), so each sheet sum has order `−max`.
-/

namespace Risch.G5

open Polynomial

section

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

/-- The order of a finite sum with a unique term of least order. -/
lemma orderTop_sum_unique {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries K) {j : ι} (hj : j ∈ s)
    (h : ∀ i ∈ s, i ≠ j → (f j).orderTop < (f i).orderTop) :
    (∑ i ∈ s, f i).orderTop = (f j).orderTop := by
  classical
  rw [← Finset.add_sum_erase s f hj]
  by_cases htop : (f j).orderTop = ⊤
  · have hempty : s.erase j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have := h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [htop] at this; exact not_top_lt this
    rw [hempty, Finset.sum_empty, add_zero]
  have hrest : ∀ t ⊆ s.erase j, (f j).orderTop < (∑ i ∈ t, f i).orderTop := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact lt_top_iff_ne_top.2 htop
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := h a (Finset.mem_of_mem_erase (ht (Finset.mem_insert_self a t)))
        (Finset.ne_of_mem_erase (ht (Finset.mem_insert_self a t)))
      have h2 := ih ((Finset.subset_insert a t).trans ht)
      exact lt_of_lt_of_le (lt_min h1 h2) HahnSeries.min_orderTop_le_orderTop_add
  exact HahnSeries.orderTop_add_eq_left (hrest _ le_rfl)

/-- `x ↦ s⁻ⁿ`. -/
noncomputable def invRH (n : ℕ) : K[X] →+* LaurentSeries K :=
  eval₂RingHom HahnSeries.C (HahnSeries.single (-(n : ℤ)) 1)

lemma invRH_eq_sum (n : ℕ) (P : K[X]) :
    invRH n P = ∑ i ∈ Finset.range (P.natDegree + 1),
      HahnSeries.single (-((n * i : ℕ) : ℤ)) (P.coeff i) := by
  rw [invRH, coe_eval₂RingHom, eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HahnSeries.single_pow, HahnSeries.C_mul_eq_smul, one_pow]
  have hi : i • (-(n : ℤ)) = -((n * i : ℕ) : ℤ) := by rw [nsmul_eq_mul]; push_cast; ring
  rw [hi]
  ext m
  simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
  split_ifs <;> simp

lemma orderTop_invRH (n : ℕ) (hn : 0 < n) (P : K[X]) (hP : P ≠ 0) :
    (invRH n P).orderTop = ((-((n * P.natDegree : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  rw [invRH_eq_sum, orderTop_sum_unique _ _ (Finset.self_mem_range_succ _)]
  · exact HahnSeries.orderTop_single (r := P.coeff P.natDegree) (leadingCoeff_ne_zero.2 hP)
  · intro i hi hne
    rw [HahnSeries.orderTop_single (r := P.coeff P.natDegree) (leadingCoeff_ne_zero.2 hP)]
    by_cases hc : P.coeff i = 0
    · rw [hc, HahnSeries.single_eq_zero, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
    · rw [HahnSeries.orderTop_single hc, WithTop.coe_lt_coe]
      have : i < P.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne
      have : n * i < n * P.natDegree := Nat.mul_lt_mul_of_pos_left this hn
      omega

lemma invRH_ne_zero (n : ℕ) (hn : 0 < n) (P : K[X]) (hP : P ≠ 0) : invRH n P ≠ 0 := by
  intro h0
  have := orderTop_invRH n hn P hP
  rw [h0, HahnSeries.orderTop_zero] at this
  exact WithTop.top_ne_coe this

end

section Alg

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

/-- `Risch.GC.coeff_ofPS_nat`, universe-polymorphic (for E-S1 over any `K`, G5c milestone 3). -/
private lemma coeff_ofPS_nat' (S : PowerSeries K) (j : ℕ) :
    (ofPS S).coeff (j : ℤ) = PowerSeries.coeff j S :=
  HahnSeries.ofPowerSeries_apply_coeff S j

private lemma coeff_ofPS_neg' (S : PowerSeries K) {i : ℤ} (hi : i < 0) : (ofPS S).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨j, hj⟩
  have : (j : ℤ) = i := by simpa using hj
  omega

/-- `Risch.GC.orderTop_ofPS`, universe-polymorphic (G5c milestone 3). -/
private lemma orderTop_ofPS' {Q : PowerSeries K} {o : ℕ} (hQ : Q.order = o) :
    (ofPS Q).orderTop = ((o : ℤ) : WithTop ℤ) := by
  obtain ⟨hc, hlt⟩ := PowerSeries.order_eq_nat.1 hQ
  have hne : ofPS Q ≠ 0 := by
    intro h; apply hc; rw [← coeff_ofPS_nat', h]; rfl
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_inj]
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [coeff_ofPS_nat']; exact hc)
  · by_contra hlt'
    have hc' : (ofPS Q).coeff (ofPS Q).order ≠ 0 := fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)
    rcases lt_or_ge (HahnSeries.order (ofPS Q)) 0 with hn | hn
    · exact hc' (coeff_ofPS_neg' Q hn)
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
      rw [hm, coeff_ofPS_nat'] at hc'
      exact hc' (hlt m (by omega))

lemma orderTop_pow' (Y : LaurentSeries K) (k : ℕ) :
    (Y ^ k).orderTop = k • Y.orderTop := by
  induction k with
  | zero => rw [pow_zero, zero_smul, ← HahnSeries.single_zero_one, HahnSeries.orderTop_single one_ne_zero]; rfl
  | succ k ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

/-- `F(s⁻ⁿ) = F*(s)·s^{−n·deg F}`, `F* = (reverse F)(sⁿ)`. -/
lemma invRH_reverse (n : ℕ) (F : K[X]) :
    invRH n F = ofPS (((F.reverse.comp (X ^ n) : K[X]) : PowerSeries K)) *
      HahnSeries.single (-((n * F.natDegree : ℕ) : ℤ)) 1 := by
  set ψ : K[X] →+* LaurentSeries K :=
    (HahnSeries.ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom
  have hψ : ofPS (((F.reverse.comp (X ^ n) : K[X]) : PowerSeries K)) = ψ (F.reverse.comp (X ^ n)) := rfl
  have hψC : ψ.comp Polynomial.C = HahnSeries.C := by
    ext r; simp [ψ, HahnSeries.ofPowerSeries_C]
  have hψX : ψ (X ^ n) = HahnSeries.single (n : ℤ) 1 := by
    simp only [ψ, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow,
      Polynomial.coe_X, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      mul_one]
  rw [hψ, comp, Polynomial.hom_eval₂, hψC, hψX]
  let _ : Invertible (HahnSeries.single (-(n : ℤ)) (1 : K)) :=
    ⟨HahnSeries.single (n : ℤ) 1, by rw [HahnSeries.single_mul_single]; simp,
      by rw [HahnSeries.single_mul_single]; simp⟩
  have h := Polynomial.eval₂_reverse_mul_pow HahnSeries.C (HahnSeries.single (-(n : ℤ)) (1 : K)) F
  rw [show (⅟(HahnSeries.single (-(n : ℤ)) (1 : K)) : LaurentSeries K) = HahnSeries.single (n : ℤ) 1 from rfl,
    HahnSeries.single_pow, one_pow] at h
  rw [invRH, coe_eval₂RingHom, ← h]
  congr 2
  rw [nsmul_eq_mul]; push_cast; ring

variable [IsAlgClosed K]

/-- **The degree of the norm** (`gcd(n, deg F) = 1`): the largest weight `n·deg bₖ + k·deg F`. -/
theorem natDegree_nrmK_eq (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (hF0 : F ≠ 0)
    (hgcd : Nat.gcd n F.natDegree = 1) (b : Fin n → K[X]) (k₀ : Fin n) (hk₀ : b k₀ ≠ 0)
    (hmax : ∀ k, b k ≠ 0 → n * (b k).natDegree + (k : ℕ) * F.natDegree ≤
      n * (b k₀).natDegree + (k₀ : ℕ) * F.natDegree) :
    nrmK n F b ≠ 0 ∧
      (nrmK n F b).natDegree = n * (b k₀).natDegree + (k₀ : ℕ) * F.natDegree := by
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  set d := F.natDegree
  set G := n * (b k₀).natDegree + (k₀ : ℕ) * d
  -- distinct weights
  have hginj : ∀ j k : Fin n, n * (b j).natDegree + (j : ℕ) * d = n * (b k).natDegree + (k : ℕ) * d →
      j = k := by
    intro j k hjk
    have hd : (n : ℤ) ∣ ((j : ℕ) - (k : ℕ) : ℤ) := by
      have h1 : (n : ℤ) ∣ (((j : ℕ) - (k : ℕ) : ℤ)) * d :=
        ⟨(b k).natDegree - (b j).natDegree, by
          have : ((n * (b j).natDegree + (j : ℕ) * d : ℕ) : ℤ) = ((n * (b k).natDegree + (k : ℕ) * d : ℕ) : ℤ) := by
            rw [hjk]
          push_cast at this; linear_combination this⟩
      exact (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hgcd)).dvd_of_dvd_mul_right h1
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  -- the branch at infinity
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq F.leadingCoeff hn1
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hc; exact leadingCoeff_ne_zero.2 hF0 hc.symm
  set Fs : PowerSeries K := ((F.reverse.comp (X ^ n) : K[X]) : PowerSeries K)
  have hFs0 : PowerSeries.constantCoeff Fs = c ^ n := by
    rw [hc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow (by omega),
      ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  obtain ⟨U, hU, hU0⟩ := exists_branch_n n Fs c hFs0 (Ne.isUnit (mul_ne_zero hn (pow_ne_zero _ hc0)))
  set Y : LaurentSeries K := ofPS U * HahnSeries.single (-(d : ℤ)) 1
  have hYn : Y ^ n = invRH n F := by
    have hidx : n • (-(d : ℤ)) = -((n * F.natDegree : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [mul_pow, ← map_pow, hU, HahnSeries.single_pow, one_pow, invRH_reverse, hidx]
  have hUord : U.order = 0 := by
    by_contra h0
    exact hc0 (hU0 ▸ PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 h0)
  have hYord : Y.orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, orderTop_ofPS' (o := 0) (by rw [hUord]; rfl),
      HahnSeries.orderTop_single one_ne_zero, ← WithTop.coe_add, Nat.cast_zero, zero_add]
  have hY0 : Y ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hYord; exact WithTop.top_ne_coe hYord
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  -- the norm is the product of the sheet sums
  have hprod : invRH n (nrmK n F b) =
      ∏ j : Fin n, ∑ k : Fin n, invRH n (b k) * (HahnSeries.C ζ ^ (j : ℕ) * Y) ^ (k : ℕ) := by
    rw [nrmK, mulMatK_eq, RingHom.map_det, map_mulMatG]
    refine det_mulMatG_eq_prod n _ _ _ (fun j => ?_) (fun i j h => ?_)
    · rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, ← map_pow, hζ.pow_eq_one, map_one,
        one_pow, one_mul, hYn]
    · have h' := mul_right_cancel₀ hY0 h
      rw [← map_pow, ← map_pow] at h'
      exact Fin.ext (hζ.pow_inj i.2 j.2 (HahnSeries.C_injective h'))
  -- each sheet sum has order `−G`
  have hCζ : ∀ j : ℕ, (HahnSeries.C ζ ^ j : LaurentSeries K).orderTop = 0 := fun j => by
    rw [← map_pow, HahnSeries.C_apply, HahnSeries.orderTop_single (pow_ne_zero _ hζ0)]; rfl
  have hterm : ∀ (j : ℕ) (k : Fin n), b k ≠ 0 →
      (invRH n (b k) * (HahnSeries.C ζ ^ j * Y) ^ (k : ℕ)).orderTop =
        ((-((n * (b k).natDegree + (k : ℕ) * d : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    intro j k hk
    rw [HahnSeries.orderTop_mul, orderTop_pow', HahnSeries.orderTop_mul, hCζ, hYord,
      orderTop_invRH n hn1 _ hk, zero_add]
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
    congr 1; rw [nsmul_eq_mul]; push_cast; ring
  have hsheet : ∀ j : ℕ, (∑ k : Fin n, invRH n (b k) * (HahnSeries.C ζ ^ j * Y) ^ (k : ℕ)).orderTop =
      ((-(G : ℤ) : ℤ) : WithTop ℤ) := by
    intro j
    rw [orderTop_sum_unique _ _ (Finset.mem_univ k₀), hterm j k₀ hk₀]
    · intro k _ hk
      by_cases hbk : b k = 0
      · rw [hterm j k₀ hk₀, hbk, map_zero, zero_mul, HahnSeries.orderTop_zero]
        exact WithTop.coe_lt_top _
      · rw [hterm j k₀ hk₀, hterm j k hbk, WithTop.coe_lt_coe]
        have h1 := hmax k hbk
        have h2 : n * (b k).natDegree + (k : ℕ) * d ≠ n * (b k₀).natDegree + (k₀ : ℕ) * d :=
          fun h => hk (hginj _ _ h)
        have : n * (b k).natDegree + (k : ℕ) * d < G := lt_of_le_of_ne h1 h2
        push_cast; omega
  have hNord : (invRH n (nrmK n F b)).orderTop = ((-((n * G : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hprod]
    have : ∀ s : Finset (Fin n), (∏ j ∈ s, ∑ k : Fin n, invRH n (b k) *
        (HahnSeries.C ζ ^ (j : ℕ) * Y) ^ (k : ℕ)).orderTop = ((-((s.card * G : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, ← HahnSeries.single_zero_one, HahnSeries.orderTop_single one_ne_zero]; simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, HahnSeries.orderTop_mul, hsheet, ih, ← WithTop.coe_add,
          Finset.card_insert_of_notMem ha]
        congr 1; push_cast; ring
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hN0 : nrmK n F b ≠ 0 := by
    intro h0; rw [h0, map_zero, HahnSeries.orderTop_zero] at hNord; exact WithTop.top_ne_coe hNord
  refine ⟨hN0, ?_⟩
  rw [orderTop_invRH n hn1 _ hN0, WithTop.coe_inj, neg_inj, Nat.cast_inj] at hNord
  exact Nat.eq_of_mul_eq_mul_left hn1 hNord

end Alg

end Risch.G5
