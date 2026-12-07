import Risch.AlgC.M3.RiemInf3

/-!
# ADR 0060 stage S5a: the converse of `ordK3_inr_ge_of_pieces` (§11q)

**Cyclic-specific.** On the branch at `.inr u` a `b` of weights `≤ M` splits as `Σ_{r<e} Yʳ·X^{A_r}·G_r(sᵉ)`
(`evalBr_split`). The `r`-th term has order `−(β·r + e·A_r) + e·ord G_r ≡ −β·r (mod e)`, and these residues
are distinct for `r < e` since `gcd(e, β) = 1`. So the orders of the nonzero terms are pairwise distinct, the
order of the sum is the least of them (`le_orderTop_of_sum_distinct`), and `ord_{.inr u} b ≥ c − M` forces
every piece to auxiliary order `≥ costK e β M c r = ⌈(c − ρ_r)/e⌉` (`pieces_of_ordK3_inr_ge`). With
`ordK3_inr_ge_of_pieces` this makes the conditions at infinity of `InfCond3` exact.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial Risch.G5

section Distinct

variable {L : Type*} [Field L]

/-- **The order of a sum of series with pairwise distinct orders** bounds each summand: if the nonzero
summands have pairwise distinct orders and `v ≤ ord (Σ Tⱼ)`, then `v ≤ ord Tᵢ` for every `i`. -/
lemma le_orderTop_of_sum_distinct {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → LaurentSeries L)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (T i).orderTop ≠ ⊤ → (T i).orderTop ≠ (T j).orderTop)
    (v : WithTop ℤ) (hv : v ≤ (∑ j ∈ s, T j).orderTop) : ∀ i ∈ s, v ≤ (T i).orderTop := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, hlt⟩ := hcon
  obtain ⟨i0, hi0, hmin⟩ := s.exists_min_image (fun j => (T j).orderTop) ⟨i, hi⟩
  have h0lt : (T i0).orderTop < v := lt_of_le_of_lt (hmin i hi) hlt
  have hne : (T i0).orderTop ≠ ⊤ := ne_top_of_lt h0lt
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne
  have hcoeff : (∑ j ∈ s, T j).coeff a = (T i0).coeff a := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single i0]
    · intro j hj hji
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [ha]
      exact lt_of_le_of_ne (hmin j hj) (hd i0 hi0 j hj (Ne.symm hji) hne)
    · intro h; exact absurd hi0 h
  have hle : (∑ j ∈ s, T j).orderTop ≤ a :=
    HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hcoeff]; exact HahnSeries.coeff_orderTop_ne ha.symm)
  have : (a : WithTop ℤ) < v := ha ▸ h0lt
  exact absurd (lt_of_le_of_lt (hv.trans hle) this) (lt_irrefl _)

end Distinct

section Conv

variable {L : Type*} [Field L]

/-- `gcd(n/g, d/g) = 1` for `g = gcd(n, d)`, `n ≠ 0`. -/
lemma coprime_e_beta (n d : ℕ) (hn : n ≠ 0) :
    Nat.Coprime (n / Nat.gcd n d) (d / Nat.gcd n d) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn))

/-- Distinct residues: for `r₁ ≠ r₂ < e` with `gcd(e, β) = 1`, `β·r₁ + e·x ≠ β·r₂ + e·y`. -/
lemma resid_ne {e β : ℕ} (hcop : Nat.Coprime e β) {r₁ r₂ : ℕ} (h₁ : r₁ < e) (h₂ : r₂ < e) (hne : r₁ ≠ r₂)
    (x y : ℤ) : (β : ℤ) * r₁ + e * x ≠ β * r₂ + e * y := by
  intro h
  have hdvd : (e : ℤ) ∣ (β : ℤ) * ((r₁ : ℤ) - r₂) := ⟨y - x, by linarith⟩
  have hcop' : IsCoprime (e : ℤ) (β : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hd := hcop'.dvd_of_dvd_mul_left hdvd
  have hlt : |(r₁ : ℤ) - r₂| < e := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  omega

/-- **The converse of `ordK3_inr_ge_of_pieces`** (cyclic-specific). If `b` has weights `≤ M` and
`ord_{.inr u} b ≥ c − M`, then each piece has auxiliary order `≥ costK e β M c r` at `(0, u)`. -/
theorem pieces_of_ordK3_inr_ge [IsAlgClosed L] (n : ℕ) (hn : (n : L) ≠ 0) (F : L[X]) (hF0 : F ≠ 0)
    (b : Fin n → L[X]) (M c : ℕ)
    (hw : ∀ k : Fin n, b k ≠ 0 → (n / Nat.gcd n F.natDegree) * (b k).natDegree +
      (F.natDegree / Nat.gcd n F.natDegree) * (k : ℕ) ≤ M)
    (u : L) (hu : (infDatumK1 n F).R.IsRoot u)
    (hord : ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤ ordK3 n F b (.inr u)) :
    ∀ r : Fin (n / Nat.gcd n F.natDegree),
      ((costK (n / Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M c r : ℤ) : WithTop ℤ) ≤
        Risch.G5.ordK (Nat.gcd n F.natDegree) F.reverse
          (pieceK n (n / Nat.gcd n F.natDegree) (Nat.gcd n F.natDegree) (F.natDegree / Nat.gcd n F.natDegree) M b r)
          (some (0, u)) := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  set g := Nat.gcd n F.natDegree with hgdef
  set e := n / g with hedef
  set β := F.natDegree / g with hβdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have heg : e * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heg; exact hn0 heg.symm
  have hcop : Nat.Coprime e β := coprime_e_beta n F.natDegree hn0
  obtain ⟨-, -, -, hpt⟩ := infDatumK1_spec n F hn hF0
  obtain ⟨hcur, -, hz, hzv, -⟩ := hpt u hu
  obtain ⟨hUn, hU0, hu0⟩ := brInfK_spec n F hn hF0 u hu
  set U := brInfK n F u with hUdef
  have hUc : PowerSeries.constantCoeff U ≠ 0 := by
    intro h0; rw [h0, zero_pow he0.ne'] at hU0; exact hu0 hU0.symm
  set X : LaurentSeries L := HahnSeries.single (-(e : ℤ)) 1 with hXdef
  set Y : LaurentSeries L := HahnSeries.single (-(β : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ L U with hYdef
  have hbr : (infDatumK1 n F).br u = (X, Y) := rfl
  rw [hbr] at hcur hz hzv
  simp only [infDatumK1, zExpK1] at hz hzv
  obtain ⟨-, hwe⟩ := w_eq_ee n F hF0 hn hg he0 Y hcur u hz hzv
  set W := Risch.G5.brK g F.reverse 0 u with hWdef
  have hX0 : X ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hYe : Y ^ e = (Y ^ e * (X ^ β)⁻¹) * X ^ β := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hX0), mul_one]
  rw [hwe] at hYe
  change ((((c : ℤ) - M) : ℤ) : WithTop ℤ) ≤ (evalBr b (X, Y)).orderTop at hord
  rw [evalBr_split n e g β M heg he0 b hw Y _ hYe W rfl] at hord
  -- the `r`-th auxiliary series and its term
  let G : Fin e → PowerSeries L := fun r =>
    ∑ m : Fin g, ((pieceK n e g β M b r m : L[X]) : PowerSeries L) * W ^ (m : ℕ)
  have hK : ∀ r : Fin e, Risch.G5.ordK g F.reverse (pieceK n e g β M b r) (some (0, u)) =
      (HahnSeries.ofPowerSeries ℤ L (G r)).orderTop := by
    intro r
    rw [orderTop_ofPS_ofENat', Risch.G5.ordK, if_pos hu0]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Risch.G5.shiftK, hWdef]
  have hYr : ∀ r : Fin e, Y ^ (r : ℕ) * X ^ ((M - β * r) / e) =
      HahnSeries.single (-((β * r + e * ((M - β * r) / e) : ℕ) : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ L (U ^ (r : ℕ)) := by
    intro r
    rw [hYdef, hXdef, mul_pow, single_pow_one, single_pow_one, map_pow]
    have : (HahnSeries.single ((r : ℕ) * -(β : ℤ)) (1 : L) : LaurentSeries L) *
        HahnSeries.single (((M - β * r) / e : ℕ) * -(e : ℤ)) 1 =
        HahnSeries.single (-((β * r + e * ((M - β * r) / e) : ℕ) : ℤ)) 1 := by
      rw [HahnSeries.single_mul_single, one_mul]; congr 1; push_cast; ring_nf
    rw [← this]; ring
  -- the order of the `r`-th term
  have hT : ∀ r : Fin e, (Y ^ (r : ℕ) * X ^ ((M - β * r) / e) *
      ee e he0 (HahnSeries.ofPowerSeries ℤ L (G r))).orderTop =
      WithTop.map (fun a : ℤ => -((β * r + e * ((M - β * r) / e) : ℕ) : ℤ) + e * a)
        (HahnSeries.ofPowerSeries ℤ L (G r)).orderTop := by
    intro r
    rw [hYr, HahnSeries.orderTop_mul, orderTop_single_mul_ofPS _ (by rw [map_pow]; exact pow_ne_zero _ hUc),
      orderTop_ee]
    induction (HahnSeries.ofPowerSeries ℤ L (G r)).orderTop using WithTop.recTopCoe with
    | top => rfl
    | coe a => rfl
  have hall := le_orderTop_of_sum_distinct Finset.univ
    (fun r : Fin e => Y ^ (r : ℕ) * X ^ ((M - β * r) / e) * ee e he0 (HahnSeries.ofPowerSeries ℤ L (G r)))
    (by
      intro i _ j _ hij hfin
      rw [hT i] at hfin ⊢
      rw [hT j]
      induction hA : (HahnSeries.ofPowerSeries ℤ L (G i)).orderTop using WithTop.recTopCoe with
      | top => rw [hA] at hfin; exact absurd rfl hfin
      | coe a =>
        induction hB : (HahnSeries.ofPowerSeries ℤ L (G j)).orderTop using WithTop.recTopCoe with
        | top => simp only [WithTop.map_coe, WithTop.map_top]; exact WithTop.coe_ne_top
        | coe b' =>
          simp only [WithTop.map_coe, ne_eq, WithTop.coe_inj]
          intro h
          have hij' : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h')
          apply resid_ne hcop i.2 j.2 hij' (((M - β * i) / e : ℕ) - a) (((M - β * j) / e : ℕ) - b')
          push_cast at h ⊢
          linarith)
    _ hord
  intro r
  have hr := hall r (Finset.mem_univ r)
  rw [hT r] at hr
  rw [hK r]
  induction hA : (HahnSeries.ofPowerSeries ℤ L (G r)).orderTop using WithTop.recTopCoe with
  | top => exact le_top
  | coe a =>
    rw [hA, WithTop.map_coe, WithTop.coe_le_coe] at hr
    rw [WithTop.coe_le_coe]
    by_cases hβr : β * (r : ℕ) ≤ M
    · have hrho := rhoK_eq he0 β M r hβr
      have hrho' : ((M : ℤ) - β * r) = e * ((M - β * r) / e : ℕ) + rhoK e β M r := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hrho
        simp only [Nat.cast_sub hβr, Nat.cast_add, Nat.cast_mul] at this
        linarith
      -- `e·a ≥ c − ρ_r`, so `a ≥ ⌈(c − ρ_r)/e⌉ = costK`
      have hea : (c : ℤ) - rhoK e β M r ≤ e * a := by
        generalize ((M - β * r) / e : ℕ) = A at hr hrho'
        simp only [Nat.cast_add, Nat.cast_mul] at hr
        linarith
      have hlt := rhoK_lt he0 β M r
      have he' : (0 : ℤ) < e := by exact_mod_cast he0
      unfold costK
      have h1 : ((c + e - 1 - rhoK e β M r) / e : ℕ) * e ≤ c + e - 1 - rhoK e β M r := Nat.div_mul_le_self _ _
      by_contra hcon
      push Not at hcon
      -- `a < costK` gives `e·a ≤ e·(costK − 1) < c − ρ`
      have hk : (a + 1 : ℤ) ≤ ((c + e - 1 - rhoK e β M r) / e : ℕ) := by omega
      have h2 : (e : ℤ) * (a + 1) ≤ ((c + e - 1 - rhoK e β M r : ℕ) : ℤ) := by
        calc (e : ℤ) * (a + 1) ≤ e * (((c + e - 1 - rhoK e β M r) / e : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_left hk he'.le
          _ = (((c + e - 1 - rhoK e β M r) / e * e : ℕ) : ℤ) := by push_cast; ring
          _ ≤ _ := by exact_mod_cast h1
      have h3 : ((c + e - 1 - rhoK e β M r : ℕ) : ℤ) ≤ c + e - 1 - rhoK e β M r := by omega
      linarith
    · -- `G r = 0`: no `b_{r+em}` survives the weight bound
      exfalso
      have hG0 : G r = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [pieceK]
        split_ifs with h
        · have hb : b ⟨r + e * m, h⟩ = 0 := by
            by_contra hb
            have := hw _ hb
            simp only at this
            have : β * (r : ℕ) ≤ β * ((r : ℕ) + e * m) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            omega
          rw [hb, reflect_zero, Polynomial.coe_zero, zero_mul]
        · rw [Polynomial.coe_zero, zero_mul]
      rw [hG0, map_zero, HahnSeries.orderTop_zero] at hA
      exact WithTop.top_ne_coe hA

end Conv

end Risch.AlgC.M3
