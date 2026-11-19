import Risch.G5.RiemAux
import Risch.G5.RedMul
import Risch.G5.RedNormNe
import Risch.G5.SheetSep

/-!
# G5c milestone 4 (C4a′, ADR 0038 amendment F, review L-2): regular at every affine point ⇒ polynomial

On `yⁿ = F` over an algebraically closed field `K` with `n ≠ 0` in `K` and `F` squarefree: if
`Σ bₖ yᵏ` has order `≥ ordK q` at every affine point of the curve, then `q ∣ bₖ` for every `k`
(`dvd_of_ordK_ge`). This is the converse of milestone 3's `ordK_nonbranch_ge`, `ordK_branch_ge`.
* `dvd_of_ordK_nonbranch`: at `ξ` with `F(ξ) ≠ 0`, order `≥ e` on all `n` sheets `(ξ, ζʳη)` gives
  `(x − ξ)ᵉ ∣ bₖ` (`brK_eq` on each sheet, then `sheets_sep`, the Vandermonde system in `ζʳ`).
* `dvd_of_ordK_branch`: at a simple root `ξ` of `F`, order `≥ m` at `(ξ, 0)` gives
  `(x − ξ)^⌈(m − k)/n⌉ ∣ bₖ` (the min formula's `≤` half, so with `ordK_branch_ge` an equality).
  Induction on `m`: `ordK > 0` gives `b₀(ξ) = 0` (`ordK_pos_iff`); with `F = (x − ξ)·G`,
  `G·b = y·b″` for the rotation `b″ = (G·b₁, …, G·b_{n−1}, b₀/(x − ξ))`, and `ordK y = 1`.
-/

namespace Risch.G5

open Polynomial

section Field

variable {K : Type*} [Field K]

/-- The basis vector `yᵃ` (`a < n`). -/
noncomputable def eK (n a : ℕ) : Fin n → K[X] := fun k => if (k : ℕ) = a then 1 else 0

lemma sumCX_eK (n a : ℕ) (ha : a < n) : sumCX (eK (K := K) n a) = (X : (K[X])[X]) ^ a := by
  rw [sumCX, Finset.sum_eq_single ⟨a, ha⟩]
  · simp [eK]
  · intro k _ hk
    have : (k : ℕ) ≠ a := fun h => hk (Fin.ext h)
    simp [eK, this]
  · simp

/-- The componentwise product `G·b`. -/
noncomputable def smulK {n : ℕ} (G : K[X]) (b : Fin n → K[X]) : Fin n → K[X] := fun k => G * b k

lemma sumCX_smulK {n : ℕ} (G : K[X]) (b : Fin n → K[X]) :
    sumCX (smulK G b) = Polynomial.C G * sumCX b := by
  simp only [sumCX, smulK, Finset.mul_sum, map_mul, mul_assoc]

lemma sumCX_cstK (n : ℕ) (hn : 0 < n) (q : K[X]) : sumCX (cstK n q) = Polynomial.C q := by
  rw [sumCX, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [cstK]
  · intro k _ hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [cstK, this]
  · simp

lemma isProdRep_cstK (n : ℕ) (hn : 0 < n) (F G : K[X]) (b : Fin n → K[X]) :
    IsProdRep n F (cstK n G) b (smulK G b) := by
  rw [IsProdRep, sumCX_cstK n hn, sumCX_smulK, sub_self]; exact dvd_zero _

lemma isProdRep_eK (n : ℕ) (F : K[X]) (a c : ℕ) (hac : a + c < n) :
    IsProdRep n F (eK n a) (eK n c) (eK n (a + c)) := by
  rw [IsProdRep, sumCX_eK n a (by omega), sumCX_eK n c (by omega), sumCX_eK n _ hac, ← pow_add,
    sub_self]
  exact dvd_zero _

lemma isProdRep_eK_top (n : ℕ) (hn : 2 ≤ n) (F : K[X]) :
    IsProdRep n F (eK n 1) (eK n (n - 1)) (cstK n F) := by
  rw [IsProdRep, sumCX_eK n 1 (by omega), sumCX_eK n _ (by omega), sumCX_cstK n (by omega),
    pow_one, ← pow_succ', show n - 1 + 1 = n by omega]

/-- The rotation: `b″ = (G·b₁, …, G·b_{n−1}, c₀)`. -/
noncomputable def rotK {n : ℕ} (G c₀ : K[X]) (b : Fin n → K[X]) : Fin n → K[X] := fun k =>
  if h : (k : ℕ) + 1 < n then G * b ⟨k + 1, h⟩ else c₀

/-- `y·b″ = G·b` when `G·b₀ = F·c₀`. -/
lemma isProdRep_rotK (n : ℕ) (hn : 2 ≤ n) (F G c₀ : K[X]) (b : Fin n → K[X])
    (h0 : G * b ⟨0, by omega⟩ = F * c₀) :
    IsProdRep n F (eK n 1) (rotK G c₀ b) (smulK G b) := by
  rw [IsProdRep, sumCX_eK n 1 (by omega), sumCX_smulK]
  refine ⟨Polynomial.C c₀, ?_⟩
  -- split both sums at the last index / the first index
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sumCX, sumCX, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : rotK G c₀ b (Fin.last m) = c₀ := by simp [rotK]
  have hcs : ∀ i : Fin m, rotK G c₀ b (Fin.castSucc i) = G * b i.succ := by
    intro i
    simp only [rotK, Fin.val_castSucc, show (i : ℕ) + 1 < m + 1 by omega, dite_true]
    rfl
  simp only [hlast, hcs, Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero, pow_zero,
    mul_one, map_mul]
  have hb0 : (b 0 : K[X]) = b ⟨0, by omega⟩ := rfl
  have hC : Polynomial.C G * Polynomial.C (b 0) = Polynomial.C F * Polynomial.C c₀ := by
    rw [← map_mul, ← map_mul, hb0, h0]
  have hs : (X : (K[X])[X]) * ∑ i : Fin m, Polynomial.C G * Polynomial.C (b i.succ) * X ^ (i : ℕ) =
      Polynomial.C G * ∑ i : Fin m, Polynomial.C (b i.succ) * X ^ ((i : ℕ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [pow_one]
  linear_combination hs - hC

end Field

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- `y` has order `1` at a branch point `(ξ, 0)` with `ξ` a simple root of `F`. -/
lemma ordK_eK_one (n : ℕ) (hn : (n : K) ≠ 0) (hn2 : 2 ≤ n) (F : K[X]) (hF : F ≠ 0) (ξ : K)
    (ha : X - Polynomial.C ξ ∣ F) (ha2 : ¬ (X - Polynomial.C ξ) ^ 2 ∣ F) :
    ordK n F (eK n 1) (some (ξ, 0)) = 1 := by
  have hP : onCurveK n F (some (ξ, (0 : K))) := by
    simp only [onCurveK, zero_pow (by omega : n ≠ 0)]
    exact ((dvd_iff_isRoot.1 ha)).symm
  -- `ordK yᵃ = a·ordK y` for `a < n`
  have hpow : ∀ a, a < n → ordK n F (eK n a) (some (ξ, 0)) = a • ordK n F (eK n 1) (some (ξ, 0)) := by
    intro a ha'
    induction a with
    | zero =>
      have : eK (K := K) n 0 = cstK n 1 := by funext k; simp [eK, cstK]
      rw [this, ordK_cstK_aff n (by omega) F 1 one_ne_zero, zero_smul]
      simp [oqZ]
    | succ a ih =>
      rw [ordK_mul n hn F hF (eK n 1) (eK n a) (eK n (a + 1))
        (by rw [add_comm]; exact isProdRep_eK n F 1 a (by omega)) _ hP, ih (by omega), succ_nsmul,
        add_comm]
  have htop := ordK_mul n hn F hF _ _ _ (isProdRep_eK_top n hn2 F) _ hP
  rw [hpow (n - 1) (by omega), ordK_cstK_aff n (by omega) F F hF] at htop
  have hmult : F.rootMultiplicity ξ = 1 := by
    have h1 : 1 ≤ F.rootMultiplicity ξ := (le_rootMultiplicity_iff hF).2 (by rw [pow_one]; exact ha)
    have h2 : ¬ 2 ≤ F.rootMultiplicity ξ := fun h => ha2 ((le_rootMultiplicity_iff hF).1 h)
    omega
  simp only [oqZ, ite_true, hmult, mul_one] at htop
  rw [← succ_nsmul', show n - 1 + 1 = n by omega] at htop
  -- `n • o = n` in `WithTop ℤ`
  generalize ho : ordK n F (eK n 1) (some (ξ, 0)) = o at htop ⊢
  induction o using WithTop.recTopCoe with
  | top =>
    exfalso
    have : n • (⊤ : WithTop ℤ) = ⊤ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [succ_nsmul, WithTop.add_top]
    rw [this] at htop
    exact WithTop.natCast_ne_top n htop
  | coe z =>
    have h' : (((n : ℕ) : ℤ) * z : ℤ) = ((n : ℕ) : ℤ) := by
      have : ((n • z : ℤ) : WithTop ℤ) = (((n : ℕ) : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_nsmul, ← htop]
      rw [← nsmul_eq_mul]; exact_mod_cast this
    have hn0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have : z = 1 := mul_left_cancel₀ hn0 (by rw [h', mul_one])
    rw [this]; rfl


/-- `ofENat o ≥ e` gives `o ≥ e`. -/
lemma le_of_ofENat_ge (e : ℕ) (o : ℕ∞) (h : ((e : ℤ) : WithTop ℤ) ≤ ofENat o) : (e : ℕ∞) ≤ o := by
  induction o using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    have : ((e : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ) := h
    exact ENat.natCast_le_natCast.2 (by exact_mod_cast WithTop.coe_le_coe.1 this)

/-- **Order ⇒ divisibility at a branch point** (the min formula's `≤` half): at a simple root `ξ`
of `F`, order `≥ m` at `(ξ, 0)` gives `(x − ξ)^⌈(m − k)/n⌉ ∣ bₖ`. -/
theorem dvd_of_ordK_branch (n : ℕ) (hn : (n : K) ≠ 0) (hn2 : 2 ≤ n) (F : K[X]) (hF : F ≠ 0) (ξ : K)
    (ha : X - Polynomial.C ξ ∣ F) (ha2 : ¬ (X - Polynomial.C ξ) ^ 2 ∣ F) :
    ∀ (m : ℕ) (b : Fin n → K[X]), ((m : ℤ) : WithTop ℤ) ≤ ordK n F b (some (ξ, 0)) →
      ∀ k : Fin n, (X - Polynomial.C ξ) ^ ((m + n - 1 - k) / n) ∣ b k := by
  have hP : onCurveK n F (some (ξ, (0 : K))) := by
    simp only [onCurveK, zero_pow (by omega : n ≠ 0)]
    exact ((dvd_iff_isRoot.1 ha)).symm
  obtain ⟨G, hG⟩ := ha
  have hGξ : ¬ (X - Polynomial.C ξ) ∣ G := fun h => ha2 (by
    obtain ⟨H, hH⟩ := h; exact ⟨H, by rw [hG, hH]; ring⟩)
  have hcop : IsCoprime (X - Polynomial.C ξ) G :=
    (Polynomial.irreducible_X_sub_C ξ).coprime_iff_not_dvd.2 hGξ
  have hG0 : G.rootMultiplicity ξ = 0 :=
    rootMultiplicity_eq_zero fun h => hGξ (dvd_iff_isRoot.2 h)
  have hGne : G ≠ 0 := by rintro rfl; exact hF (by rw [hG, mul_zero])
  intro m
  induction m with
  | zero =>
    intro b _ k
    rw [show (0 + n - 1 - (k : ℕ)) / n = 0 from Nat.div_eq_of_lt (by omega), pow_zero]
    exact one_dvd _
  | succ m ih =>
    intro b hb k
    by_cases hb0 : b = 0
    · rw [hb0]; exact dvd_zero _
    have hN := nrmK_ne_zero n (by omega) F ξ ⟨G, hG⟩ ha2 b hb0
    have hpos : 0 < ordK n F b (some (ξ, 0)) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos m) hb
    have hev := (ordK_pos_iff n hn F b hN ξ 0 (by simpa [onCurveK] using hP)).1 hpos
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      rw [zero_pow this, mul_zero]) (by simp)] at hev
    simp only [pow_zero, mul_one] at hev
    obtain ⟨c₀, hc₀⟩ := dvd_iff_isRoot.2 hev
    have hprod := isProdRep_rotK n hn2 F G c₀ b (by rw [hc₀, hG]; ring)
    have h1 := ordK_mul n hn F hF _ _ _ hprod _ hP
    have h2 := ordK_mul n hn F hF _ _ _ (isProdRep_cstK n (by omega) F G b) _ hP
    rw [ordK_cstK_aff n (by omega) F G hGne, ordK_eK_one n hn hn2 F hF ξ ⟨G, hG⟩ ha2] at *
    simp only [oqZ, ite_true, hG0, mul_zero, Nat.cast_zero, WithTop.coe_zero, zero_add] at h2
    rw [h2] at h1
    have hm : ((m : ℤ) : WithTop ℤ) ≤ ordK n F (rotK G c₀ b) (some (ξ, 0)) := by
      rw [h1] at hb
      generalize ordK n F (rotK G c₀ b) (some (ξ, 0)) = o at hb ⊢
      induction o using WithTop.recTopCoe with
      | top => exact le_top
      | coe z =>
        have : ((m + 1 : ℕ) : ℤ) ≤ 1 + z := by exact_mod_cast hb
        exact_mod_cast (show (m : ℤ) ≤ z by push_cast at this; omega)
    have hih := ih _ hm
    by_cases hk : (k : ℕ) = 0
    · -- index `0`: `b₀ = (x − ξ)·c₀`, `c₀ = b″_{n−1}`
      have hl := hih ⟨n - 1, by omega⟩
      simp only [rotK, show ¬ (n - 1 + 1 < n) by omega, dite_false] at hl
      have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [hk', show ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 from rfl, hc₀,
        show (m + 1 + n - 1 - 0) / n = (m + n - 1 - (n - 1)) / n + 1 by
          rw [show m + n - 1 - (n - 1) = m by omega, show m + 1 + n - 1 - 0 = m + n by omega,
            Nat.add_div_right _ (by omega)],
        pow_succ']
      exact mul_dvd_mul_left _ hl
    · -- index `j + 1`: `b″_j = G·b_{j+1}`
      have hl := hih ⟨k - 1, by omega⟩
      simp only [rotK, show (k : ℕ) - 1 + 1 < n by omega, dite_true] at hl
      have hk' : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
      rw [hk'] at hl
      rw [show m + 1 + n - 1 - (k : ℕ) = m + n - 1 - ((k : ℕ) - 1) by omega]
      exact (hcop.pow_left).dvd_of_dvd_mul_left hl

omit [IsAlgClosed K] in
/-- **Order ⇒ divisibility at a non-branch point**: order `≥ e` on every sheet `(ξ, ζʳη)` gives
`(x − ξ)ᵉ ∣ bₖ`. -/
theorem dvd_of_ordK_nonbranch (n : ℕ) (hn : (n : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0)
    (hP : η ^ n = F.eval ξ) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (b : Fin n → K[X]) (e : ℕ)
    (h : ∀ r < n, ((e : ℤ) : WithTop ℤ) ≤ ordK n F b (some (ξ, ζ ^ r * η))) :
    ∀ k : Fin n, (X - Polynomial.C ξ) ^ e ∣ b k := by
  have hn0 : n ≠ 0 := fun h0 => hn (by simp [h0])
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  obtain ⟨hY, hY0⟩ := brK_spec' n hn F ξ η hη hP
  set Y := brK n F ξ η
  have hbr : ∀ r, brK n F ξ (ζ ^ r * η) = PowerSeries.C (ζ ^ r) * Y := by
    intro r
    refine brK_eq n hn F ξ _ (mul_ne_zero (pow_ne_zero _ hζ0) hη) _ ?_ ?_
    · rw [mul_pow, ← map_pow, ← pow_mul, mul_comm r n, pow_mul, hζ.pow_eq_one, one_pow, map_one,
        one_mul, hY]
    · rw [map_mul, PowerSeries.constantCoeff_C, hY0]
  have hsep := sheets_sep (⊥ : Ideal K) (Ne.isUnit hn) hζ (fun j => shiftK (b j) ξ * Y ^ (j : ℕ)) e
    (fun r hr i hi => by
      have hr' := h r hr
      have hne : ζ ^ r * η ≠ 0 := mul_ne_zero (pow_ne_zero _ hζ0) hη
      simp only [ordK, ne_eq, hne, not_false_eq_true, ite_true, hbr r] at hr'
      have hle := le_of_ofENat_ge e _ hr'
      have := PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) hle)
      rw [Ideal.mem_bot, ← this]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow, ← pow_mul]; ring)
  intro k
  by_cases hbk : b k = 0
  · rw [hbk]; exact dvd_zero _
  have hYk : (Y ^ (k : ℕ)).order = 0 := by
    by_contra hne
    exact pow_ne_zero (k : ℕ) hη (by
      rw [← hY0, ← map_pow]; exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne)
  have hord : (e : ℕ∞) ≤ (shiftK (b k) ξ * Y ^ (k : ℕ)).order :=
    PowerSeries.nat_le_order _ _ fun i hi => by simpa using hsep k i hi
  rw [PowerSeries.order_mul, hYk, add_zero, order_shiftK _ hbk] at hord
  exact (le_rootMultiplicity_iff hbk).1 (by exact_mod_cast hord)


/-- **C4a′ (review L-2): regular at every affine point ⇒ polynomial.** On `yⁿ = F` (`F`
squarefree, `n ≥ 2`, `n ≠ 0` in `K`): if `ordK b ≥ ordK q` at every affine point of the curve,
then `q ∣ bₖ` for every `k`. -/
theorem dvd_of_ordK_ge (n : ℕ) (hn : (n : K) ≠ 0) (hn2 : 2 ≤ n) (F : K[X]) (hF : F ≠ 0)
    (hsq : Squarefree F) (b : Fin n → K[X]) (q : K[X]) (hq : q ≠ 0)
    (h : ∀ ξ η : K, η ^ n = F.eval ξ →
      ordK n F (cstK n q) (some (ξ, η)) ≤ ordK n F b (some (ξ, η))) :
    ∀ k : Fin n, q ∣ b k := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero (n : K) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  -- each root `c` of `q`, with its multiplicity
  have hroot : ∀ k : Fin n, ∀ c : K, (X - Polynomial.C c) ^ q.rootMultiplicity c ∣ b k := by
    intro k c
    set e := q.rootMultiplicity c
    by_cases hFc : F.eval c = 0
    · -- a branch point: `ξ = c` is a simple root of `F`
      have ha : X - Polynomial.C c ∣ F := dvd_iff_isRoot.2 hFc
      have ha2 : ¬ (X - Polynomial.C c) ^ 2 ∣ F := by
        rw [sq]; intro hd
        exact (Polynomial.irreducible_X_sub_C c).not_isUnit (hsq _ hd)
      have hh := h c 0 (by rw [zero_pow hn0, hFc])
      rw [ordK_cstK_aff n (by omega) F q hq] at hh
      simp only [oqZ, ite_true] at hh
      have := dvd_of_ordK_branch n hn hn2 F hF c ha ha2 (n * e) b (by exact_mod_cast hh) k
      rwa [show (n * e + n - 1 - (k : ℕ)) / n = e by
        rw [show n * e + n - 1 - (k : ℕ) = (n - 1 - k) + e * n by
          have := k.2; rw [mul_comm]; omega, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega), zero_add]] at this
    · obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval c) (by omega : 0 < n)
      have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hη; exact hFc hη.symm
      refine dvd_of_ordK_nonbranch n hn F c η hη0 hη ζ hζ b e (fun r _ => ?_) k
      have hne : ζ ^ r * η ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) hη0
      have hh := h c (ζ ^ r * η) (by
        rw [mul_pow, ← pow_mul, mul_comm r n, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hη])
      rw [ordK_cstK_aff n (by omega) F q hq] at hh
      simpa only [oqZ, hne, ite_false] using hh
  intro k
  by_cases hbk : b k = 0
  · rw [hbk]; exact dvd_zero _
  -- `q = lc·∏ (x − c)` over its roots, and its roots (with multiplicity) are roots of `bₖ`
  have hle : q.roots ≤ (b k).roots := by
    rw [Multiset.le_iff_count]
    intro c
    rw [count_roots, count_roots]
    exact (le_rootMultiplicity_iff hbk).2 (hroot k c)
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := K) (p := q))
  rw [← hsplit, IsUnit.mul_left_dvd
    (Polynomial.isUnit_C.2 (Polynomial.leadingCoeff_ne_zero.2 hq).isUnit)]
  exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans
    (Polynomial.prod_multiset_X_sub_C_dvd _)

end AlgClosed

end Risch.G5
