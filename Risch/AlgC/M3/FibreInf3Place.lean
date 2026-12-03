import Risch.AlgC.M3.FibreInf3Arith
import Risch.AlgC.M1.FibreProof

/-!
# ADR 0060 stage S2: a place at infinity of K1 passes `checkPlace` (towards M3-S10)

**Cyclic-specific.** The witness `infW3 D μ B rg` of `FibreInf3` (`t = c·sᵉ`, `w = s^{r'}·S(s)`) is
checked as milestone 1's place at infinity (`checkFibre_fibreInfOf`) and the ramified finite place
(`checkPlace_ramWN`) are, over the residue field `ℚ[z]/(μ)`:
* `infW3_series`: the series `S` with `Sⁿ = G`, `U(c sᵉ) = s^{er}·G` (`aeval_U_split`), and the
  witness's `y`-coefficients those of `s^{r'}·S`;
* `infW3_num_mult`: the numerator series of an element supported on the basis elements of index
  `k·e` (`uᵏ`, `u = wᵉ/t^{r'}`) is `den·Σ fₖ·Uᵏ`, `U = Sᵉ/c^{r'}`, `U(0) = B`;
* `checkPlace_infW3`: the place check.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {μ : PQ}

/-- `U(γ·sᵉ) = s^{e·r}·G` with `G(0) = U_r·γʳ`, when `U`'s coefficients below `r` vanish. -/
lemma aeval_U_split (U : PQ) (r e : ℕ) (he : 1 ≤ e) (γ : Kμ μ) (hU : ∀ m < r, (tp U).coeff m = 0) :
    ∃ Gs : PowerSeries (Kμ μ), Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ e) (tp U) =
      PowerSeries.X ^ (e * r) * Gs ∧
      PowerSeries.constantCoeff Gs = algebraMap ℚ (Kμ μ) ((tp U).coeff r) * γ ^ r := by
  obtain ⟨V, hV⟩ : (X : ℚ[X]) ^ r ∣ tp U := (Polynomial.X_pow_dvd_iff).2 hU
  refine ⟨PowerSeries.C (γ ^ r) * Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ e) V, ?_, ?_⟩
  · rw [hV, map_mul, map_pow, Polynomial.aeval_X, mul_pow, ← map_pow, ← pow_mul, mul_comm e r]
    ring
  · rw [map_mul, PowerSeries.constantCoeff_C, constCoeff_aeval, map_mul, PowerSeries.constantCoeff_C,
      map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero,
      ← Polynomial.coeff_zero_eq_aeval_zero', hV, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    ring

lemma lget_rep_append (r : ℕ) (S : List PQ) (k : ℕ) :
    lget (List.replicate r 0 ++ S) k = if k < r then 0 else lget S (k - r) := by
  unfold lget
  split_ifs with hk
  · rw [List.getD_append _ _ _ _ (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hk]
  · rw [List.getD_append_right _ _ _ _ (by simpa using hk), List.length_replicate]

lemma lget_take_of_lt (l : List PQ) {N k : ℕ} (hk : k < N) : lget (l.take N) k = lget l k := by
  simp [lget, List.getD_eq_getElem?_getD, hk]

/-- **The series of a place at infinity.** With `β = B(θ)`, `βᵍ = ℓ ≠ 0`: `x(s) = γ·sᵉ`
(`γ·βᵃ = 1`), and `W = s^{r'}·S` with `Wⁿ = U(x(s))` (so `S` is the root series), `S(0)ᵉ·γ^{r'} = β`,
whose coefficients the witness lists (`ys` below `N`, `z0` at `N`); `dinv` inverts `n·S(0)ⁿ⁻¹`. -/
lemma infW3_series (D : InfData3) (hn2 : 2 ≤ D.n) (he1 : 1 ≤ D.e) (heg : D.e * D.g = D.n)
    (hrg : D.r' * D.g = D.r) (hab : 2 ≤ D.e → D.a * D.r' = D.b * D.e + 1) (hae : D.e = 1 → D.a = 0)
    (hU : ∀ m < D.r, (tp D.U).coeff m = 0) (hUr : (tp D.U).coeff D.r = D.ℓ) (hℓ : D.ℓ ≠ 0)
    (hrN : D.r' ≤ infN3 D)
    (μ B : PQ) (rg : List PQ) (hμm : (tp μ).Monic) [hirrF : Fact (Irreducible (tp μ))]
    (hβ : ev μ B ^ D.g = algebraMap ℚ (Kμ μ) D.ℓ) :
    ∃ Sk : PowerSeries (Kμ μ),
      xPS (infW3 D μ B rg) = PowerSeries.C (ev μ (infc3 D μ B)) * PowerSeries.X ^ D.e ∧
      ev μ (infc3 D μ B) * ev μ B ^ D.a = 1 ∧
      PowerSeries.constantCoeff Sk ^ D.e = ev μ B * ev μ (infc3 D μ B) ^ D.r' ∧
      PowerSeries.constantCoeff Sk ≠ 0 ∧
      (∀ k < infN3 D, ev μ (lget (infW3 D μ B rg).ys k) = PowerSeries.coeff k (PowerSeries.X ^ D.r' * Sk)) ∧
      (PowerSeries.X ^ D.r' * Sk) ^ D.n = Polynomial.aeval (xPS (infW3 D μ B rg)) (tp D.U) ∧
      ev μ (infW3 D μ B rg).z0 = PowerSeries.coeff (infN3 D) (PowerSeries.X ^ D.r' * Sk) ∧
      (D.n : Kμ μ) * PowerSeries.constantCoeff Sk ^ (D.n - 1) * ev μ (infW3 D μ B rg).dinv = 1 := by
  classical
  obtain ⟨Gs, hGs, hGs0⟩ := aeval_U_split (μ := μ) D.U D.r D.e he1 (ev μ (infc3 D μ B)) hU
  rw [hUr] at hGs0
  generalize hℓK : algebraMap ℚ (Kμ μ) D.ℓ = ℓK at hβ
  replace hGs0 : PowerSeries.constantCoeff Gs = ℓK * ev μ (infc3 D μ B) ^ D.r := by
    rw [← hℓK]; exact hGs0
  have hirr : Irreducible (tp μ) := hirrF.out
  have hℓ' : ℓK ≠ 0 := by rw [← hℓK]; exact (_root_.map_ne_zero _).2 hℓ
  set N := infN3 D with hN
  set w := infW3 D μ B rg with hw
  set β := ev μ B with hβdef
  set c := infc3 D μ B with hc
  set γ := ev μ c with hγ
  have hg1 : 1 ≤ D.g := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at heg; omega
  have hβ0 : β ≠ 0 := fun h0 => by
    have h := hβ; rw [h0, zero_pow (by omega)] at h; exact hℓ' h.symm
  have hγβ : γ * β ^ D.a = 1 := by
    rw [hγ, hc, infc3, ← map_pow]; exact ev_invModP hμm hirr (by rw [map_pow]; exact pow_ne_zero _ hβ0)
  have hγ0 : γ ≠ 0 := left_ne_zero_of_mul_eq_one hγβ
  set s0 := infs03 D μ B with hs0
  set σ := ev μ s0 with hσ
  -- `σⁿ = ℓ·γʳ`
  have hσn : σ ^ D.n = ℓK * γ ^ D.r := by
    by_cases he : D.e = 1
    · have ha0 := hae he
      have hγ1 : γ = 1 := by rw [ha0, pow_zero, mul_one] at hγβ; exact hγβ
      have hgn : D.g = D.n := by rw [he, one_mul] at heg; exact heg
      rw [hσ, hs0, infs03, if_pos he, ev_mod hμm, hγ1, one_pow, mul_one, ← hgn]; exact hβ
    · have he2 : 2 ≤ D.e := by omega
      have hσβ : σ * β ^ D.b = 1 := by
        rw [hσ, hs0, infs03, if_neg he, ← map_pow]
        exact ev_invModP hμm hirr (by rw [map_pow]; exact pow_ne_zero _ hβ0)
      apply mul_right_cancel₀ (pow_ne_zero (D.b * D.n) hβ0)
      have h1 : σ ^ D.n * β ^ (D.b * D.n) = 1 := by rw [pow_mul, ← mul_pow, hσβ, one_pow]
      have h2 : ℓK * γ ^ D.r * β ^ (D.b * D.n) = 1 := by
        rw [← hrg, ← heg, ← hβ]
        have hk : D.a * D.r' * D.g = D.g + D.b * (D.e * D.g) := by rw [hab he2]; ring
        calc β ^ D.g * γ ^ (D.r' * D.g) * β ^ (D.b * (D.e * D.g))
            = (γ * β ^ D.a) ^ (D.r' * D.g) := by
              rw [mul_pow, ← pow_mul, show D.a * (D.r' * D.g) = D.a * D.r' * D.g by ring, hk, pow_add]
              ring
          _ = 1 := by rw [hγβ, one_pow]
      rw [h1, h2]
  have hσ0 : σ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hσn
    exact mul_ne_zero hℓ' (pow_ne_zero _ hγ0) hσn.symm
  -- the root series
  set G'' : ℕ → PQ := fun k => liftK μ (PowerSeries.coeff k Gs) with hG''
  set Sk := rootPS μ D.n s0 G'' with hSk
  have hevG : ∀ k, ev μ (G'' k) = PowerSeries.coeff k Gs := fun k => ev_liftK μ _
  have hdd : ev μ (pC (D.n : ℚ) * s0 ^ (D.n - 1)) ≠ 0 := by
    rw [map_mul, map_pow, ev_pC, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hσ0)
  have hSkn : Sk ^ D.n = Gs := by
    rw [hSk, rootPS_pow hμm hirr D.n s0 G''
      (by rw [hevG, PowerSeries.coeff_zero_eq_constantCoeff_apply, hGs0, ← hσn]) hdd]
    ext k; rw [PowerSeries.coeff_mk, hevG]
  have hxPS : xPS w = PowerSeries.C γ * PowerSeries.X ^ D.e := by
    simp only [hw, xPS, infW3, map_zero, zero_add]; rfl
  -- the computed coefficients are `Sk`'s
  have hcoef : ∀ k < N + 1, ev μ (infG3 D μ B k) = ev μ (G'' k) := fun k hk => by
    rw [hevG, infG3, ev_taylorT hμm D.U 0 c D.e _ (by omega), map_zero, map_zero, zero_add, hGs,
      PowerSeries.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
  have hcong := ev_rootSer_congr hμm D.n s0 (N + 1) hcoef
  have hSc : ∀ j < N + 1, PowerSeries.coeff j Sk = ev μ (lget (infS3 D μ B) j) := fun j hj => by
    rw [hSk, rootPS, PowerSeries.coeff_mk, infS3, ← hs0, ← hN, hcong j, lget_rootSer _ _ _ hj]
  have hSk0 : PowerSeries.constantCoeff Sk = σ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hSc 0 (by omega), infS3,
      lget_rootSer _ _ _ (by omega), rsC_zero, ev_mod hμm]
  have hW : ∀ k < N + 1, ev μ (lget (List.replicate D.r' 0 ++ infS3 D μ B) k) =
      PowerSeries.coeff k (PowerSeries.X ^ D.r' * Sk) := fun k hk => by
    rw [lget_rep_append, PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · omega
    · rw [map_zero]
    · rw [hSc _ (by omega)]
    · omega
  refine ⟨Sk, hxPS, hγβ, ?_, by rw [hSk0]; exact hσ0, fun k hk => ?_, ?_, ?_, ?_⟩
  · -- `S(0)ᵉ = β·γ^{r'}`
    rw [hSk0]
    by_cases he : D.e = 1
    · have hγ1 : γ = 1 := by rw [hae he, pow_zero, mul_one] at hγβ; exact hγβ
      rw [hσ, hs0, infs03, if_pos he, ev_mod hμm, he, pow_one, hγ1, one_pow, mul_one]
    · have he2 : 2 ≤ D.e := by omega
      have hσβ : σ * β ^ D.b = 1 := by
        rw [hσ, hs0, infs03, if_neg he, ← map_pow]
        exact ev_invModP hμm hirr (by rw [map_pow]; exact pow_ne_zero _ hβ0)
      apply mul_right_cancel₀ (pow_ne_zero (D.b * D.e) hβ0)
      have h1 : σ ^ D.e * β ^ (D.b * D.e) = 1 := by rw [pow_mul, ← mul_pow, hσβ, one_pow]
      have h2 : β * γ ^ D.r' * β ^ (D.b * D.e) = 1 := by
        calc β * γ ^ D.r' * β ^ (D.b * D.e) = (γ * β ^ D.a) ^ D.r' := by
              rw [mul_pow, ← pow_mul, show D.a * D.r' = D.b * D.e + 1 from hab he2, pow_succ]; ring
          _ = 1 := by rw [hγβ, one_pow]
      rw [h1, h2]
  · show ev μ (lget ((List.replicate D.r' 0 ++ infS3 D μ B).take (infN3 D)) k) = _
    rw [lget_take_of_lt _ hk, hW k (by omega)]
  · have e1 : (PowerSeries.X ^ D.r' * Sk) ^ D.n = Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ D.e) (tp D.U) := by
      rw [mul_pow, ← pow_mul, hSkn, show D.r' * D.n = D.e * D.r by rw [← heg, ← hrg]; ring]
      exact hGs.symm
    rw [hxPS]; exact e1
  · exact hW N (by omega)
  · show _ * ev μ (invModP μ (pC (D.n : ℚ) * s0 ^ (D.n - 1))) = 1
    rw [hSk0, mul_comm]
    have := ev_invModP hμm hirr hdd
    rw [map_mul, map_pow, ev_pC, map_natCast] at this
    exact this

/-- The denominators of `biInf` away from index `k`: `t^{Σa − aₖ}`. -/
lemma denExcept_biInf3 {C : Curve} (h : kumSqf C = true) {k : ℕ} (hk : k < C.n) :
    k * (infData3 C).r / C.n ≤ (infData3 C).sumA ∧
    tp (denExcept (biInf C) C.n k) = X ^ ((infData3 C).sumA - k * (infData3 C).r / C.n) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hdenT, hsum, -, -⟩ := inf3_ctx h
  have hall : tp (denExcept (biInf C) C.n C.n) = X ^ (infData3 C).sumA := by
    rw [toPoly_denAll, List.map_congr_left (fun j hj => hdenT j (List.mem_range.1 hj)), list_prod_X_pow, hsum]
  have hle : k * (infData3 C).r / C.n ≤ (infData3 C).sumA := by
    rw [hsum]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  refine ⟨hle, ?_⟩
  have h1 := toPoly_denExcept_mul (biInf C) C.n k hk
  rw [hdenT k hk, hall, show (infData3 C).sumA = ((infData3 C).sumA - k * (infData3 C).r / C.n) +
    k * (infData3 C).r / C.n by omega, pow_add] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (by rw [h1])

/-- A sum over the multiples of `e` below `g·e`. -/
lemma sum_range_mul_ite {A : Type*} [AddCommMonoid A] (e g : ℕ) (he : 1 ≤ e) (F : ℕ → A) :
    ∑ i ∈ Finset.range (g * e), (if i % e = 0 then F (i / e) else 0) = ∑ k ∈ Finset.range g, F k := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, ← ih, show (g + 1) * e = g * e + e by ring, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, Nat.mul_mod_left, if_pos rfl, Nat.mul_div_cancel _ (by omega)]
    · intro j hj hj0
      rw [if_neg]
      intro hm
      have hj' := Finset.mem_range.1 hj
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj'] at hm
      exact hj0 hm
    · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0

/-- **The numerator series** of an element with coordinates `v` (in `biInf`) at a place at infinity:
`Σᵢ vᵢ(x(s))·γ^{Σa − aᵢ}·s^{e(Σa − aᵢ)}·Wⁱ`, `aᵢ = ⌊i·r/n⌋`. -/
lemma infW3_num {C : Curve} (h : kumSqf C = true) (μ B : PQ) (rg : List PQ) (hμm : (tp μ).Monic)
    (γ : Kμ μ) (Sk : PowerSeries (Kμ μ))
    (hxPS : xPS (infW3 (infData3 C) μ B rg) = PowerSeries.C γ * PowerSeries.X ^ (infData3 C).e)
    (hY : ∀ k < infN3 (infData3 C), ev μ (lget (infW3 (infData3 C) μ B rg).ys k) =
      PowerSeries.coeff k (PowerSeries.X ^ (infData3 C).r' * Sk))
    (T : ℕ) (hNT : infN3 (infData3 C) ≤ T) (v : List PQ) :
    Approx μ (infN3 (infData3 C)) ((infW3 (infData3 C) μ B rg).elemSeries C.atInf (biInf C) T v).1
      (∑ i ∈ Finset.range C.n, Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ (infData3 C).e) (tp (lget v i)) *
        (PowerSeries.C γ * PowerSeries.X ^ (infData3 C).e) ^ ((infData3 C).sumA - i * (infData3 C).r / C.n) *
        (PowerSeries.X ^ (infData3 C).r' * Sk) ^ i) := by
  have happ := approx_elem_num (C := C.atInf) (B := biInf C) (w := infW3 (infData3 C) μ B rg) hμm
    (N := infN3 (infData3 C)) (T := T) hNT hY v
  rw [hxPS] at happ
  refine (congrArg (Approx μ _ _) (Finset.sum_congr rfl fun i hi => ?_)).mp happ
  have hi' : i < C.n := Finset.mem_range.1 hi
  rw [show C.atInf.n = C.n from rfl, lget_numPolyL_biInf C v i hi', CPolynomial.toPoly_mul, map_mul,
    (denExcept_biInf3 h hi').2, map_pow, Polynomial.aeval_X]
  rfl

/-- **The numerator series of `Σₖ fₖ·uᵏ`** (`u` the basis element of index `e`; coordinates on the
multiples of `e`): `γ^{Σa}·s^{eΣa}·Σ_{k<g} fₖ·Uᵏ`, `U = Sᵉ/γ^{r'}`. -/
lemma infW3_num_mult {C : Curve} (h : kumSqf C = true) (μ B : PQ) (rg : List PQ) (hμm : (tp μ).Monic)
    [Fact (Irreducible (tp μ))] (γ : Kμ μ) (hγ0 : γ ≠ 0) (Sk : PowerSeries (Kμ μ))
    (hxPS : xPS (infW3 (infData3 C) μ B rg) = PowerSeries.C γ * PowerSeries.X ^ (infData3 C).e)
    (hY : ∀ k < infN3 (infData3 C), ev μ (lget (infW3 (infData3 C) μ B rg).ys k) =
      PowerSeries.coeff k (PowerSeries.X ^ (infData3 C).r' * Sk))
    (T : ℕ) (hNT : infN3 (infData3 C) ≤ T) (f : ℕ → ℚ) :
    Approx μ (infN3 (infData3 C)) ((infW3 (infData3 C) μ B rg).elemSeries C.atInf (biInf C) T
      ((List.range C.n).map fun i => if i % (infData3 C).e = 0 then pC (f (i / (infData3 C).e)) else 0)).1
      (PowerSeries.C (γ ^ (infData3 C).sumA) * PowerSeries.X ^ ((infData3 C).e * (infData3 C).sumA) *
        ∑ k ∈ Finset.range (infData3 C).g, PowerSeries.C (algebraMap ℚ (Kμ μ) (f k)) *
          (PowerSeries.C (γ ^ (infData3 C).r')⁻¹ * Sk ^ (infData3 C).e) ^ k) := by
  obtain ⟨-, hDn, he1, heg, -, -, -, -, -, -, -, -, -, -, -, hmul, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  have happ := infW3_num h μ B rg hμm γ Sk hxPS hY T hNT
    ((List.range C.n).map fun i => if i % D.e = 0 then pC (f (i / D.e)) else 0)
  refine (congrArg (Approx μ _ _) ?_).mp happ
  rw [← hDn, ← heg] at hmul ⊢
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (D.e * D.g), Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ D.e)
      (tp (lget ((List.range (D.e * D.g)).map fun i => if i % D.e = 0 then pC (f (i / D.e)) else 0) i)) *
      (PowerSeries.C γ * PowerSeries.X ^ D.e) ^ (D.sumA - i * D.r / (D.e * D.g)) * (PowerSeries.X ^ D.r' * Sk) ^ i =
      if i % D.e = 0 then PowerSeries.C (γ ^ D.sumA) * PowerSeries.X ^ (D.e * D.sumA) *
        (PowerSeries.C (algebraMap ℚ (Kμ μ) (f (i / D.e))) *
          (PowerSeries.C (γ ^ D.r')⁻¹ * Sk ^ D.e) ^ (i / D.e)) else 0 := by
    intro i hi
    have hi' : i < D.e * D.g := Finset.mem_range.1 hi
    rw [lget_map_range _ hi']
    split_ifs with hm
    · obtain ⟨k, rfl⟩ : D.e ∣ i := Nat.dvd_of_mod_eq_zero hm
      rw [Nat.mul_div_cancel_left _ (by omega), Risch.NumField.toPoly_pC, Polynomial.aeval_C]
      have hka : D.e * k * D.r / (D.e * D.g) = k * D.r' := by
        rw [show D.e * k = k * D.e by ring]; exact hmul k
      rw [hka]
      have hle : k * D.r' ≤ D.sumA := by
        have := (denExcept_biInf3 h (k := D.e * k) (by rw [← hDn, ← heg]; exact hi')).1
        rw [← hDn, ← heg, hka] at this
        exact this
      have hX : (PowerSeries.X : PowerSeries (Kμ μ)) ^ (D.e * (D.sumA - k * D.r')) *
          (PowerSeries.X ^ D.r') ^ (D.e * k) = PowerSeries.X ^ (D.e * D.sumA) := by
        rw [← pow_mul, ← pow_add]; congr 1
        rw [Nat.mul_sub]; have : D.e * (k * D.r') ≤ D.e * D.sumA := Nat.mul_le_mul_left _ hle
        rw [show D.r' * (D.e * k) = D.e * (k * D.r') by ring]; omega
      have hγ : γ ^ (D.sumA - k * D.r') = γ ^ D.sumA * ((γ ^ D.r')⁻¹) ^ k := by
        rw [pow_sub₀ _ hγ0 hle, inv_pow, ← pow_mul, mul_comm k]
      rw [mul_pow, ← map_pow, ← pow_mul, hγ, PowerSeries.algebraMap_apply, ← hX, mul_pow, pow_mul Sk, ← inv_pow]
      simp only [map_mul, map_pow]
      ring
    · rw [CPolynomial.toPoly_zero, map_zero, zero_mul, zero_mul]
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [show D.e * D.g = D.g * D.e by ring]
  exact sum_range_mul_ite D.e D.g he1 (fun k => PowerSeries.C (γ ^ D.sumA) * PowerSeries.X ^ (D.e * D.sumA) *
    (PowerSeries.C (algebraMap ℚ (Kμ μ) (f k)) * (PowerSeries.C (γ ^ D.r')⁻¹ * Sk ^ D.e) ^ k))

end Risch.AlgC.M3
