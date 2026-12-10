import Risch.AlgC.M4.P6.PlaceCheckP

/-!
# ADR 0062 P6 (§2.27.26, A): `placeP` passes `checkPlaceK` (unramified and ramified places alike)

**`checkPlaceK_placeP`**: if `η` is a root of `F(α, ·)` of multiplicity exactly `e ≥ 1` over `K[z]/(μ)`, `F_x(α, η) ≠ 0`
when `e ≥ 2`, `π(α) = 0` with `π` separable, the uniformizer coordinates are `π` (when `e = 1`) or a `G(x, y)` with
`η` a simple root of `G(α, ·)` (when `e ≥ 2`), and the residue generator has value `z`, then `placeP`'s witness passes
`checkPlaceK` on the power basis, with at least `N` coefficients.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly
open Risch.AlgC (IrrCertSystem)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]

section Facts

variable {μ : Poly K} [Fact (Irreducible (tp μ))]

/-- The branch constants: `c·a10 + a0e·w₀ᵉ = 0`, `c ≠ 0`, `e·a0e·w₀^{e−1} ≠ 0`. -/
lemma cw_facts (hμ : (tp μ).Monic) (C : Curve K) (α η : Poly K) (e : ℕ) (he : 1 ≤ e) (a10 : Kμ μ)
    (t : ℕ → Kμ μ) (hA10 : ev μ (a10P C μ α η) = a10) (hA0e : ∀ k, ev μ (a0eP C μ α η k) = t k) (hae : t e ≠ 0)
    (hx : 2 ≤ e → a10 ≠ 0) :
    ev μ (cwP C μ α η e).1 * a10 + t e * ev μ (cwP C μ α η e).2 ^ e = 0 ∧ ev μ (cwP C μ α η e).1 ≠ 0 ∧
      (e : Kμ μ) * t e * ev μ (cwP C μ α η e).2 ^ (e - 1) ≠ 0 := by
  have : CharZero (Kμ μ) := charZero_of_injective_algebraMap (algebraMap K (Kμ μ)).injective
  by_cases h1 : e = 1
  · subst h1
    have ha : ev μ (a0eP C μ α η 1) ≠ 0 := by rw [hA0e]; exact hae
    have hinv := ev_invModK hμ Fact.out ha
    rw [hA0e] at hinv
    have hcw : cwP C μ α η 1 = (1, nred μ (-(a10P C μ α η) * invModK μ (a0eP C μ α η 1))) := if_pos rfl
    simp only [hcw, ev_nred hμ, map_mul, map_neg, map_one, hA10, hA0e]
    refine ⟨?_, one_ne_zero, ?_⟩
    · rw [pow_one]; linear_combination (-a10) * hinv
    · simpa using hae
  · have he2 : 2 ≤ e := by omega
    have ha : ev μ (a10P C μ α η) ≠ 0 := by rw [hA10]; exact hx he2
    have hinv := ev_invModK hμ Fact.out ha
    rw [hA10] at hinv
    have hcw : cwP C μ α η e = (nred μ (-(a0eP C μ α η e) * invModK μ (a10P C μ α η)), 1) := if_neg h1
    simp only [hcw, ev_nred hμ, map_mul, map_neg, map_one, hA0e, hA10, one_pow, mul_one]
    refine ⟨by linear_combination (-(t e)) * hinv, ?_, ?_⟩
    · exact mul_ne_zero (neg_ne_zero.2 hae) (left_ne_zero_of_mul_eq_one hinv)
    · exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hae

lemma cc_aeval (x : PowerSeries (Kμ μ)) (p : K[X]) :
    PowerSeries.constantCoeff (Polynomial.aeval x p) = Polynomial.aeval (PowerSeries.constantCoeff x) p := by
  have : CharZero (Kμ μ) := charZero_of_injective_algebraMap (algebraMap K (Kμ μ)).injective
  rw [aeval_eq_eval₂_map, cc_eval₂C, Polynomial.eval_map, Polynomial.aeval_def]

lemma lget_take' {l : List (Poly K)} {L i : ℕ} (hi : i < L) : lget (l.take L) i = lget l i := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_take, hi]

/-- The uniformizer's series has order exactly `1`. -/
lemma unif_series (C : Curve K) (π : Poly K) (hπsep : (tp π).Separable) (u : List (Poly K)) (e : ℕ) (he : 1 ≤ e)
    (hn : 1 ≤ C.n) (a₀ b₀ c : Kμ μ) (Y : PowerSeries (Kμ μ)) (hY0 : PowerSeries.constantCoeff Y = b₀)
    (hY1 : 2 ≤ e → PowerSeries.coeff 1 Y ≠ 0) (hc1 : e = 1 → c = 1)
    (hπα : Polynomial.aeval a₀ (tp π) = 0)
    (hu1 : e = 1 → u = π :: List.replicate (C.n - 1) 0)
    (hu2 : 2 ≤ e → (((bivCoordP C.n u).map (mapRingHom (algebraMap K (Kμ μ)))).map (evalRingHom a₀)).eval b₀ = 0 ∧
      (derivative (((bivCoordP C.n u).map (mapRingHom (algebraMap K (Kμ μ)))).map (evalRingHom a₀))).eval b₀ ≠ 0) :
    let S := ∑ i ∈ Finset.range C.n, Polynomial.aeval (PowerSeries.C a₀ + PowerSeries.C c * PowerSeries.X ^ e)
      (tp (lget u i)) * Y ^ i
    PowerSeries.coeff 0 S = 0 ∧ PowerSeries.coeff 1 S ≠ 0 := by
  intro S
  have : CharZero (Kμ μ) := charZero_of_injective_algebraMap (algebraMap K (Kμ μ)).injective
  by_cases h1 : e = 1
  · subst h1
    obtain rfl := hu1 rfl
    obtain rfl := hc1 rfl
    have hS : S = Polynomial.aeval (PowerSeries.C a₀ + PowerSeries.C 1 * PowerSeries.X ^ 1) (tp π) := by
      show ∑ i ∈ Finset.range C.n, _ = _
      rw [Finset.sum_eq_single 0]
      · simp [lget]
      · intro i _ hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have : lget (π :: List.replicate (C.n - 1) 0) (j + 1) = 0 := by
          simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate]
          split_ifs <;> simp
        rw [this, CPolynomial.toPoly_zero, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 hn) h
    rw [hS, aeval_eq_eval₂_map]
    have hg : ((tp π).map (algebraMap K (Kμ μ))).eval a₀ = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def, hπα]
    obtain ⟨G, hG, hG0⟩ := eval₂_ram_split a₀ 1 le_rfl _ hg
    rw [hG, pow_one]
    refine ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul], ?_⟩
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hG0, mul_one, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hπsep.aeval_derivative_ne_zero hπα
  · have he2 : 2 ≤ e := by omega
    obtain ⟨hG0, hG1⟩ := hu2 he2
    have hS : S = evalSerL ((bivCoordP C.n u).map (mapRingHom (algebraMap K (Kμ μ))))
        (PowerSeries.C a₀ + PowerSeries.C c * PowerSeries.X ^ e) (PowerSeries.C b₀ + (Y - PowerSeries.C b₀)) := by
      rw [add_sub_cancel, evalSerL_bivCoordP]
    have hσ0 : PowerSeries.constantCoeff (Y - PowerSeries.C b₀) = 0 := by
      rw [map_sub, hY0, PowerSeries.constantCoeff_C, sub_self]
    have hσ1 : PowerSeries.coeff 1 (Y - PowerSeries.C b₀) ≠ 0 := by
      rw [map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, sub_zero]; exact hY1 he2
    have hord := unif_order _ a₀ b₀ c e he2 _ hσ0 hσ1 hG0 hG1
    rw [← hS, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat] at hord
    exact ⟨hord.2 0 (by norm_num), hord.1⟩

end Facts

/-- **`placeP`'s witness passes `checkPlaceK`** on the power basis (unramified `e = 1` and ramified `e ≥ 2`). -/
theorem checkPlaceK_placeP (S : IrrCertSystem K W) (C : Curve K) (π μ α η : Poly K) (e N : ℕ) (u r : List (Poly K))
    [hμi : Fact (Irreducible (tp μ))] (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π))
    (hμm : μ.leadingCoeff = 1) (he : 1 ≤ e) (hn : 1 ≤ C.n)
    (hπα : Polynomial.aeval (ev μ α) (tp π) = 0)
    (hm : ∀ j < e, (taylor (ev μ η) ((Fμ C μ).map (evalRingHom (ev μ α)))).coeff j = 0)
    (hae : (taylor (ev μ η) ((Fμ C μ).map (evalRingHom (ev μ α)))).coeff e ≠ 0)
    (hx : 2 ≤ e → (derivative (gH (Fμ C μ) (ev μ η) 0)).eval (ev μ α) ≠ 0)
    (hu1 : e = 1 → u = π :: List.replicate (C.n - 1) 0)
    (hu2 : 2 ≤ e → (((bivCoordP C.n u).map (mapRingHom (algebraMap K (Kμ μ)))).map (evalRingHom (ev μ α))).eval
        (ev μ η) = 0 ∧
      (derivative (((bivCoordP C.n u).map (mapRingHom (algebraMap K (Kμ μ)))).map (evalRingHom (ev μ α)))).eval
        (ev μ η) ≠ 0)
    (hr : ∑ i ∈ Finset.range C.n, Polynomial.aeval (ev μ α) (tp (lget r i)) * ev μ η ^ i =
      AdjoinRoot.root (tp μ)) :
    checkPlaceK S C (powBK C.n) π (placeP S C π μ α η e N u r) = true ∧
      N ≤ (placeP S C π μ α η e N u r).ys.length := by
  classical
  have hμm' : (tp μ).Monic := monic_of_lc hμm
  have hdeg : 0 < (tp μ).natDegree := hμi.out.natDegree_pos
  have : CharZero (Kμ μ) := charZero_of_injective_algebraMap (algebraMap K (Kμ μ)).injective
  have hπsep : (tp π).Separable := hπirr.separable
  set a₀ := ev μ α with ha₀
  set b₀ := ev μ η with hb₀
  set L := precP e N with hL
  have hLe : e + 1 ≤ L := le_max_right _ _
  have hLN : N ≤ L := le_max_left _ _
  have hg0 : (gH (Fμ C μ) b₀ 0).eval a₀ = 0 := by rw [gH_eval]; exact hm 0 he
  have hA10 := ev_a10P hμm' C α η hg0
  have hA0e := ev_a0eP hμm' C α η
  obtain ⟨hcw0, hc0, hd0⟩ := cw_facts hμm' C α η e he _ _ hA10 hA0e hae hx
  set c := (cwP C μ α η e).1 with hc
  set w0 := (cwP C μ α η e).2 with hw0
  set a0e := (taylor b₀ ((Fμ C μ).map (evalRingHom a₀))).coeff e with ha0e
  have hdinv : ev μ (dinvP C μ α η e) * ((e : Kμ μ) * a0e * ev μ w0 ^ (e - 1)) = 1 := by
    have hval : ev μ (nred μ (pCK (e : K) * a0eP C μ α η e * w0 ^ (e - 1))) =
        (e : Kμ μ) * a0e * ev μ w0 ^ (e - 1) := by
      rw [ev_nred hμm', map_mul, map_mul, map_pow, Risch.GC.K.ev_pC, hA0e, map_natCast]
    rw [dinvP, ← hval]
    exact ev_invModK hμm' hμi.out (by rw [hval]; exact hd0)
  obtain ⟨Y, υ, hY0, hY1, hF, hFy, hυ, hrec⟩ := branchH (Fμ C μ) a₀ b₀ (ev μ c) e he hm (ev μ w0) hcw0 hd0
  -- the computed coefficients are `Y`'s
  have hstart : ∀ i < [nred μ η, w0].length, ev μ (lget [nred μ η, w0] i) = PowerSeries.coeff i Y := by
    intro i hi
    rcases i with _ | _ | i
    · simp [lget, ev_nred hμm', hY0, hb₀]
    · simp [lget, hY1]
    · simp at hi
  obtain ⟨hlen, hys⟩ := liftYs_spec hμm' C α c (dinvP C μ α η e) e Y (PowerSeries.constantCoeff υ)
    (by rw [hυ]; exact hdinv) hrec (L - 1) [nred μ η, w0] (by simp) hstart
  have hlen' : (ysP C μ α η e N).length = L + 1 := by
    show (liftYs C μ α c (dinvP C μ α η e) e (L - 1) [nred μ η, w0]).length = _
    rw [hlen]; simp; omega
  have hys' : ∀ i < L + 1, ev μ (lget (ysP C μ α η e N) i) = PowerSeries.coeff i Y := by
    intro i hi
    show ev μ (lget (liftYs C μ α c (dinvP C μ α η e) e (L - 1) [nred μ η, w0]) i) = _
    exact hys i (by simp; omega)
  set w := placeP S C π μ α η e N u r with hw
  have hwlen : w.ys.length = L := by
    show ((ysP C μ α η e N).take L).length = L
    rw [List.length_take, hlen']; omega
  have hwys : ∀ i < L, ev μ (lget w.ys i) = PowerSeries.coeff i Y := by
    intro i hi
    show ev μ (lget ((ysP C μ α η e N).take L) i) = _
    rw [lget_take' hi]; exact hys' i (by omega)
  have hz0 : ev μ w.z0 = PowerSeries.coeff L Y := hys' L (by omega)
  have hxPS : Risch.GC.K.xPS w = PowerSeries.C a₀ + PowerSeries.C (ev μ c) * PowerSeries.X ^ e := rfl
  have hyPS : Risch.GC.K.yPS w = (PowerSeries.trunc L Y : PowerSeries (Kμ μ)) := by
    ext k
    rw [Risch.GC.K.yPS, PowerSeries.coeff_mk]
    show ev μ (lget w.ys k) = PowerSeries.coeff k ((PowerSeries.trunc L Y : (Kμ μ)[X]) : PowerSeries (Kμ μ))
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · exact hwys k hk
    · rw [Risch.GC.K.lget_eq_zero (by rw [hwlen]; omega), map_zero]
  -- the Hensel conjuncts
  have hυ0 : PowerSeries.constantCoeff υ ≠ 0 := by rw [hυ]; exact hd0
  obtain ⟨Ft, hFt, hFt0, hFt1⟩ := ram_hensel (Fμ C μ) _ Y υ e L he (by omega) hF hFy hυ0
  have htail : PowerSeries.constantCoeff (PowerSeries.mk fun k => PowerSeries.coeff (k + L) Y) =
      PowerSeries.coeff L Y := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
  have hfPS : Risch.GC.K.fPS C w = Polynomial.C (PowerSeries.X ^ w.M) * Ft := by
    rw [fPS_eq_comp, hyPS, hwlen, map_aeval_eq, hxPS]
    exact hFt
  have hT : max (w.M + 1) (w.ys.length + 1) = L + e := by
    rw [hwlen, show w.M = L + e - 1 from rfl]; omega
  have hhen := hensel_conj_of (C := C) (w := w) hμm' hdeg Ft hfPS
    (by
      show (Ft.map PowerSeries.constantCoeff).eval (ev μ w.z0) = 0
      rw [hz0, ← htail, ← cc_evalP, hFt0, map_zero])
    (by
      show (Ft.map PowerSeries.constantCoeff).derivative.eval (ev μ w.z0) * ev μ (dinvP C μ α η e) = 1
      rw [hz0, ← htail, hFt1, mul_comm, hυ]; exact hdinv)
    (max (w.M + 1) (w.ys.length + 1)) (by rw [hT]; show L + e - 1 < L + e; omega)
  -- `π(α) = 0`
  have hαr : nred μ (sevalQ μ 1 π [α]).head! = 0 := by
    have hx1 : Risch.GC.K.Approx μ 1 [α] (PowerSeries.C (ev μ α)) := by
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [lget]
    have h := Risch.GC.K.approx_sevalQ hμm' le_rfl π hx1 0 one_pos
    rw [← Risch.GC.K.head!_eq_lget] at h
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', h, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      cc_aeval, PowerSeries.constantCoeff_C]
    exact hπα
  -- `c·cinv = 1`
  have hcu : nred μ (c * invModK μ c) = 1 :=
    Risch.GC.K.nred_eq_one hμm' hdeg (by
      rw [map_mul, mul_comm]; exact ev_invModK hμm' hμi.out hc0)
  -- the element series: denominator `1`
  have hTL : L ≤ max (w.M + 1) (w.ys.length + 1) := by rw [hT]; omega
  have hden : ∀ v : List (Poly K), sord μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) v).2 = 0 := by
    intro v
    have hd : Risch.GC.K.Approx μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) v).2 1 := by
      have := Risch.GC.K.approx_elem_den (C := C) (B := powBK C.n) (w := w) hμm'
        (max (w.M + 1) (w.ys.length + 1)) v
      rwa [Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one] at this
    exact sord_eq_of_coeff hμm' hd (fun j hj => absurd hj (Nat.not_lt_zero _))
      (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]; exact one_ne_zero)
      (by rw [hT]; omega) (by rw [hT]; omega)
  have hden1 : ∀ v : List (Poly K), ev μ (lget (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) v).2 0)
      = 1 := by
    intro v
    have := Risch.GC.K.approx_elem_den (C := C) (B := powBK C.n) (w := w) hμm'
      (max (w.M + 1) (w.ys.length + 1)) v
    rw [Risch.GC.K.denExcept_powB, CPolynomial.toPoly_one, map_one] at this
    exact (this 0 (by rw [hT]; omega)).trans (by simp; rfl)
  have hnum : ∀ v : List (Poly K), Risch.GC.K.Approx μ L
      (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) v).1
      (∑ i ∈ Finset.range C.n, Polynomial.aeval (PowerSeries.C a₀ + PowerSeries.C (ev μ c) * PowerSeries.X ^ e)
        (tp (lget v i)) * Y ^ i) := by
    intro v
    have h := Risch.GC.K.approx_elem_num (C := C) (B := powBK C.n) (w := w) hμm' hTL hwys v
    intro k hk
    refine (h k hk).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Risch.GC.K.lget_numPolyL_powB _ _ _ (Finset.mem_range.1 hi)]; rfl
  -- the uniformizer
  have hc1 : e = 1 → ev μ c = 1 := by
    intro h1; rw [hc]; simp only [cwP, if_pos h1, map_one]
  have hw01 : 2 ≤ e → ev μ w0 = 1 := by
    intro h2; rw [hw0]; simp only [cwP, if_neg (show e ≠ 1 by omega), map_one]
  have hY1' : 2 ≤ e → PowerSeries.coeff 1 Y ≠ 0 := fun h2 => by rw [hY1, hw01 h2]; exact one_ne_zero
  obtain ⟨hu0, hu1'⟩ := unif_series C π hπsep u e he hn a₀ b₀ (ev μ c) Y hY0 hY1' hc1 hπα hu1 hu2
  have hU : sord μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1 < w.ys.length ∧
    sord μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.unif).1 =
      sord μ (max (w.M + 1) (w.ys.length + 1))
        (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.unif).2 + 1 := by
    rw [hden]
    refine ⟨by rw [hwlen]; omega, ?_⟩
    exact sord_eq_of_coeff hμm' (hnum u) (fun j hj => by obtain rfl : j = 0 := (by omega); exact hu0) hu1'
      (by omega) (by rw [hT]; omega)
  -- the residue generator
  have hR : (sord μ (max (w.M + 1) (w.ys.length + 1))
      (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).2 < w.ys.length ∧
      sord μ (max (w.M + 1) (w.ys.length + 1)) (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).1 ≥
        sord μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) ∧
    nred μ (lget (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).1
        (sord μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).2) -
      pXK * lget (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).2
        (sord μ (max (w.M + 1) (w.ys.length + 1))
          (w.elemSeries C (powBK C.n) (max (w.M + 1) (w.ys.length + 1)) w.resgen).2)) = 0 := by
    have hwr : w.resgen = r := rfl
    rw [hden, hwr]
    refine ⟨⟨by rw [hwlen]; omega, Nat.zero_le _⟩, ?_⟩
    rw [← Risch.GC.K.ev_nred_eq_zero hμm', Risch.GC.K.ev_nred hμm', map_sub, map_mul, hnum r 0 (by omega),
      hden1 r]
    have hpX : ev μ pXK = AdjoinRoot.root (tp μ) := by
      rw [Risch.GC.K.ev_apply, pXK, CPolynomial.X_toPoly, AdjoinRoot.mk_X]
    rw [hpX, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum, ← hr, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hY0, cc_aeval]
    simp [zero_pow (show e ≠ 0 by omega)]
  have hcheck : checkPlaceK S C (powBK C.n) π w = true := by
    simp only [checkPlaceK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hπm, hμm⟩, S.complete π hπm hπirr⟩, S.complete μ hμm hμi.out⟩, he⟩, hαr⟩, hcu⟩,
      by rw [hwlen]; show L ≤ L + e - 1; omega⟩, hhen⟩, hU⟩, hR⟩
  exact ⟨hcheck, by rw [hwlen]; exact hLN⟩

end Risch.AlgC.M4.P6
