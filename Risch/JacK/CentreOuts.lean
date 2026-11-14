import Risch.JacK.KernelAssembly
import Risch.JacK.Contrib
import Risch.JacK.LocalT6
import Risch.JacK.Step8Inst
import Risch.JacK.LamPow

/-!
# ADR 0027 K5 (T8): the per-disc outputs

`pairOut`: a rational pair centre's `CentreOut` (one disc, `κ = 1`, `ℓ = ell W V`, `Δ = W* − V*`,
columns `1..k` in `colF` form, Step 8 through `step8_branches`).
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

open Risch.Jac.Padic (sh toQ Dx)
open Risch.JacK.Cp (jq jz)

lemma sum_filter_lt_one {M : Type*} [AddCommMonoid M] (F : Fin 2 → M) :
    ∑ d ∈ (Finset.univ : Finset (Fin 2)).filter (fun d => d.val < 1), F d = F 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]; simp

/-- **The rational pair's `CentreOut`.** -/
noncomputable def pairOut (hp2 : p ≠ 2) {f A B A₁ B₁ Den Wo W V : ℤ_[p][X]} {c a : ℤ_[p]} {N g k : ℕ}
    {U Vk : 𝕂[X]}
    {Y Yinv h hinv h' Wi : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hYi : Y * Yinv = 1) (hYu : IsUnit (PowerSeries.constantCoeff Y))
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hV : V.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (hWk : W.natDegree = k)
    (hVk : V.natDegree = k) (ha : IsUnit a)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hDen : Den = Dx c (V ^ N) * Wo) (hWi : sh c Wo * Wi = 1) (hh : h * hinv = 1)
    (hG : sh c A + sh c B * Y = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h)
    (hGm : sh c A - sh c B * Y = ((V ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h')
    (hWr : (W.map ψ).roots = (U.roots.filter fun α =>
        ‖α - ψ c‖ < 1 ∧ ‖Vk.eval α - ψ (PowerSeries.constantCoeff Y)‖ < 1).map (fun α => α - ψ c))
    (hVr : (V.map ψ).roots = (U.roots.filter fun α =>
        ‖α - ψ c‖ < 1 ∧ ‖Vk.eval α + ψ (PowerSeries.constantCoeff Y)‖ < 1).map (fun α => α - ψ c))
    (hcount : (U.roots.filter fun α => ‖α - ψ c‖ < 1).card = 2 * k) :
    CentreOut f A₁ B₁ a N g U (Dx c (V ^ N)) Wo where
  z0 := c
  nd := 1
  hnd := by norm_num
  disc H d := if d = 0 then Cp.Disc.ofZp (discOf (sh c H * Yinv) (W ^ N) (V ^ N) a h hinv (sh c Wo) Wi
    (sh c A₁ + sh c B₁ * Y)) else dummyDisc
  hyp H d hd := by
    have : d = 0 := Fin.ext (by omega)
    subst this
    simp only [if_true]
    exact (pair_contrib (H := H) N hY hYi hW hV ha hA hB hDen hWi hh hG hGm).1
  res H j hj rr hrr := by
    rw [sum_filter_lt_one]
    simp only [if_true]
    exact (pair_contrib (H := H) N hY hYi hW hV ha hA hB hDen hWi hh hG hGm).2 j rr hrr
  κ := 1
  hκ := by simp
  ℓ := ell W V
  Δ := revPS W - revPS V
  m := k
  pos := (· + 1)
  hpos := fun x y h => by simpa using h
  col H n := cω (toQ (sh c H * Yinv)) n
  hcol j n := norm_cω_le (Risch.Jac.Padic.integral_toQ _) n
  hsupp n hn := hsupp_pair hW.monic hV.monic hWk hVk hn
  hΔ1 := bdd_rev_sub (dist_of_isDistinguishedAt hW) (dist_of_isDistinguishedAt hV)
  hcong μ hμ hb := ell_congr hp2 hμ (dist_of_isDistinguishedAt hW) (dist_of_isDistinguishedAt hV) hb
  hsum j := summable_c_ell (Risch.Jac.Padic.integral_toQ _) (dist_of_isDistinguishedAt hW)
    (dist_of_isDistinguishedAt hV)
  lam j := by
    rw [sum_filter_lt_one]
    simp only [if_true]
    have hhyp := pair_disc_hyp (H := X ^ j) (Yinv := Yinv) N (dist_of_isDistinguishedAt hW)
      (dist_of_isDistinguishedAt hV) ha hA hB hDen hWi hh hG
    obtain ⟨-, hl⟩ := lam_pow hhyp (dist_of_isDistinguishedAt hW) (dist_of_isDistinguishedAt hV) rfl rfl
    refine (Cp.Disc.ofZp_lam hhyp).trans ((congrArg jq hl).trans ?_)
    rw [one_mul, map_mul, map_natCast]
    congr 2
    exact tsum_congr fun n => integ_mul_eq _ W V n
  U0 := 1
  u := Yinv
  hU0 := by simp
  hu := by
    have := congrArg PowerSeries.constantCoeff hYi
    rw [map_mul, map_one] at this
    exact IsUnit.of_mul_eq_one_right _ this
  hstd j l _ := by
    show cω (toQ (sh c (X ^ j) * Yinv)) (l + 1) = _
    exact col_pair c Yinv (X ^ j) l
  count := hcount
  step8 hΔ := by
    have hWV : W = V := eq_of_revPS_eq (hWk.trans hVk.symm) (sub_eq_zero.1 hΔ)
    have hy1 : ‖ψ (PowerSeries.constantCoeff Y)‖ = 1 := by
      rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hYu
    have h0 := step8_branches hp2 hy1 hWr hVr (by rw [hWV])
    have hk : k = 0 := by
      have := card_roots_map_eq hW.monic
      rw [hWr, Multiset.card_map, h0, Multiset.card_zero] at this
      omega
    rw [← Multiset.card_eq_zero, hcount, hk]

local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero
local notation "ddz" => PowerSeries.derivative (R := ℤ_[p])

lemma norm_half_q (hp2 : p ≠ 2) : ‖(2 : ℚ_[p])⁻¹‖ = 1 := by
  rw [norm_inv, O2.norm_two_q hp2, inv_one]

lemma dist_X_pow' (n : ℕ) : Risch.Jac.Padic.Dist ((X : ℤ_[p][X]) ^ n) := by
  have : Risch.Jac.Padic.Dist ((X : ℤ_[p][X]) - C 0) := Risch.Jac.Padic.dist_X_sub_C (Ideal.zero_mem _)
  rw [C_0, sub_zero] at this
  exact this.pow n

lemma coeff_toQ_expand_odd (φ : PowerSeries ℤ_[p]) {m : ℕ} (hm : Odd m) :
    PowerSeries.coeff m (toQ (E2 φ)) = 0 := by
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, if_neg (by
    rintro ⟨k, rfl⟩; exact (Nat.not_odd_iff_even.2 ⟨k, by ring⟩) hm), map_zero]

/-- **A Weierstrass centre's `CentreOut`.** -/
noncomputable def wdiscOut (hp2 : p ≠ 2) {f A B A₁ B₁ Wo W : ℤ_[p][X]} {r a : ℤ_[p]} {N g d' : ℕ}
    (hN : 1 ≤ N) (hd' : 1 ≤ d') {U V : 𝕂[X]}
    {U0 U0inv Woinv h hinv : PowerSeries ℤ_[p]} (hfodd : Odd (f.map ψ).natDegree)
    (hu : IsUnit (f.derivative.eval r)) (hU : U.Monic) (hUV : U ∣ f.map ψ - V ^ 2)
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hU0 : aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X)
    (hU0c : IsUnit (PowerSeries.constantCoeff U0))
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (hWd : W.natDegree = 2 * d')
    (ha : IsUnit a) (hU0i : U0 * U0inv = 1)
    (hWo : aeval (PowerSeries.C r + PowerSeries.X * U0) Wo * Woinv = 1) (hh : h * hinv = 1)
    (hA : A = C a * ((X - C r) ^ (N * d') * Wo) + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hG : aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A +
      PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B =
        ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h)
    (hWr : (W.map ψ).roots = (U.roots.filter fun α => ‖α - ψ r‖ < 1).map V.eval)
    (hcount : (U.roots.filter fun α => ‖α - ψ r‖ < 1).card = 2 * d') :
    CentreOut f A₁ B₁ a N g U ((X - C r) ^ (N * d')) Wo where
  z0 := r
  nd := 1
  hnd := by norm_num
  disc H d := if d = 0 then Cp.Disc.ofZp (discOf (E2 (PowerSeries.C 2 *
      aeval (PowerSeries.C r + PowerSeries.X * U0) H * ddz (PowerSeries.X * U0))) (W ^ N)
      (X ^ (2 * (N * d'))) a h hinv
      (E2 (U0 ^ (N * d') * aeval (PowerSeries.C r + PowerSeries.X * U0) Wo)) (E2 (U0inv ^ (N * d') * Woinv))
      (aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A₁ +
        PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B₁)) else dummyDisc
  hyp H d hd := by
    have : d = 0 := Fin.ext (by omega)
    subst this
    simp only [if_true]
    exact (wdisc_contrib (H := H) hU0 (isDistinguishedAt_pow hW N) ha hU0i hWo hh hA hB hG).1
  res H j hj rr hrr := by
    rw [sum_filter_lt_one]
    simp only [if_true]
    rw [← pow_mul] at hrr ⊢
    exact (wdisc_contrib (H := H) hU0 (isDistinguishedAt_pow hW N) ha hU0i hWo hh hA hB hG).2 j
      (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)))
      rr hrr
  κ := (2 : ℚ_[p])⁻¹
  hκ := norm_half_q hp2
  ℓ := ell W (negP W)
  Δ := revPS W - revPS (negP W)
  m := d'
  pos l := 2 * l + 1
  hpos := fun x y h => by simp at h; omega
  col H n := cω (toQ (E2 (PowerSeries.C 2 * aeval (PowerSeries.C r + PowerSeries.X * U0) H *
    ddz (PowerSeries.X * U0)))) n
  hcol j n := norm_cω_le (Risch.Jac.Padic.integral_toQ (E2 (PowerSeries.C 2 *
      aeval (PowerSeries.C r + PowerSeries.X * U0) (X ^ j) * ddz (PowerSeries.X * U0)))) n
  hsupp n hn := hsupp_odd hWd hn
  hΔ1 := bdd_rev_sub (dist_of_isDistinguishedAt hW) (dist_negP (dist_of_isDistinguishedAt hW))
  hcong μ hμ hb := ell_congr hp2 hμ (dist_of_isDistinguishedAt hW)
    (dist_negP (dist_of_isDistinguishedAt hW)) hb
  hsum j := summable_c_ell (Risch.Jac.Padic.integral_toQ (E2 (PowerSeries.C 2 *
      aeval (PowerSeries.C r + PowerSeries.X * U0) (X ^ j) * ddz (PowerSeries.X * U0))))
    (dist_of_isDistinguishedAt hW) (dist_negP (dist_of_isDistinguishedAt hW))
  lam j := by
    rw [sum_filter_lt_one]
    simp only [if_true]
    have hhyp := wdisc_disc_hyp (H := X ^ j) (dist_of_isDistinguishedAt (isDistinguishedAt_pow hW N))
      ha hU0i hWo hh hA hB hG
    have hD : X ^ (2 * (N * d')) = ((X : ℤ_[p][X]) ^ (2 * d')) ^ N := by rw [← pow_mul]; ring_nf
    obtain ⟨-, hl⟩ := lam_pow hhyp (dist_of_isDistinguishedAt hW) (dist_X_pow' (2 * d')) rfl hD
    refine (Cp.Disc.ofZp_lam hhyp).trans ((congrArg jq hl).trans ?_)
    rw [map_mul, map_natCast]
    congr 2
    rw [← tsum_mul_left]
    exact tsum_congr fun n => term_odd (fun m hm => coeff_toQ_expand_odd _ hm) hW.monic (2 * d') n
  U0 := U0
  u := PowerSeries.C 2 * ddz (PowerSeries.X * U0)
  hU0 := hU0c
  hu := by
    rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [Nat.cast_zero, zero_add, mul_one]
    exact (isUnit_iff_red.2 (by rw [map_ofNat]; exact two_ne_zero_zmod hp2)).mul hU0c
  hstd j l _ := col_wdisc r U0 (X ^ j) l
  count := hcount
  step8 hΔ := wdisc_step8_inst hp2 hfodd hu hU hUV hF4 hW.monic hWr ⟨d', by rw [hcount]; ring⟩ hΔ

/-- **The disc at `∞` when no root of `U` is there** (`deg Den = K`): a trivial `InfOut`; its
residue term vanishes by degree. -/
noncomputable def infOutTrivial {f A₁ B₁ Den : ℤ_[p][X]} {a : ℤ_[p]} {N g K : ℕ} {U : 𝕂[X]}
    (hK : g + 1 ≤ K) (hA₁ : A₁.natDegree ≤ K) (hB₁ : B₁.natDegree ≤ K - (g + 1))
    (hf : f.natDegree ≤ 2 * g + 2) (hDen : Den.Monic) (hDK : Den.natDegree = K)
    (hnone : U.roots.filter (fun α => 1 < ‖α‖) = 0) :
    InfOut f A₁ B₁ a N g U Den where
  disc _ := dummyDisc
  hyp _ := dummyDisc_hyp
  res j₀ hj₀ j hj := by
    rw [dummyDisc_res]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨-, -, -, hQ⟩ := tr_reflect (A := A₁) (B := B₁) (f := f) hK hA₁ hB₁ hf j'
    have h0 : Risch.Jac.Padic.resP (Den ^ (j' + 1))
        (C 2 * X ^ j₀ * (Risch.Jac.Padic.tr A₁ B₁ f (j' + 1)).2) = 0 := by
      refine Risch.Jac.Padic.resP_eq_zero_of_natDegree_lt (hDen.pow _) ?_
      rw [hDen.natDegree_pow, hDK]
      calc (C 2 * X ^ j₀ * (Risch.Jac.Padic.tr A₁ B₁ f (j' + 1)).2).natDegree
          ≤ (C (2 : ℤ_[p]) * X ^ j₀).natDegree + (Risch.Jac.Padic.tr A₁ B₁ f (j' + 1)).2.natDegree :=
            natDegree_mul_le
        _ ≤ j₀ + ((j' + 1) * K - (g + 1)) := by
            refine add_le_add ?_ hQ
            exact natDegree_C_mul_le _ _ |>.trans (by rw [natDegree_X_pow])
        _ < (j' + 1) * K - 1 := by
            have : K ≤ (j' + 1) * K := Nat.le_mul_of_pos_left K (by omega)
            omega
    rw [h0, map_zero, mul_zero, neg_zero]
  κ := 1
  hκ := by simp
  ℓ := 0
  Δ := 0
  t := 0
  pos := id
  hpos := Function.injective_id
  col _ _ := 0
  hcol _ _ := by simp
  hsupp _ _ := by simp
  hΔ1 _ := by simp
  hcong _ _ _ _ := by simp; positivity
  hsum _ := by simp
  lam _ := by simp [dummyDisc_lam]
  U0 := 1
  u := 1
  hU0 := by simp
  hu := by simp
  hstd _ _ hl := absurd hl (Nat.not_lt_zero _)
  count := Nat.zero_le _
  step8 _ := hnone

end Risch.JacK
