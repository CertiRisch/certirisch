import Risch.JacK.CentreOuts
import Risch.JacK.Reflect

/-!
# ADR 0027 K5 (T8): the disc at `∞`'s outputs

`infOut`: the `InfOut` of the Weierstrass disc `z = 0` of the reflected model when some root of `U`
lies at `∞` (`deg Den < K`): residues via `inf_contrib`, `κ = ½`, odd columns (`hsupp_odd'`, any degree)
in `colInf` form, `λ` via `lam_pow` and `term_odd`, Step 8 via `inf_step8_inst`; the disc's roots are the
inverses of the roots of `U` with `‖α‖ > 1` (`filter_reverse_roots`).
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- Support on the odd columns, any degree. -/
lemma hsupp_odd' {W : ℤ_[p][X]} {t : ℕ} (hWd : W.natDegree < 2 * t + 1) {n : ℕ}
    (hn : n ∉ (Finset.range t).image (fun l => 2 * l + 1)) :
    PowerSeries.coeff n (revPS W - revPS (negP W)) = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact coeff_revPS_sub_negP_even W he
  · obtain ⟨l, rfl⟩ := ho
    have hl : t ≤ l := by
      by_contra h
      exact hn (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
    rw [map_sub, coeff_revPS_eq_zero (by omega), coeff_revPS_eq_zero (by rw [natDegree_negP]; omega),
      sub_self]

open Classical in
/-- The disc `z = 0` of the reflected model is the disc at `∞`. -/
lemma filter_reverse_roots {U : 𝕂[X]} (hU : U.Monic) :
    ((C (U.reverse.leadingCoeff)⁻¹ * U.reverse).roots.filter fun z => ‖z - ψ 0‖ < 1) =
      (U.roots.filter fun α => 1 < ‖α‖).map (·⁻¹) := by
  have hl : U.reverse.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (by rw [Ne, reverse_eq_zero]; exact hU.ne_zero)
  rw [roots_C_mul _ (inv_ne_zero hl), roots_reverse hU, Multiset.filter_map, Multiset.filter_filter]
  congr 1
  refine Multiset.filter_congr fun α _ => ?_
  simp only [Function.comp_apply, map_zero, sub_zero, norm_inv]
  constructor
  · rintro ⟨h1, h2⟩; exact (inv_lt_one₀ (norm_pos_iff.2 h2)).1 h1
  · intro h
    have h0 : α ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
    exact ⟨(inv_lt_one₀ (norm_pos_iff.2 h0)).2 h, h0⟩

local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero
local notation "ddz" => PowerSeries.derivative (R := ℤ_[p])

open Risch.Jac.Padic (toQ)
open Risch.JacK.Cp (jq jz)

/-- **The disc at `∞`'s `InfOut`** (some root of `U` there: `deg Den < K`). -/
noncomputable def infOut (hp2 : p ≠ 2) {f A B A₁ B₁ Den W : ℤ_[p][X]} {a : ℤ_[p]} {N g K : ℕ}
    (hg : 1 ≤ g) {U V : 𝕂[X]} {U0 U' Wi h hinv : PowerSeries ℤ_[p]}
    (hf : f.natDegree ≤ 2 * g + 2) (hK : g + 1 ≤ K) (hA₁ : A₁.natDegree ≤ K)
    (hB₁ : B₁.natDegree ≤ K - (g + 1)) (hDen : Den.Monic) (hKD : Den.natDegree < K)
    (hKm : 2 * (K - Den.natDegree) = N * W.natDegree)
    (hU0 : aeval (PowerSeries.C 0 + PowerSeries.X * U0) (f.reflect (2 * g + 2)) = PowerSeries.X)
    (hU0c : IsUnit (PowerSeries.constantCoeff U0)) (hUi : U0 * U' = 1)
    (hWo : aeval (PowerSeries.C 0 + PowerSeries.X * U0) (Den.reflect Den.natDegree) * Wi = 1)
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (ha : IsUnit a) (hh : h * hinv = 1)
    (hA : A = C a * Den + C (p : ℤ_[p]) * A₁) (hB : B = C (p : ℤ_[p]) * B₁)
    (hG : aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U0)) (A.reflect K) +
      PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U0)) (B.reflect (K - (g + 1))) =
        ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h)
    (hfs0 : (f.reflect (2 * g + 2)).eval 0 = 0)
    (hfs1 : IsUnit ((f.reflect (2 * g + 2)).derivative.eval 0)) (hU : U.Monic)
    (hF4r : ∀ z ∈ (C (U.reverse.leadingCoeff)⁻¹ * U.reverse).roots,
      (V.reflect (g + 1)).eval z ^ 2 = ((f.reflect (2 * g + 2)).map ψ).eval z)
    (hWr : (W.map ψ).roots = ((C (U.reverse.leadingCoeff)⁻¹ * U.reverse).roots.filter
        fun z => ‖z - ψ 0‖ < 1).map (V.reflect (g + 1)).eval) :
    InfOut f A₁ B₁ a N g U Den :=
  let m := Den.natDegree
  let δ : ℤ_[p][X] → Cp.Disc p := fun H => Cp.Disc.ofZp (discOf (E2 (PowerSeries.C 2 *
        aeval (PowerSeries.C 0 + PowerSeries.X * U0) (-H.reflect (g - 1)) * ddz (PowerSeries.X * U0)))
      (W ^ N) (X ^ (2 * (K - m))) a h hinv
      (E2 (U0 ^ (K - m) * aeval (PowerSeries.C 0 + PowerSeries.X * U0) (Den.reflect m)))
      (E2 (U' ^ (K - m) * Wi))
      (aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U0)) (A₁.reflect K) +
        PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U0)) (B₁.reflect (K - (g + 1)))))
  have hA' : A.reflect K = C a * ((X - C 0) ^ (K - m) * Den.reflect m) + C (p : ℤ_[p]) * A₁.reflect K := by
    rw [hA, reflect_add, reflect_C_mul, reflect_C_mul, reflect_eq_X_pow_mul le_rfl hKD.le]
  have hB' : B.reflect (K - (g + 1)) = C (p : ℤ_[p]) * B₁.reflect (K - (g + 1)) := by
    rw [hB, reflect_C_mul]
  { disc := δ
    hyp := fun H => Cp.Disc.ofZp_hyp (wdisc_disc_hyp (H := -H.reflect (g - 1))
      (dist_of_isDistinguishedAt (isDistinguishedAt_pow hW N)) ha hUi hWo hh hA' hB' hG)
    res := fun j₀ hj₀ j hj => (inf_contrib (H := X ^ j₀) hg hf hK hA₁ hB₁
      (by rw [natDegree_X_pow]; omega) hDen hKD hU0 hUi hWo (isDistinguishedAt_pow hW N) ha hh hA hB hG).2 j hj
    κ := (2 : ℚ_[p])⁻¹
    hκ := norm_half_q hp2
    ℓ := ell W (negP W)
    Δ := revPS W - revPS (negP W)
    t := (W.natDegree + 1) / 2
    pos := fun l => 2 * l + 1
    hpos := fun x y hxy => by simp at hxy; omega
    col := fun H n => cω (toQ (E2 (PowerSeries.C 2 *
      aeval (PowerSeries.C 0 + PowerSeries.X * U0) (-H.reflect (g - 1)) * ddz (PowerSeries.X * U0)))) n
    hcol := fun j n => norm_cω_le (Risch.Jac.Padic.integral_toQ (E2 (PowerSeries.C 2 *
      aeval (PowerSeries.C 0 + PowerSeries.X * U0) (-(X ^ j : ℤ_[p][X]).reflect (g - 1)) *
        ddz (PowerSeries.X * U0)))) n
    hsupp := fun n hn => hsupp_odd' (by omega) hn
    hΔ1 := bdd_rev_sub (dist_of_isDistinguishedAt hW) (dist_negP (dist_of_isDistinguishedAt hW))
    hcong := fun μ hμ hb => ell_congr hp2 hμ (dist_of_isDistinguishedAt hW)
      (dist_negP (dist_of_isDistinguishedAt hW)) hb
    hsum := fun j => summable_c_ell (Risch.Jac.Padic.integral_toQ (E2 (PowerSeries.C 2 *
      aeval (PowerSeries.C 0 + PowerSeries.X * U0) (-(X ^ j : ℤ_[p][X]).reflect (g - 1)) *
        ddz (PowerSeries.X * U0))))
      (dist_of_isDistinguishedAt hW) (dist_negP (dist_of_isDistinguishedAt hW))
    lam := fun j => by
      have hhyp := wdisc_disc_hyp (H := -(X ^ j : ℤ_[p][X]).reflect (g - 1))
        (dist_of_isDistinguishedAt (isDistinguishedAt_pow hW N)) ha hUi hWo hh hA' hB' hG
      have hD : X ^ (2 * (K - m)) = ((X : ℤ_[p][X]) ^ W.natDegree) ^ N := by
        rw [← pow_mul, hKm, mul_comm]
      obtain ⟨-, hl⟩ := lam_pow hhyp (dist_of_isDistinguishedAt hW) (dist_X_pow' W.natDegree) rfl hD
      refine (Cp.Disc.ofZp_lam hhyp).trans ((congrArg jq hl).trans ?_)
      rw [map_mul, map_natCast]
      congr 2
      rw [← tsum_mul_left]
      exact tsum_congr fun n => term_odd (fun m hm => coeff_toQ_expand_odd _ hm) hW.monic W.natDegree n
    U0 := U0
    u := -(PowerSeries.C 2 * ddz (PowerSeries.X * U0))
    hU0 := hU0c
    hu := by
      rw [map_neg, IsUnit.neg_iff, map_mul, PowerSeries.constantCoeff_C,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact (isUnit_iff_red.2 (by rw [map_ofNat]; exact two_ne_zero_zmod hp2)).mul hU0c
    hstd := fun j l _ => col_inf g U0 (X ^ j) l
    count := by
      have hc := card_roots_map_eq hW.monic
      rw [hWr, Multiset.card_map, filter_reverse_roots hU, Multiset.card_map] at hc
      omega
    step8 := fun hΔ => by
      classical
      have hnz : ∀ z ∈ (C (U.reverse.leadingCoeff)⁻¹ * U.reverse).roots, z ≠ 0 := by
        intro z hz h0
        have hl : U.reverse.leadingCoeff ≠ 0 :=
          leadingCoeff_ne_zero.2 (by rw [Ne, reverse_eq_zero]; exact hU.ne_zero)
        rw [roots_C_mul _ (inv_ne_zero hl), roots_reverse hU] at hz
        obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hz
        exact (Multiset.mem_filter.1 hα).2 (inv_eq_zero.1 h0)
      have h0 := inf_step8_inst hp2 hfs0 hfs1 hF4r hnz hW.monic hWr hΔ
      rw [filter_reverse_roots hU] at h0
      exact Multiset.map_eq_zero.1 h0 }

end Risch.JacK
