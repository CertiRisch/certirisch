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

end Risch.JacK
