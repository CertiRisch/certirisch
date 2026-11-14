import Risch.JacK.Centres
import Risch.JacK.PkgW
import Risch.JacK.FixedPoint
import Risch.JacK.Reflect
import Risch.JacK.WDisc

/-!
# ADR 0027 K5 (T8): phase 1 at a rational pair centre

`branch_dichotomy` (every point of a pair disc is on one branch), `not_both_branches` (`p` odd), and
`pair_phase1`: the branch `Y`, the zero polynomials `W^N`, `V^N` (equal degrees by K1), Lemma S's input
`(x − ζ)^{N deg W} ∣ Ā, B̄` and the count `#(disc) = 2 deg W`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

/-- **Every point of a pair disc lies on a branch**: `v² = F(α)`, `y₀² = F(c)` with `‖y₀‖ = 1` and
`‖α − c‖ < 1` give `v ≡ y₀` or `v ≡ −y₀`. -/
lemma branch_dichotomy {F : 𝕂[X]} (hF : IntPoly F) {α c v y0 : 𝕂} (hc : ‖c‖ ≤ 1)
    (hαc : ‖α - c‖ < 1) (hv : v ^ 2 = F.eval α) (hy : y0 ^ 2 = F.eval c) (hy1 : ‖y0‖ = 1) :
    ‖v - y0‖ < 1 ∨ ‖v + y0‖ < 1 := by
  have hα : ‖α‖ ≤ 1 := norm_le_one_of_disc hc hαc
  have hFα := norm_eval_le_one hF hα
  have hFc := norm_eval_le_one hF hc
  have hv1 : ‖v‖ ≤ 1 := by
    have : ‖v‖ ^ 2 ≤ 1 := by rw [← norm_pow, hv]; exact hFα
    nlinarith [norm_nonneg v]
  have hrd : rd α = rd c := (rd_eq_iff hα hc).2 hαc
  have hdiff : ‖F.eval α - F.eval c‖ < 1 := by
    rw [← rd_eq_iff hFα hFc, rd_eval hF hα, rd_eval hF hc, hrd]
  have hprod : ‖(v - y0) * (v + y0)‖ < 1 := by
    rw [show (v - y0) * (v + y0) = F.eval α - F.eval c by rw [← hv, ← hy]; ring]; exact hdiff
  have h1 : ‖v - y0‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max v (-y0)).trans (max_le hv1 (by rw [norm_neg]; exact hy1.le))
  have h2 : ‖v + y0‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max v y0).trans (max_le hv1 hy1.le)
  by_contra h
  push Not at h
  have e1 : ‖v - y0‖ = 1 := le_antisymm h1 h.1
  have e2 : ‖v + y0‖ = 1 := le_antisymm h2 h.2
  rw [norm_mul, e1, e2, one_mul] at hprod
  exact lt_irrefl _ hprod

local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

open Risch.Jac.Padic (sh)

lemma two_norm_one (hp2 : p ≠ 2) : ‖(2 : 𝕂)‖ = 1 := by
  have h : (2 : 𝕂) = ψ 2 := by rw [map_ofNat]
  rw [h, norm_algebraMap_zp]
  exact PadicInt.isUnit_iff.1 (isUnit_iff_red.2 (by rw [map_ofNat]; exact two_ne_zero_zmod hp2))

lemma not_both_branches (hp2 : p ≠ 2) {v y0 : 𝕂} (hy1 : ‖y0‖ = 1) (h1 : ‖v - y0‖ < 1) :
    ¬ ‖v + y0‖ < 1 := by
  intro h2
  have : ‖(2 : 𝕂) * y0‖ < 1 := by
    rw [show (2 : 𝕂) * y0 = (v + y0) + -(v - y0) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 (by rw [norm_neg]; exact h1))
  rw [norm_mul, two_norm_one hp2, hy1, one_mul] at this
  exact lt_irrefl _ this

lemma card_roots_map_eq {W : ℤ_[p][X]} (_hW : W.Monic) : (W.map ψ).roots.card = W.natDegree := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective psi_injective]

/-- **Phase 1 at a rational pair centre**: the branch, the two zero polynomials (equal degrees by
K1), Lemma S's input and the count of the disc's roots. -/
theorem pair_phase1 (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0)
    {N : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hK1 : K1Pattern (f.map ψ) U V) {ζ b : ZMod p} (hb0 : b ≠ 0) (hb : b ^ 2 = (f.map red).eval ζ) :
    ∃ (c : ℤ_[p]) (Y : PowerSeries ℤ_[p]) (W V' : ℤ_[p][X]) (h h' : PowerSeries ℤ_[p]),
      red c = ζ ∧ Y ^ 2 = sh c f ∧ IsUnit (PowerSeries.constantCoeff Y) ∧
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      V'.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit h ∧ IsUnit h' ∧
      sh c A + sh c B * Y = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h ∧
      sh c A - sh c B * Y = ((V' ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h' ∧
      W.natDegree = V'.natDegree ∧
      (X - C ζ) ^ (N * W.natDegree) ∣ A.map red ∧ (X - C ζ) ^ (N * W.natDegree) ∣ B.map red ∧
      (U.roots.filter fun α => ‖α - ψ c‖ < 1).card = 2 * W.natDegree ∧
      (W.map ψ).roots = (U.roots.filter fun α =>
        ‖α - ψ c‖ < 1 ∧ ‖V.eval α - ψ (PowerSeries.constantCoeff Y)‖ < 1).map (fun α => α - ψ c) ∧
      (V'.map ψ).roots = (U.roots.filter fun α =>
        ‖α - ψ c‖ < 1 ∧ ‖V.eval α + ψ (PowerSeries.constantCoeff Y)‖ < 1).map (fun α => α - ψ c) := by
  classical
  obtain ⟨c, Y, hc, hY, hY0, -⟩ := exists_pair_branch hp2 hb0 hb
  obtain ⟨W, V', h, h', hW, hV', hh, hh', hG, hGm, hWr, hVr⟩ :=
    pair_pkg hp2 hf hAB hY hY0 hU hκ hN hF1 hF2 hF3 hF4
  set y0 := ψ (PowerSeries.constantCoeff Y)
  have hy1 : ‖y0‖ = 1 := by rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hY0
  have hc1 : ‖ψ c‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have hy2 : y0 ^ 2 = (f.map ψ).eval (ψ c) := by
    have := congrArg PowerSeries.constantCoeff hY
    rw [map_pow, sh_constantCoeff] at this
    rw [← map_pow, this, eval_map]; exact (eval₂_hom ψ c).symm
  set D := U.roots.filter fun α => ‖α - ψ c‖ < 1
  have hDp : U.roots.filter (fun α => ‖α - ψ c‖ < 1 ∧ ‖V.eval α - y0‖ < 1) =
      D.filter fun α => ‖V.eval α - y0‖ < 1 := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ => and_comm
  have hDm : U.roots.filter (fun α => ‖α - ψ c‖ < 1 ∧ ‖V.eval α + y0‖ < 1) =
      D.filter fun α => ‖V.eval α + y0‖ < 1 := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ => and_comm
  have hcardW : W.natDegree = (D.filter fun α => ‖V.eval α - y0‖ < 1).card := by
    rw [← card_roots_map_eq hW.monic, hWr, Multiset.card_map, hDp]
  have hcardV : V'.natDegree = (D.filter fun α => ‖V.eval α + y0‖ < 1).card := by
    rw [← card_roots_map_eq hV'.monic, hVr, Multiset.card_map, hDm]
  have hk := (hK1 (ψ c) hc1 y0 hy2).2 hy1
  have hWV : W.natDegree = V'.natDegree := by rw [hcardW, hcardV, ← hDp, ← hDm]; exact hk
  have hDsplit : D.filter (fun α => ¬ ‖V.eval α - y0‖ < 1) = D.filter fun α => ‖V.eval α + y0‖ < 1 := by
    refine Multiset.filter_congr fun α hα => ?_
    have hαU := (Multiset.mem_filter.1 hα).1
    have hαc := (Multiset.mem_filter.1 hα).2
    constructor
    · intro hn
      exact (branch_dichotomy (intPoly_map_zp f) hc1 hαc (hF4 α hαU) hy2 hy1).resolve_left hn
    · intro hp' hm
      exact not_both_branches hp2 hy1 hm hp'
  have hcount : D.card = 2 * W.natDegree := by
    have := congrArg Multiset.card (Multiset.filter_add_not (fun α => ‖V.eval α - y0‖ < 1) D)
    rw [Multiset.card_add, hDsplit, ← hcardW, ← hcardV, ← hWV] at this
    omega
  have hS := pair_spec_input hp2 hY0 hW hV' rfl hWV.symm hG hGm
  rw [hc] at hS
  exact ⟨c, Y, W, V', h, h', hc, hY, hY0, hW, hV', hh, hh', hG, hGm, hWV, hS.1, hS.2, hcount, hWr, hVr⟩

local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero

lemma exists_wexp_aeval {f : ℤ_[p][X]} {r : ℤ_[p]} (hr : f.eval r = 0)
    (hu : IsUnit (f.derivative.eval r)) :
    ∃ U0 : PowerSeries ℤ_[p], IsUnit (PowerSeries.constantCoeff U0) ∧
      aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X := by
  obtain ⟨U, hU, hf⟩ := exists_wexp hr hu
  refine ⟨U, IsUnit.of_mul_eq_one _ hU, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]; exact hf

/-- **Phase 1 at a Weierstrass centre**: the point `r`, the expansion `U₀`, the zero polynomial `W^N` of
degree `2d′` (even by K1), Lemma S's input and the count `#(disc) = 2d′`. -/
theorem wdisc_phase1 {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree) (hsq : Squarefree (f.map red))
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (hp2 : p ≠ 2)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hK1 : K1Pattern (f.map ψ) U V) {ζ : ZMod p} (hζ : (f.map red).eval ζ = 0) :
    ∃ (r : ℤ_[p]) (U0 : PowerSeries ℤ_[p]) (W : ℤ_[p][X]) (h : PowerSeries ℤ_[p]) (d' : ℕ),
      red r = ζ ∧ f.eval r = 0 ∧ IsUnit (f.derivative.eval r) ∧ IsUnit (PowerSeries.constantCoeff U0) ∧
      aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X ∧
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit h ∧
      aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A +
        PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B =
          ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h ∧
      W.natDegree = 2 * d' ∧
      (X - C ζ) ^ (N * d') ∣ A.map red ∧ (X - C ζ) ^ (N * d') ∣ B.map red ∧
      (U.roots.filter fun α => ‖α - ψ r‖ < 1).card = 2 * d' ∧
      (W.map ψ).roots = (U.roots.filter fun α => ‖α - ψ r‖ < 1).map V.eval := by
  obtain ⟨r, hr, hrζ, hu⟩ := exists_wpoint hsq hζ
  obtain ⟨U0, hU0c, hU0⟩ := exists_wexp_aeval hr hu
  obtain ⟨W, h, hW, hh, hG, hWr⟩ := wdisc_pkg (norm_red_ne_zero hf hAB) hr hu hU0 hU0c hU hκ hN hF1 hF2 hF3 hF4
  have hr1 : ‖ψ r‖ ≤ 1 := by rw [norm_algebraMap_zp]; exact PadicInt.norm_le_one _
  have hfr : (f.map ψ).eval (ψ r) = 0 := by rw [eval_map, eval₂_hom, hr, map_zero]
  have heven := (hK1 (ψ r) hr1 0 (by rw [hfr]; ring)).1 (by rw [norm_zero]; exact zero_lt_one)
  obtain ⟨d', hd'⟩ := heven
  have hcard : W.natDegree = (U.roots.filter fun α => ‖α - ψ r‖ < 1).card := by
    rw [← card_roots_map_eq hW.monic, hWr, Multiset.card_map]
  have hWd : W.natDegree = 2 * d' := by rw [hcard, hd']; ring
  have hS := wdisc_spec_input hp2 hU0c hW hWd hG
  rw [hrζ] at hS
  exact ⟨r, U0, W, h, d', hrζ, hr, hu, hU0c, hU0, hW, hh, hG, hWd, hS.1, hS.2, by rw [← hcard, hWd], hWr⟩

lemma reflect_norm {R : Type*} [CommRing R] {A B f : R[X]} {g K : ℕ} (hK : g + 1 ≤ K)
    (hA : A.natDegree ≤ K) (hB : B.natDegree ≤ K - (g + 1)) (hf : f.natDegree ≤ 2 * g + 2) :
    (A.reflect K) ^ 2 - (B.reflect (K - (g + 1))) ^ 2 * f.reflect (2 * g + 2) =
      (A ^ 2 - B ^ 2 * f).reflect (2 * K) := by
  have h1 : (A.reflect K) ^ 2 = (A ^ 2).reflect (2 * K) := by
    rw [pow_two, pow_two, show 2 * K = K + K by ring, reflect_mul _ _ hA hA]
  have h2 : (B.reflect (K - (g + 1))) ^ 2 * f.reflect (2 * g + 2) = (B ^ 2 * f).reflect (2 * K) := by
    rw [pow_two, pow_two, show 2 * K = (K - (g + 1) + (K - (g + 1))) + (2 * g + 2) by omega,
      reflect_mul _ _ (natDegree_mul_le.trans (by omega)) hf, reflect_mul _ _ hB hB]
  rw [h1, h2, reflect_sub]

/-- **Phase 1 at `∞`** (the Weierstrass disc `z = 0` of the reflected model). -/
theorem inf_phase1 {g : ℕ} {f A B : ℤ_[p][X]} (hfdeg : f.natDegree = 2 * g + 1)
    (hflc : IsUnit f.leadingCoeff) (hQ : (A ^ 2 - B ^ 2 * f).map red ≠ 0) {K : ℕ} (hK : g + 1 ≤ K)
    (hA : A.natDegree ≤ K) (hB : B.natDegree ≤ K - (g + 1)) {U V : 𝕂[X]} (hU : U.Monic)
    (hV : V.natDegree ≤ g + 1) {N : ℕ} (hN : 1 ≤ N) (hUK : N * U.natDegree = 2 * K) {κ : 𝕂} (hκ : κ ≠ 0)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) :
    ∃ (U0 : PowerSeries ℤ_[p]) (W : ℤ_[p][X]) (h : PowerSeries ℤ_[p]),
      IsUnit (PowerSeries.constantCoeff U0) ∧
      aeval (PowerSeries.C 0 + PowerSeries.X * U0) (f.reflect (2 * g + 2)) = PowerSeries.X ∧
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit h ∧
      aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U0)) (A.reflect K) +
        PowerSeries.X * aeval (E2 (PowerSeries.C 0 + PowerSeries.X * U0)) (B.reflect (K - (g + 1))) =
          ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h ∧
      (W.map ψ).roots = ((C (U.reverse.leadingCoeff)⁻¹ * U.reverse).roots.filter
        fun z => ‖z - ψ 0‖ < 1).map (V.reflect (g + 1)).eval ∧
      (f.reflect (2 * g + 2)).eval 0 = 0 ∧ IsUnit ((f.reflect (2 * g + 2)).derivative.eval 0) ∧
      (∀ z ∈ (C (U.reverse.leadingCoeff)⁻¹ * U.reverse).roots,
        (V.reflect (g + 1)).eval z ^ 2 = ((f.reflect (2 * g + 2)).map ψ).eval z) := by
  have hf2 : f.natDegree ≤ 2 * g + 2 := by omega
  obtain ⟨hUr, ⟨κ', hκ', hF1'⟩, hF2', hF3', hF4'⟩ := reflected_facts (A := A.map ψ) (B := B.map ψ)
    (f := f.map ψ) hK (natDegree_map_le.trans hA) (natDegree_map_le.trans hB)
    (natDegree_map_le.trans hf2) hV hU hUK hκ (by rw [← hF1]; simp) hF2 hF3 hF4
  simp only [reflect_map] at hF1' hF2' hF3' hF4'
  have hfr0 : (f.reflect (2 * g + 2)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero,
      coeff_eq_zero_of_natDegree_lt (by omega)]
  have hfr1 : IsUnit ((f.reflect (2 * g + 2)).derivative.eval 0) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect, revAt_le (by omega),
      show 2 * g + 2 - (0 + 1) = f.natDegree by omega, ← leadingCoeff]
    simpa using hflc
  obtain ⟨U0, hU0c, hU0⟩ := exists_wexp_aeval hfr0 hfr1
  have hQr : ((A.reflect K) ^ 2 - (B.reflect (K - (g + 1))) ^ 2 * f.reflect (2 * g + 2)).map red ≠ 0 := by
    rw [reflect_norm hK hA hB hf2, ← reflect_map]
    intro h0
    apply hQ
    rw [← reflect_reflect (N := 2 * K) (p := (A ^ 2 - B ^ 2 * f).map red), h0, reflect_zero]
  have hF1'' : ((A.reflect K) ^ 2 - (B.reflect (K - (g + 1))) ^ 2 * f.reflect (2 * g + 2)).map ψ =
      C κ' * (C (U.reverse.leadingCoeff)⁻¹ * U.reverse) ^ N := by
    rw [← hF1']; simp
  obtain ⟨W, h, hW, hh, hG, hWr⟩ := wdisc_pkg hQr hfr0 hfr1 hU0 hU0c hUr hκ' hN hF1'' hF2' hF3' hF4'
  exact ⟨U0, W, h, hU0c, hU0, hW, hh, hG, hWr, hfr0, hfr1, hF4'⟩

end Risch.JacK
