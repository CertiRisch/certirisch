import Risch.JacK.InfOut
import Risch.JacK.Phase1
import Risch.JacK.Phase1C
import Risch.JacK.GlobalSpec
import Risch.JacK.O2Out

/-!
# ADR 0027 K5 (T8): a centre's existence package

For each kind of centre `ζ ∈ F_p` (rational pair, Weierstrass, conjugate pair): Lemma S's summary
(the centre `z`, the exponent `e`, the monic pole factor `G ≡ (x − ζ)^e`, the divisibility and the
count `N·#(disc) = 2e`), and for any `(a, A₁, B₁)` from Lemma S and any cofactor `Wo` with `Wo(z)` a
unit, a `CentreOut` at `z`.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

open Risch.Jac.Padic (sh Dx)

lemma exists_inv_of_unit_const {S : PowerSeries ℤ_[p]} (h : IsUnit (PowerSeries.constantCoeff S)) :
    ∃ Si : PowerSeries ℤ_[p], S * Si = 1 := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.2 h
  exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv]⟩

lemma Dx_map_red_pow {V : ℤ_[p][X]} (hV : V.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (c : ℤ_[p]) (N : ℕ) : (Dx c (V ^ N)).map red = (X - C (red c)) ^ (N * V.natDegree) := by
  rw [Dx, map_comp, Polynomial.map_pow, map_red_dist hV, Polynomial.map_sub, map_X, map_C, ← pow_mul,
    pow_comp, X_comp, mul_comm]

lemma Dx_monic {V : ℤ_[p][X]} (hV : V.Monic) (c : ℤ_[p]) (N : ℕ) : (Dx c (V ^ N)).Monic :=
  Risch.Jac.Padic.Dx_monic (hV.pow N)

/-- **A rational pair centre**: Lemma S's summary and its `CentreOut` for any cofactor. -/
theorem pair_centre_exists (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0)
    {N g : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hK1 : K1Pattern (f.map ψ) U V) {ζ b : ZMod p} (hb0 : b ≠ 0) (hb : b ^ 2 = (f.map red).eval ζ) :
    ∃ (z : ℤ_[p]) (e : ℕ) (G : ℤ_[p][X]), red z = ζ ∧ G.Monic ∧ G.map red = (X - C ζ) ^ e ∧
      (X - C ζ) ^ e ∣ A.map red ∧ (X - C ζ) ^ e ∣ B.map red ∧
      N * (U.roots.filter fun α => ‖α - ψ z‖ < 1).card = 2 * e ∧
      ∀ (a : ℤ_[p]) (A₁ B₁ Wo : ℤ_[p][X]), IsUnit a → A = C a * (G * Wo) + C (p : ℤ_[p]) * A₁ →
        B = C (p : ℤ_[p]) * B₁ → IsUnit (Wo.eval z) →
        ∃ co : CentreOut f A₁ B₁ a N g U G Wo, co.z0 = z := by
  obtain ⟨c, Y, W, V', h, h', hc, hY, hYu, hW, hV', hh, hh', hG, hGm, hWV, hdA, hdB, hcount, hWr, hVr⟩ :=
    pair_phase1 hp2 hf hAB hU hκ hN hF1 hF2 hF3 hF4 hK1 hb0 hb
  refine ⟨c, N * W.natDegree, Dx c (V' ^ N), hc, Dx_monic hV'.monic c N,
    by rw [Dx_map_red_pow hV', hc, hWV], hdA, hdB, by rw [hcount]; ring, ?_⟩
  intro a A₁ B₁ Wo ha hA hB hWo
  obtain ⟨Yinv, hYi⟩ := exists_inv_of_unit_const hYu
  obtain ⟨hinv, hhi⟩ := (PowerSeries.isUnit_iff_constantCoeff.1 hh) |> fun h => exists_inv_of_unit_const h
  obtain ⟨Wi, hWi⟩ := exists_inv_of_unit_const (S := sh c Wo) (by rw [sh_constantCoeff]; exact hWo)
  exact ⟨pairOut hp2 (Den := Dx c (V' ^ N) * Wo) (k := W.natDegree) hY hYi hYu hW hV' rfl hWV.symm
    ha hA hB rfl hWi hhi hG hGm hWr hVr hcount, rfl⟩

lemma constantCoeff_aeval_C_add {R : Type*} [CommRing R] (r : R) (U0 : PowerSeries R) (P : R[X]) :
    PowerSeries.constantCoeff (aeval (PowerSeries.C r + PowerSeries.X * U0) P) = P.eval r := by
  rw [aeval_def, eval₂_eq_sum_range, map_sum, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_mul, map_pow]

/-- **A Weierstrass centre** (its disc nonempty). -/
theorem wdisc_centre_exists (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hfodd : Odd (f.map ψ).natDegree) (hsq : Squarefree (f.map red))
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0)
    {N g : ℕ} (hN : 1 ≤ N) (hUV : U ∣ f.map ψ - V ^ 2)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    (hK1 : K1Pattern (f.map ψ) U V) {ζ : ZMod p} (hζ : (f.map red).eval ζ = 0)
    (hne : ∀ c : ℤ_[p], red c = ζ → ∃ α ∈ U.roots, ‖α - ψ c‖ < 1) :
    ∃ (z : ℤ_[p]) (e : ℕ) (G : ℤ_[p][X]), red z = ζ ∧ G.Monic ∧ G.map red = (X - C ζ) ^ e ∧
      (X - C ζ) ^ e ∣ A.map red ∧ (X - C ζ) ^ e ∣ B.map red ∧
      N * (U.roots.filter fun α => ‖α - ψ z‖ < 1).card = 2 * e ∧
      ∀ (a : ℤ_[p]) (A₁ B₁ Wo : ℤ_[p][X]), IsUnit a → A = C a * (G * Wo) + C (p : ℤ_[p]) * A₁ →
        B = C (p : ℤ_[p]) * B₁ → IsUnit (Wo.eval z) →
        ∃ co : CentreOut f A₁ B₁ a N g U G Wo, co.z0 = z := by
  obtain ⟨r, U0, W, h, d', hr, hfr, hu, hU0c, hU0, hW, hh, hG, hWd, hdA, hdB, hcount, hWr⟩ :=
    wdisc_phase1 hf hsq hAB hU hκ hN hp2 hF1 hF2 hF3 hF4 hK1 hζ
  have hd' : 1 ≤ d' := by
    obtain ⟨α, hα, hαr⟩ := hne r hr
    have : 0 < (U.roots.filter fun α => ‖α - ψ r‖ < 1).card :=
      Multiset.card_pos_iff_exists_mem.2 ⟨α, Multiset.mem_filter.2 ⟨hα, hαr⟩⟩
    omega
  refine ⟨r, N * d', (X - C r) ^ (N * d'), hr, (monic_X_sub_C r).pow _,
    by rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hr], hdA, hdB, by rw [hcount]; ring, ?_⟩
  intro a A₁ B₁ Wo ha hA hB hWo
  obtain ⟨U0inv, hU0i⟩ := exists_inv_of_unit_const hU0c
  obtain ⟨hinv, hhi⟩ := exists_inv_of_unit_const (PowerSeries.isUnit_iff_constantCoeff.1 hh)
  obtain ⟨Woinv, hWoi⟩ := exists_inv_of_unit_const (S := aeval (PowerSeries.C r + PowerSeries.X * U0) Wo)
    (by rw [constantCoeff_aeval_C_add]; exact hWo)
  exact ⟨wdiscOut (g := g) hp2 hN hd' hfodd hu hU hUV hF4 hU0 hU0c hW hWd ha hU0i hWoi hhi hA hB hG
    hWr hcount, rfl⟩

lemma exists_inv_of_isUnit_ps {R : Type*} [CommRing R] {S : PowerSeries R} (h : IsUnit S) :
    ∃ Si : PowerSeries R, S * Si = 1 := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨↑u⁻¹, Units.mul_inv u⟩

/-- **A conjugate pair centre.** -/
theorem conj_centre_exists (hp2 : p ≠ 2) {f A B : ℤ_[p][X]}
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0)
    {N g : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) {ζ : ZMod p}
    (hne : (f.map red).eval ζ ≠ 0) (hns : ¬ IsSquare ((f.map red).eval ζ)) :
    ∃ (z : ℤ_[p]) (e : ℕ) (G : ℤ_[p][X]), red z = ζ ∧ G.Monic ∧ G.map red = (X - C ζ) ^ e ∧
      (X - C ζ) ^ e ∣ A.map red ∧ (X - C ζ) ^ e ∣ B.map red ∧
      N * (U.roots.filter fun α => ‖α - ψ z‖ < 1).card = 2 * e ∧
      ∀ (a : ℤ_[p]) (A₁ B₁ Wo : ℤ_[p][X]), IsUnit a → A = C a * (G * Wo) + C (p : ℤ_[p]) * A₁ →
        B = C (p : ℤ_[p]) * B₁ → IsUnit (Wo.eval z) →
        ∃ co : CentreOut f A₁ B₁ a N g U G Wo, co.z0 = z := by
  obtain ⟨c, Q, Y₀, W, h, h', hc, ha', hY, hY0, hW, hh, hh', hG, hGm, hdA, hdB, hcount, hWr, hVr⟩ :=
    O2.conj_phase1 hp2 hAB hU hκ hN hF1 hF2 hF3 hF4 hne hns
  refine ⟨c, N * W.natDegree, (X - C c) ^ (N * W.natDegree), hc, (monic_X_sub_C c).pow _,
    by rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hc], hdA, hdB, by rw [hcount]; ring, ?_⟩
  intro a A₁ B₁ Wo ha hA hB hWo
  obtain ⟨Y₀inv, hY₀i⟩ := exists_inv_of_unit_const (S := Y₀) (by rw [hY0]; exact isUnit_one)
  obtain ⟨sinv, hsi⟩ : ∃ sinv : Q.R, Q.sR * sinv = 1 := by
    obtain ⟨u, hu⟩ := O2.isUnit_sR (Q := Q); exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv]⟩
  obtain ⟨hinv, hhi⟩ := exists_inv_of_isUnit_ps hh
  obtain ⟨hinv', hhi'⟩ := exists_inv_of_isUnit_ps hh'
  obtain ⟨Woinv, hWoi⟩ := exists_inv_of_unit_const (S := sh c Wo) (by rw [sh_constantCoeff]; exact hWo)
  exact ⟨O2.conjOut (g := g) hp2 hY hY₀i hsi hW ha hA hB rfl hWoi hhi hhi' hG hGm hWr hVr hcount, rfl⟩

lemma natDegree_le_of_eq_add {A Den A₁ : ℤ_[p][X]} {a : ℤ_[p]} {K : ℕ}
    (hA : A.natDegree ≤ K) (hD : Den.natDegree ≤ K)
    (h : A = C a * Den + C (p : ℤ_[p]) * A₁) : A₁.natDegree ≤ K := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : C (p : ℤ_[p]) * A₁ = A - C a * Den := by rw [h]; ring
  have := congrArg natDegree e
  rw [natDegree_C_mul hp0] at this
  rw [this]
  exact (natDegree_sub_le _ _).trans (max_le hA (natDegree_C_mul_le _ _ |>.trans hD))

/-- **The disc at `∞`'s package.** -/
theorem inf_exists (hp2 : p ≠ 2) {g : ℕ} (hg : 1 ≤ g) {f A B : ℤ_[p][X]}
    (hfdeg : f.natDegree = 2 * g + 1) (hflc : IsUnit f.leadingCoeff)
    (hQ : (A ^ 2 - B ^ 2 * f).map red ≠ 0) {K : ℕ} (hK : g + 1 ≤ K)
    (hA : A.natDegree ≤ K) (hB : B.natDegree ≤ K - (g + 1)) {U V : 𝕂[X]} (hU : U.Monic)
    (hV : V.natDegree ≤ g + 1) {N : ℕ} (hN : 1 ≤ N) (hUK : N * U.natDegree = 2 * K) {κ : 𝕂} (hκ : κ ≠ 0)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    {a : ℤ_[p]} {A₁ B₁ Den : ℤ_[p][X]} (ha : IsUnit a)
    (hAeq : A = C a * Den + C (p : ℤ_[p]) * A₁) (hBeq : B = C (p : ℤ_[p]) * B₁) (hDen : Den.Monic)
    (hDle : Den.natDegree ≤ K)
    (hDK : 2 * (K - Den.natDegree) = N * (U.roots.filter fun α => 1 < ‖α‖).card) :
    Nonempty (InfOut f A₁ B₁ a N g U Den) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hA₁ := natDegree_le_of_eq_add hA hDle hAeq
  have hB₁ : B₁.natDegree ≤ K - (g + 1) := by
    rw [hBeq, natDegree_C_mul hp0] at hB; exact hB
  have hf : f.natDegree ≤ 2 * g + 2 := by omega
  by_cases h0 : (U.roots.filter fun α => 1 < ‖α‖) = 0
  · have hDK' : Den.natDegree = K := by rw [h0, Multiset.card_zero, mul_zero] at hDK; omega
    exact ⟨infOutTrivial hK hA₁ hB₁ hf hDen hDK' h0⟩
  · obtain ⟨U0, W, h, hU0c, hU0, hW, hh, hG, hWr, hfs0, hfs1, hF4r⟩ :=
      inf_phase1 hfdeg hflc hQ hK hA hB hU hV hN hUK hκ hF1 hF2 hF3 hF4
    have hWdeg : W.natDegree = (U.roots.filter fun α => 1 < ‖α‖).card := by
      rw [← card_roots_map_eq hW.monic, hWr, Multiset.card_map, filter_reverse_roots hU, Multiset.card_map]
    have hpos : 0 < (U.roots.filter fun α => 1 < ‖α‖).card := Multiset.card_pos.2 h0
    have hKD : Den.natDegree < K := by
      by_contra hc
      have : K - Den.natDegree = 0 := by omega
      rw [this] at hDK
      have := Nat.mul_pos (by omega : 0 < N) hpos
      omega
    obtain ⟨U', hUi⟩ := exists_inv_of_unit_const hU0c
    obtain ⟨hinv, hhi⟩ := exists_inv_of_unit_const (PowerSeries.isUnit_iff_constantCoeff.1 hh)
    obtain ⟨Wi, hWi⟩ := exists_inv_of_unit_const (S := aeval (PowerSeries.C 0 + PowerSeries.X * U0)
      (Den.reflect Den.natDegree)) (by
        rw [constantCoeff_aeval_C_add, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _),
          Nat.sub_zero, hDen.coeff_natDegree]; exact isUnit_one)
    exact ⟨infOut hp2 hg hf hK hA₁ hB₁ hDen hKD (by rw [hDK, hWdeg]) hU0 hU0c hUi hWi hW ha hhi hAeq hBeq
      hG hfs0 hfs1 hU hF4r hWr⟩

end Risch.JacK
