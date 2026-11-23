import Risch.AlgC.M1.FibreDefs

/-!
# ADR 0054 stage M1c: root series over a residue field `ℚ[z]/(μ)`

`invModP μ a` is `a⁻¹` in `Kμ μ` (`ev_invModP`, `μ` monic irreducible), `powK` reads `[tᴷ] Sⁿ`
(`ev_powK`), and `rootSer μ n s0 G` gives the root series `Ŝ` with `Ŝⁿ = G`, `Ŝ(0) = s0`
(`rootSer_pow`): P3's `rootC_pow`, over `Kμ μ` instead of `ℚ`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Polynomial

local notation "tp" => CPolynomial.toPoly

variable {μ : PQ}

lemma ev_self (μ : PQ) : ev μ μ = 0 := by rw [ev_apply]; exact AdjoinRoot.mk_self

lemma ev_mod (hμ : (tp μ).Monic) (a : PQ) : ev μ (a % μ) = ev μ a := ev_nred hμ a

/-- **`invModP` inverts** in `Kμ μ`. -/
lemma ev_invModP (hμ : (tp μ).Monic) (hirr : Irreducible (tp μ)) {a : PQ} (ha : ev μ a ≠ 0) :
    ev μ (invModP μ a) * ev μ a = 1 := by
  classical
  have hamod : ev μ (a % μ) = ev μ a := ev_nred hμ a
  unfold invModP
  generalize hbdef : a % μ = b at hamod ⊢
  have hb := CPolynomial.normXgcd_bezout b μ 0
  simp only [CPolynomial.Bezout] at hb
  have hg := CPolynomial.normXgcd_fst_toPoly b μ
  generalize CPolynomial.normXgcd b μ 0 = r at hb hg ⊢
  have hr1 : r.1 = 1 := by
    apply CPolynomial.toPoly_injective
    rw [hg, CPolynomial.toPoly_one]
    have hGμ : EuclideanDomain.gcd (tp b) (tp μ) ∣ tp μ := EuclideanDomain.gcd_dvd_right _ _
    rcases hirr.dvd_iff.1 hGμ with hu | hass
    · exact normalize_eq_one.2 hu
    · exfalso
      have h1 : tp μ ∣ tp b := hass.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      apply ha
      rw [← hamod, ev_apply]
      exact AdjoinRoot.mk_eq_zero.2 h1
  dsimp only
  rw [hr1, beq_self_eq_true, if_pos rfl]
  erw [ev_nred hμ]
  rw [← hamod]
  have h := congrArg (ev μ) hb
  rw [hr1, map_one, map_add, map_mul, map_mul, ev_self, mul_zero, add_zero] at h
  exact h.symm

/-- The series of a list of coefficients. -/
noncomputable def serOf (μ : PQ) (s : List PQ) : PowerSeries (Kμ μ) := PowerSeries.mk fun k => ev μ (lget s k)

lemma approx_serOf (T : ℕ) (s : List PQ) : Approx μ T s (serOf μ s) := fun k _ => by
  rw [serOf, PowerSeries.coeff_mk]

lemma approx_one' (T : ℕ) : Approx μ T [1] (1 : PowerSeries (Kμ μ)) := by
  intro k _
  rcases k with _ | k
  · simp [lget]
  · simp [lget, PowerSeries.coeff_one]

lemma approx_powFold (hμ : (tp μ).Monic) (s : List PQ) (K n : ℕ) :
    Approx μ (K + 1) ((List.range n).foldl (fun p _ => smul' μ (K + 1) p s) [1]) (serOf μ s ^ n) := by
  induction n with
  | zero => simpa using approx_one' (K + 1)
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact approx_smul' hμ le_rfl ih (approx_serOf _ s)

/-- **`powK` reads `[tᴷ]` of the `n`-th power.** -/
lemma ev_powK (hμ : (tp μ).Monic) (s : List PQ) (n K : ℕ) :
    ev μ (powK μ s n K) = PowerSeries.coeff K (serOf μ s ^ n) :=
  approx_powFold hμ s K n K (Nat.lt_succ_self K)

lemma length_rootSer (n : ℕ) (s0 : PQ) (G : ℕ → PQ) (K : ℕ) : (rootSer μ n s0 G K).length = K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [rootSer, ih]

lemma lget_rootSer_prefix (n : ℕ) (s0 : PQ) (G : ℕ → PQ) (j : ℕ) :
    ∀ K, j < K → lget (rootSer μ n s0 G K) j = lget (rootSer μ n s0 G (j + 1)) j := by
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hK with h | h
    · rw [← ih h]
      simp only [rootSer, lget]
      rw [List.getD_append _ _ _ _ (by rw [length_rootSer]; exact h)]
    · subst h; rfl

/-- The root's coefficients. -/
def rsC (μ : PQ) (n : ℕ) (s0 : PQ) (G : ℕ → PQ) (k : ℕ) : PQ := lget (rootSer μ n s0 G (k + 1)) k

lemma lget_rootSer (n : ℕ) (s0 : PQ) (G : ℕ → PQ) {K j : ℕ} (hj : j < K) :
    lget (rootSer μ n s0 G K) j = rsC μ n s0 G j := lget_rootSer_prefix n s0 G j K hj

lemma rsC_zero (n : ℕ) (s0 : PQ) (G : ℕ → PQ) : rsC μ n s0 G 0 = s0 % μ := by
  simp [rsC, rootSer, lget]

lemma rsC_succ (n : ℕ) (s0 : PQ) (G : ℕ → PQ) {K : ℕ} (hK : 1 ≤ K) :
    rsC μ n s0 G K = nred μ ((G K - powK μ (rootSer μ n s0 G K) n K) *
      invModP μ (pC (n : ℚ) * s0 ^ (n - 1))) := by
  simp only [rsC, rootSer, lget]
  rw [List.getD_append_right _ _ _ _ (by rw [length_rootSer]), length_rootSer, Nat.sub_self]
  simp [show K ≠ 0 by omega]

/-- The root series in `Kμ μ`. -/
noncomputable def rootPS (μ : PQ) (n : ℕ) (s0 : PQ) (G : ℕ → PQ) : PowerSeries (Kμ μ) :=
  PowerSeries.mk fun k => ev μ (rsC μ n s0 G k)

lemma rootPS_split (n : ℕ) (s0 : PQ) (G : ℕ → PQ) (K : ℕ) :
    rootPS μ n s0 G = serOf μ (rootSer μ n s0 G K) +
      PowerSeries.X ^ K * PowerSeries.mk fun j => ev μ (rsC μ n s0 G (j + K)) := by
  ext j
  rw [map_add, PowerSeries.coeff_X_pow_mul', rootPS, serOf, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hj : j < K
  · rw [lget_rootSer n s0 G hj, if_neg (by omega), add_zero]
  · rw [lget_eq_zero (by rw [length_rootSer]; omega), if_pos (by omega), PowerSeries.coeff_mk,
      Nat.sub_add_cancel (by omega), map_zero, zero_add]

/-- **The root series:** `Ŝⁿ = G` (`Ŝ(0) = s0`, `s0ⁿ = G 0`, `n·s0ⁿ⁻¹` invertible). -/
theorem rootPS_pow (hμ : (tp μ).Monic) (hirr : Irreducible (tp μ)) (n : ℕ) (s0 : PQ) (G : ℕ → PQ)
    (h0 : ev μ s0 ^ n = ev μ (G 0)) (hd : ev μ (pC (n : ℚ) * s0 ^ (n - 1)) ≠ 0) :
    rootPS μ n s0 G ^ n = PowerSeries.mk fun k => ev μ (G k) := by
  ext K
  rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      rootPS, PowerSeries.coeff_mk, rsC_zero, ev_mod hμ, h0]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (by simp [ev_pC]) hd
    · omega⟩
  set s := rootSer μ (m + 1) s0 G K with hs
  set R : PowerSeries (Kμ μ) := PowerSeries.mk fun j => ev μ (rsC μ (m + 1) s0 G (j + K)) with hR
  obtain ⟨Q, hQ⟩ := pow_add_eq_sq (serOf μ s) (PowerSeries.X ^ K * R) m
  rw [rootPS_split (m + 1) s0 G K, ← hs, ← hR, hQ, map_add, map_add]
  have hsq : PowerSeries.coeff K ((PowerSeries.X ^ K * R) ^ 2 * Q) = 0 := by
    rw [mul_pow, ← pow_mul, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hs0 : PowerSeries.constantCoeff (serOf μ s) = ev μ s0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, serOf, PowerSeries.coeff_mk,
      lget_rootSer _ _ _ hK, rsC_zero, ev_mod hμ]
  have h1 : PowerSeries.coeff K (((m : PowerSeries (Kμ μ)) + 1) * serOf μ s ^ m * (PowerSeries.X ^ K * R)) =
      ((m : Kμ μ) + 1) * ev μ s0 ^ m * ev μ (rsC μ (m + 1) s0 G K) := by
    rw [show ((m : PowerSeries (Kμ μ)) + 1) * serOf μ s ^ m * (PowerSeries.X ^ K * R) =
        PowerSeries.X ^ K * (((m : PowerSeries (Kμ μ)) + 1) * serOf μ s ^ m * R) by ring,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, map_pow, hs0, map_add, map_one, map_natCast, hR,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
  rw [hsq, h1, add_zero, ← ev_powK hμ, rsC_succ _ _ _ hK, ev_nred hμ, ← hs]
  have hinv := ev_invModP hμ hirr hd
  rw [map_mul, map_sub]
  simp only [Nat.add_sub_cancel, map_mul, map_pow, ev_pC, map_natCast] at hinv ⊢
  push_cast at hinv ⊢
  linear_combination (ev μ (G K) - ev μ (powK μ s (m + 1) K)) * hinv

end Risch.AlgC.M1
