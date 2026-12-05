import Risch.AlgC.M3.AuxBranch3
import Risch.GC.K.Band
import Risch.AlgC.M1.OrdRedConv
import Risch.AlgC.M3.RiemInf3
import Risch.AlgC.M3.InfRows3

/-!
# ADR 0060 stage S5a: what `condInfMono`'s rows say (§11q; for `prinOfK3`'s completeness)

**Cyclic-specific.** The rows of a place at infinity (`μ`, `θ`) in `prinOf3`/`prinOfK3`:
* `resCoords_zero_iff`, `ev_eq_zero_iff_root`: all `θ`-coordinates of `a` vanish iff `a ≡ 0 mod μ` iff `a` vanishes at
  one (any) root `τ` of `μ^σ` (`μ` irreducible);
* `resCoords_lin`: the coordinates are linear.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- All coordinates vanish iff the residue is zero (`μ` monic). -/
lemma resCoords_zero_iff {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (a : Poly K) :
    (∀ q, (resCoords μ a).getD q 0 = 0) ↔ ev μ a = 0 := by
  rw [← Risch.GC.K.ev_nred hμ, Risch.GC.K.ev_nred_eq_zero hμ]
  constructor
  · intro h
    apply CPolynomial.toPoly_injective
    rw [CPolynomial.toPoly_zero]
    ext q
    rw [Polynomial.coeff_zero]
    by_cases hq : q < μ.natDegree
    · have := h q
      rw [Risch.GC.K.resCoords_getD, if_pos hq] at this
      exact this
    · by_cases h0 : CPolynomial.toPoly (nred μ a) = 0
      · rw [h0, Polynomial.coeff_zero]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hlt : (CPolynomial.toPoly (nred μ a)).degree < (CPolynomial.toPoly μ).degree := by
          rw [nred, Risch.GC.toPoly_mod_monic hμ]; exact EuclideanDomain.mod_lt _ hμ.ne_zero
        rw [CPolynomial.natDegree_toPoly] at hq
        have := Polynomial.natDegree_lt_natDegree h0 hlt
        omega
  · intro h q
    rw [Risch.GC.K.resCoords_getD, h, CPolynomial.toPoly_zero]
    split_ifs <;> simp

/-- `a ≡ 0 mod μ` iff `a` vanishes at a root `τ` of `μ^σ` (`μ` irreducible: `K[z]/(μ)` is a field). -/
lemma ev_eq_zero_iff_root {L : Type*} [Field L] {μ : Poly K} [Fact (Irreducible (CPolynomial.toPoly μ))]
    (σ : K →+* L) (τ : L) (hτ : (CPolynomial.toPoly μ).eval₂ σ τ = 0) (a : Poly K) :
    ev μ a = 0 ↔ evK σ τ a = 0 := by
  have hlift : ∀ b : Poly K, AdjoinRoot.lift σ τ hτ (ev μ b) = evK σ τ b := fun b => by
    rw [Risch.GC.K.ev_apply, AdjoinRoot.lift_mk, evK_apply]
  constructor
  · intro h; rw [← hlift, h, map_zero]
  · intro h
    rw [← hlift] at h
    exact (map_eq_zero_iff _ (AdjoinRoot.lift σ τ hτ).injective).1 h

/-- The coordinates are linear. -/
lemma resCoords_lin {μ : Poly K} (hμ : (CPolynomial.toPoly μ).Monic) (x : K) (a b : Poly K) (q : ℕ) :
    (resCoords μ (CPolynomial.C x * a + b)).getD q 0 =
      x * (resCoords μ a).getD q 0 + (resCoords μ b).getD q 0 := by
  rw [Risch.GC.K.resCoords_getD, Risch.GC.K.resCoords_getD, Risch.GC.K.resCoords_getD]
  split_ifs
  · have hm : ∀ P : K[X], P % CPolynomial.toPoly μ = P %ₘ CPolynomial.toPoly μ := fun P => by
      rw [Polynomial.mod_def, hμ.leadingCoeff, inv_one, Polynomial.C_1, mul_one]
    rw [nred, nred, nred, Risch.GC.toPoly_mod_monic hμ, Risch.GC.toPoly_mod_monic hμ,
      Risch.GC.toPoly_mod_monic hμ, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      hm, hm, hm, Polynomial.add_modByMonic, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
      Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  · ring

section Series

variable {L : Type*} [Field L]

/-- The series of the monomial `xˡyᵏ` on piece `r` (`condInfMono`'s `ser`). -/
def serInf (e β M cr r : ℕ) (μ : Poly K) (Wser : List (Poly K)) (kk l : ℕ) : List (Poly K) :=
  if kk % e = r then
    kMul cr μ ((List.range cr).map fun i => if i = (M - β * r) / e - β * (kk / e) - l then 1 else 0)
      (kPow cr μ Wser (kk / e))
  else (List.range cr).map fun _ => 0

/-- **A column's series at a root**: `X^{A_r − β·(k/e) − l}·W^{k/e}` on its piece, `0` off it. -/
lemma serInf_spec (φ : Poly K →+* L) (μ : Poly K) (hμ : (CPolynomial.toPoly μ).Monic) (hφ : φ μ = 0)
    (e β M cr r : ℕ) (Wser : List (Poly K)) (W : PowerSeries L)
    (hW : ∀ j < cr, φ (Wser.getD j 0) = PowerSeries.coeff j W) (kk l : ℕ) :
    ∀ i < cr, φ ((serInf e β M cr r μ Wser kk l).getD i 0) =
      if kk % e = r then PowerSeries.coeff i (PowerSeries.X ^ ((M - β * r) / e - β * (kk / e) - l) * W ^ (kk / e))
      else 0 := by
  intro i hi
  unfold serInf
  split_ifs with h
  · rw [kMul_spec φ μ hμ hφ cr _ _ i hi]
    refine Risch.AlgC.M1.coeff_mul_congr cr (fun j hj => ?_) (fun j hj => ?_) i hi
    · rw [coeff_kSer, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
        PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    · rw [coeff_kSer, kPow_spec φ μ hμ hφ cr _ _ j hj]
      exact Risch.AlgC.M1.coeff_pow_congr cr (fun j' hj' => by rw [coeff_kSer, hW j' hj']) _ j hj
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, map_zero]

/-- **The pieces of `b = bVecL us x` as a sum over the unknowns** (power series): on piece `r`,
`Σ_m piece_m·W^m = Σ_{k_c ≡ r} x_c·X^{A_r − β·(k_c/e) − l_c}·W^{k_c/e}` (the weight bound). -/
lemma pieces_eq_sum (n e g β M r : ℕ) (heg : e * g = n) (he : 0 < e) (hr : r < e) (us : List (ℕ × ℕ))
    (hU : ∀ kl ∈ us, kl.1 < n ∧ e * kl.2 + β * kl.1 ≤ M) (y : Fin us.length → L) (W : PowerSeries L) :
    ∑ m : Fin g, ((pieceK n e g β M (Risch.AlgC.M1.bVecL n us y) r m : L[X]) : PowerSeries L) * W ^ (m : ℕ) =
      ∑ c : Fin us.length, if (us.get c).1 % e = r then
        PowerSeries.C (y c) * PowerSeries.X ^ ((M - β * r) / e - β * ((us.get c).1 / e) - (us.get c).2) *
          W ^ ((us.get c).1 / e) else 0 := by
  classical
  -- each piece, as a sum over the unknowns
  have hpiece : ∀ m : Fin g, ((pieceK n e g β M (Risch.AlgC.M1.bVecL n us y) r m : L[X]) : PowerSeries L) =
      ∑ c : Fin us.length, if (us.get c).1 = r + e * m then
        PowerSeries.C (y c) * PowerSeries.X ^ ((M - β * r) / e - β * m - (us.get c).2) else 0 := by
    intro m
    simp only [pieceK]
    split_ifs with hk
    · rw [Risch.AlgC.M1.bVecL, reflect_finset_sum]
      rw [show ∀ (t : Finset (Fin us.length)) (F : Fin us.length → L[X]),
          ((∑ c ∈ t, F c : L[X]) : PowerSeries L) = ∑ c ∈ t, ((F c : L[X]) : PowerSeries L) from
        fun t F => map_sum (Polynomial.coeToPowerSeries.ringHom (R := L)) F t]
      refine Finset.sum_congr rfl fun c _ => ?_
      obtain ⟨hkn, hw⟩ := hU _ (List.get_mem us c)
      by_cases hkr : (us.get c).1 = r + e * m
      · simp only [Fin.val_mk] at hkr ⊢
        rw [if_pos hkr, if_pos hkr, reflect_C_mul_X_pow]
        have hle : (us.get c).2 + β * m ≤ (M - β * r) / e := by
          rw [Nat.le_div_iff_mul_le he]
          have : ((us.get c).2 + β * m) * e = e * (us.get c).2 + β * (e * m) := by ring
          rw [hkr, Nat.mul_add] at hw
          omega
        rw [revAt_le (by omega), Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      · simp only [Fin.val_mk] at hkr ⊢
        rw [if_neg hkr, if_neg hkr, reflect_zero, Polynomial.coe_zero]
    · rw [Polynomial.coe_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      intro h
      obtain ⟨hkn, -⟩ := hU _ (List.get_mem us c)
      exact hk (h ▸ hkn)
  simp_rw [hpiece, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨hkn, -⟩ := hU _ (List.get_mem us c)
  by_cases hmod : (us.get c).1 % e = r
  · rw [if_pos hmod]
    have hdiv : (us.get c).1 / e < g := by
      rw [Nat.div_lt_iff_lt_mul he]; rw [← heg] at hkn; linarith
    rw [Finset.sum_eq_single ⟨(us.get c).1 / e, hdiv⟩]
    · have hk : (us.get c).1 = r + e * ((us.get c).1 / e) := by
        have := Nat.div_add_mod (us.get c).1 e; rw [hmod] at this; omega
      simp only [Fin.val_mk]
      rw [if_pos hk]
    · intro m _ hm
      rw [if_neg, zero_mul]
      intro h
      apply hm
      apply Fin.ext
      simp only [Fin.val_mk]
      rw [h, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hr, zero_add]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hmod]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg, zero_mul]
    intro h
    apply hmod
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

end Series

end Risch.AlgC.M3
