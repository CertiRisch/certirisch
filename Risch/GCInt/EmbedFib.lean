import Risch.GCInt.Embed

/-!
# ADR 0032 stage GI3: the family's embeddings at a witnessed fibre (bad fibres and `∞`)

For a fibre check `checkFibre D Bd fw` (`D = C` at a listed finite fibre, `D = C.atInf` at S9's fibre
at infinity, related by `Φ : FF C ≃ FF D`) and a witnessed place `i` of it, a root `θ` of `μᵢ` and an
`eᵢ`-th root of unity `ζ`: the embedding `σ = lsub(λζ, k) ∘ φ_{i,θ}` of `L`, where
`φ_{i,θ} ∘ toFF = ρ_θ ∘ εᵢ ∘ Φ`. This file: the values of such embeddings on the integral elements
of `FF D` (coefficients `0` and `k`), and the count of roots of unity.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp

local notation "tp" => CPolynomial.toPoly

/-- In characteristic `0`, an algebraically closed field has `e` distinct `e`-th roots of unity. -/
lemma card_nthRootsFinset_one {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {e : ℕ} (he : 0 < e) :
    (nthRootsFinset e (1 : K)).card = e := by
  classical
  have hsep : (X ^ e - C (1 : K)).Separable :=
    separable_X_pow_sub_C (1 : K) (by exact_mod_cast he.ne') one_ne_zero
  rw [nthRootsFinset, Multiset.toFinset_card_of_nodup (by
      rw [nthRoots]; exact nodup_roots hsep), nthRoots, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_X_pow_sub_C]

section Values

variable {Ck : Type*} [Field Ck] [CharZero Ck] {D : Curve} [Fact (Irreducible D.toPolyK)] {w : PlaceW}
  [Fact (Irreducible (tp w.μ))] {ε : FF D →+* LaurentSeries (Kμ w.μ)}
  (hε : IsExpansion D w (RingEquiv.refl _) ε)

/-- `lsub(l, k) ∘ ρ ∘ ε` on an integral element: coefficient `0`. -/
lemma val_coeff_zero (ρ : Kμ w.μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (z : OC D) :
    (lsub l hl k hk (lmap ρ (ε z.1))).coeff 0 = ρ (PowerSeries.constantCoeff (sigmaW hε z)) := by
  have hz : ε z.1 = HahnSeries.ofPowerSeries ℤ _ (sigmaW hε z) := (ofPS_sigma _ _ _ z).symm
  rw [hz, show (0 : ℤ) = (k : ℤ) * 0 by ring, lsub_coeff_mul, zpow_zero, one_mul, lmap_coeff,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Coefficient `k` (the image of `t`'s coefficient). -/
lemma val_coeff_k (ρ : Kμ w.μ →+* Ck) (l : Ck) (hl : l ≠ 0) (k : ℕ) (hk : 0 < k) (z : OC D) :
    (lsub l hl k hk (lmap ρ (ε z.1))).coeff k = l * ρ (PowerSeries.coeff 1 (sigmaW hε z)) := by
  have hz : ε z.1 = HahnSeries.ofPowerSeries ℤ _ (sigmaW hε z) := (ofPS_sigma _ _ _ z).symm
  rw [hz, show ((k : ℕ) : ℤ) = (k : ℤ) * 1 by ring, lsub_coeff_mul, zpow_one, lmap_coeff,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]

end Values

end Risch.GCInt
