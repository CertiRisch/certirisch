import Risch.Super.Sound
import Risch.Hyp.Exists

/-! # ADR 0019 S4: an independent model of `y³ = x² + 1` (review N-4)

The ADR 0019 reviewer's swapped-hyperelliptic model (`~/scratch/review-adr19/w/W.lean`, review
2026-11-11; copied with attribution, unchanged except for the namespace and the dropped mutant
parts): `y³ = x² + 1` is `v² = u³ − 1` with `x = v`, `y = u`. ADR 0011's H10 realization of
`v² = u³ − 1` (where `u′ = 1`), with its derivation rescaled so that `v′ = 1`, is a realization of
the tests' curve `Q2`. It is built without H10′ (`exists_supRealization`), so it checks H10′'s
non-vacuity independently, and H8′ then gives the honest certificate's meaning in it. -/

namespace Risch.Super.SwapModel
open Risch Risch.Run Risch.G0 Risch.Hyp Risch.Super Polynomial
open scoped Differential
local notation "X" => Lvl.x 0

abbrev K := AlgebraicClosure ℚ

set_option linter.unusedSectionVars false

section Model
variable {L : Type} [Field L] [Differential L] [Algebra K L]

lemma range_le (ρ : Lvl 0 →+* L) (A : IntermediateField K L) (hx : ρ X ∈ A) (g : Lvl 0) :
    ρ g ∈ A := by
  let φ : Lvl 0 ≃+* RatFunc ℚ := Frac.toRFEquiv
  let e : RatFunc ℚ →+* L := ρ.comp φ.symm.toRingHom
  have hφX : φ.symm RatFunc.X = X := φ.symm_apply_eq.2 toR0_x.symm
  have hS := subfield_top (A.toSubfield.comap e) (fun c => by
      change e (RatFunc.C c) ∈ A
      rw [eq_ratCast RatFunc.C c, map_ratCast]
      have := IntermediateField.algebraMap_mem A (c : K)
      rwa [map_ratCast] at this) (by
      change ρ (φ.symm RatFunc.X) ∈ A
      rw [hφX]; exact hx)
  have : φ g ∈ A.toSubfield.comap e := hS ▸ Subfield.mem_top _
  change ρ (φ.symm (φ g)) ∈ A at this
  rwa [RingEquiv.symm_apply_apply] at this

end Model

/-- `(1 + (4/3)·x²/(x² + 1))·y²`, which is `(x·y²)′` on `y³ = x² + 1`. -/
def src10 : XYExpr :=
  .mul (.add (.rat 1) (.mul (.rat (4/3)) (.mul (.pow .x 2) (.inv (.add (.pow .x 2) (.rat 1))))))
    (.pow .y 2)
def inp10 : SupInput := ⟨3, X ^ 2 + 1, src10, (toS 3 (X ^ 2 + 1) src10).getD []⟩
/-- The honest certificate: `h₂ = x`, `c₂ = 0`, `b₂ = 0`. -/
def cert10 : SupCert := ⟨1, -X / 2, [⟨0, .sol 0⟩, ⟨X, .sol 0⟩]⟩

abbrev hinp : HypInput := ⟨X ^ 3 - 1, .y, 0, 0⟩
abbrev hcert : HypCert := ⟨-1, X / 3, 0, .sol 0⟩
lemma hcurve : Risch.Hyp.checkCurve hinp hcert = true := by decide +kernel

section Swap
variable {L : Type} [Field L] [Differential L] [Algebra K L] (R : HypRealization hinp K L)

lemma swap_dy : 2 * R.y * R.y′ = 3 * R.ev X ^ 2 := by
  have h := congrArg (fun z => z′) R.rad
  have hx := R.x_deriv
  simp only [hinp, map_sub, map_pow, map_one, Derivation.leibniz_pow, Derivation.map_sub,
    Derivation.map_one_eq_zero, hx, smul_eq_mul] at h
  push_cast at h; linear_combination h

lemma swap_dy_ne : R.y′ ≠ 0 := fun h => by
  have h2 := swap_dy R
  rw [h, mul_zero] at h2
  have : R.ev X = 0 := by
    have : (3 : L) ≠ 0 := by
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
      norm_num
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 h2.symm).resolve_left this)
  have hx := R.x_deriv; rw [this, map_zero] at hx; exact zero_ne_one hx

lemma swap_transc : Transcendental K R.y := by
  intro halg
  have hint : IsIntegral K R.y := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K R.y hdeg
  apply swap_dy_ne R
  rw [← hc, R.const]

/-- The rescaled derivation `z ↦ z′ / v′`. -/
noncomputable def swapDiff : Differential L := ⟨(R.y′)⁻¹ • Differential.deriv⟩

lemma swapDiff_apply (z : L) : (swapDiff R).deriv z = (R.y′)⁻¹ * z′ := rfl

noncomputable def psiS : RatFunc K →+* L :=
  RatFunc.liftRingHom (Polynomial.aeval R.y).toRingHom fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hp ⊢
    exact fun h => swap_transc R ⟨_, hp, h⟩

lemma psiS_algebraMap (p : K[X]) :
    psiS R (algebraMap K[X] (RatFunc K) p) = Polynomial.aeval R.y p := by
  rw [psiS, ← div_one (algebraMap K[X] (RatFunc K) p), ← map_one (algebraMap K[X] _),
    RatFunc.liftRingHom_apply_div]
  simp

noncomputable def evS : Lvl 0 →+* L := (psiS R).comp iota

lemma evS_X : evS R X = R.y := by
  simp only [evS, RingHom.comp_apply, iota_x]
  rw [← RatFunc.algebraMap_X, psiS_algebraMap, aeval_X]

noncomputable def swapReal : @SupRealization inp10 K L _ _ (swapDiff R) _ :=
  @SupRealization.mk inp10 K L _ _ (swapDiff R) _ (evS R) (R.ev X)
    (by rw [swapDiff_apply, evS_X]; exact inv_mul_cancel₀ (swap_dy_ne R))
    (by
      have h := R.rad
      simp only [hinp, map_sub, map_pow, map_one] at h
      simp only [inp10, map_add, map_pow, map_one, evS_X]
      linear_combination -h)
    (fun c => by rw [swapDiff_apply, R.const, mul_zero])
    (fun z hz => by
      rw [swapDiff_apply] at hz
      exact R.constants z ((mul_eq_zero.1 hz).resolve_left (inv_ne_zero (swap_dy_ne R))))
    (by
      rw [eq_top_iff, ← R.gen, IntermediateField.adjoin_le_iff]
      rintro z (⟨g, rfl⟩ | hz)
      · apply range_le
        apply IntermediateField.subset_adjoin
        right; rfl
      · rw [Set.mem_singleton_iff.1 hz, ← evS_X R]
        apply IntermediateField.subset_adjoin
        left; exact ⟨X, rfl⟩)

end Swap

theorem m10_model : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra K L),
    Nonempty (SupRealization inp10 K L) := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ := exists_hypRealization hcurve K
  exact ⟨L, i1, swapDiff R, i3, ⟨swapReal R⟩⟩

/-- In the model, the honest certificate's `integral` holds (H8′). -/
example : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra K L)
    (R : SupRealization inp10 K L), (rischSup (fun _ => some cert10) inp10).Holds R := by
  obtain ⟨L, i1, i2, i3, ⟨R⟩⟩ := m10_model
  exact ⟨L, i1, i2, i3, R, rischSup_sound _ _ R⟩

end Risch.Super.SwapModel
