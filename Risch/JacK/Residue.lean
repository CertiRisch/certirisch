import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Risch.Lint.DroppedHyp

/-!
# The integers and the residue field of `ℚ̄_p` (ADR 0027, stage K4: foundations)

`𝕂 = PadicAlgCl p` (Mathlib's algebraic closure of `ℚ_p` with the spectral norm). Its valuation
integers `𝒪[𝕂] = {‖x‖ ≤ 1}` form a local ring with maximal ideal `{‖x‖ < 1}`; the residue field has
characteristic `p`, and on `ℤ_p` the residue map is `toZMod` followed by `ZMod p → 𝓀`. These are
used to read T7's disc pattern (roots of `u` near a centre) from the checker's reductions.
-/

open Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma mem_integer_iff' (x : 𝕂) : x ∈ 𝒪[𝕂] ↔ ‖x‖ ≤ 1 := by
  show ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

lemma isUnit_integer_iff (x : 𝒪[𝕂]) : IsUnit x ↔ ‖(x : 𝕂)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_integer_iff' (u : 𝕂)).1 (u : 𝒪[𝕂]).2
    have h2 := (mem_integer_iff' ((u⁻¹ : 𝒪[𝕂]ˣ) : 𝕂)).1 ((u⁻¹ : 𝒪[𝕂]ˣ) : 𝒪[𝕂]).2
    have hm : ((u : 𝒪[𝕂]) : 𝕂) * (((u⁻¹ : 𝒪[𝕂]ˣ) : 𝒪[𝕂]) : 𝕂) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    have := congrArg norm hm
    rw [norm_mul, norm_one] at this
    by_contra hne
    have hlt : ‖((u : 𝒪[𝕂]) : 𝕂)‖ < 1 := lt_of_le_of_ne h1 hne
    have := mul_le_mul_of_nonneg_left h2 (norm_nonneg (((u : 𝒪[𝕂]) : 𝕂)))
    linarith
  · intro h
    have hx0 : (x : 𝕂) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hmem : (x : 𝕂)⁻¹ ∈ 𝒪[𝕂] := by rw [mem_integer_iff', norm_inv, h, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨(x : 𝕂)⁻¹, hmem⟩, Subtype.ext (by simp [hx0])⟩

lemma mem_maximalIdeal_iff' (x : 𝒪[𝕂]) : x ∈ 𝓂[𝕂] ↔ ‖(x : 𝕂)‖ < 1 := by
  rw [Valued.maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff]
  exact ⟨fun h => lt_of_le_of_ne ((mem_integer_iff' _).1 x.2) h, fun h => ne_of_lt h⟩

/-- The residue map. -/
noncomputable abbrev resK : 𝒪[𝕂] →+* 𝓀[𝕂] := IsLocalRing.residue 𝒪[𝕂]

lemma resK_eq_iff (x y : 𝒪[𝕂]) : resK x = resK y ↔ ‖(x : 𝕂) - y‖ < 1 := by
  show Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ y ↔ _
  rw [Ideal.Quotient.eq]
  exact mem_maximalIdeal_iff' (x - y)

lemma resK_eq_zero_iff (x : 𝒪[𝕂]) : resK x = 0 ↔ ‖(x : 𝕂)‖ < 1 := by
  rw [← map_zero resK, resK_eq_iff, Subring.coe_zero, sub_zero]

/-- `‖p‖ < 1` in `𝕂`. -/
lemma norm_p_lt_one : ‖((p : ℕ) : 𝕂)‖ < 1 := by
  rw [show ((p : ℕ) : 𝕂) = algebraMap ℚ_[p] 𝕂 (p : ℚ_[p]) by simp, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

instance charP_residue : CharP 𝓀[𝕂] p := by
  have hp0 : resK ((p : ℕ) : 𝒪[𝕂]) = 0 := by
    rw [resK_eq_zero_iff]; push_cast; exact norm_p_lt_one
  rw [map_natCast] at hp0
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

/-- `ZMod p → 𝓀[𝕂]`. -/
noncomputable abbrev zmodK : ZMod p →+* 𝓀[𝕂] := ZMod.castHom (dvd_refl p) 𝓀[𝕂]

/-- `ℤ_p → 𝒪[𝕂]`. -/
noncomputable def zpToO : ℤ_[p] →+* 𝒪[𝕂] where
  toFun z := ⟨algebraMap ℚ_[p] 𝕂 z, by rw [mem_integer_iff', norm_algebraMap']; exact z.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

lemma zpToO_coe (z : ℤ_[p]) : ((zpToO z : 𝒪[𝕂]) : 𝕂) = algebraMap ℚ_[p] 𝕂 z := rfl

/-- **On `ℤ_p` the residue map is `toZMod`.** -/
lemma resK_zpToO (z : ℤ_[p]) : resK (zpToO z) = zmodK (PadicInt.toZMod z) := by
  have hs := PadicInt.toZMod_spec z
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hs
  set r := PadicInt.toZMod z
  have hcast : (ZMod.cast r : ℤ_[p]) = ((r.val : ℕ) : ℤ_[p]) := ZMod.cast_eq_val r
  rw [hcast] at hs
  have h1 : resK (zpToO z) = resK (zpToO ((r.val : ℕ) : ℤ_[p])) := by
    rw [resK_eq_iff, zpToO_coe, zpToO_coe, ← map_sub, norm_algebraMap']
    exact_mod_cast hs
  rw [h1, map_natCast, map_natCast, ← map_natCast zmodK r.val, ZMod.natCast_zmod_val]

end Risch.JacK
