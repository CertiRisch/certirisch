import Risch.GC.C5c.NonWeierP

/-!
# ADR 0065 CG: genus 0, route R (CG-1 to CG-3; §20.3, signed off §20.7)

* **CG-1 `principal_of_mem_LSub`** (any genus): a nonzero `f ∈ L(E)` with `deg E = 0` has `div f = −E`, so
  `div f⁻¹ = E`. Any nonzero vector of `L(E)` is the logarithm's function.
* **CG-2 `principal_of_genus0`**: at `genusC δ = 0`, every degree-0 `E` has `L(E) ≠ 0` (C5c-2's `riemannC`), hence is
  principal. Over any perfect field; no degree-1 place, no prime.
* **CG-3** (the §20.2 audit's vacuity facts): at `g = 0`, `taylorC … 0 = []` and the empty left inverse passes.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.K Polynomial

section Principal

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F]
  {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
  {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- **CG-1 (`principal_of_mem_LSub`).** -/
theorem principal_of_mem_LSub (hA : AC.checkAccept D B mc Bi mci δ = true) (E : K.Divisor D)
    (hE : Divisor.deg D E = 0) (f : FF D) (hf : f ∈ K.LSub D E) (hf0 : f ≠ 0) :
    K.PrincipalRel D E 0 f⁻¹ := by
  -- `div f + E ≥ 0` has degree `0`
  have hge : 0 ≤ divOf D f hf0 + E := fun P => by
    have hv := hf P
    rw [val_divOf hf0, WithZero.exp_le_exp] at hv
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hdeg : Divisor.deg D (divOf D f hf0 + E) = 0 := by rw [deg_add, deg_divOf hA, hE, add_zero]
  have h0 := eq_zero_of_deg_eq_zero hge hdeg
  refine ⟨inv_ne_zero hf0, fun P => ?_⟩
  have hP := congrArg (fun G : K.Divisor D => G P) h0
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hP
  rw [K.Place.val_inv, val_divOf hf0, ← WithZero.exp_neg, Finsupp.coe_zero, Pi.zero_apply, zero_sub]
  congr 1
  omega

/-- **CG-2 (`principal_of_genus0`).** -/
theorem principal_of_genus0 (hA : AC.checkAccept D B mc Bi mci δ = true) (hg : genusC δ = 0)
    (E : K.Divisor D) (hE : Divisor.deg D E = 0) :
    K.LSub D E ≠ ⊥ ∧ ∃ φ : FF D, K.PrincipalRel D E 0 φ := by
  have hR := riemannC hA E
  rw [hE, hg] at hR
  have hne : K.LSub D E ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hR
    norm_num at hR
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨hne, f⁻¹, principal_of_mem_LSub hA E hE f hf hf0⟩

end Principal

/-! ## CG-3: the audit's vacuity facts at `g = 0` -/

/-- At `g = 0`, HC9's Taylor matrix is empty. -/
theorem taylorC_genus0 (n : ℕ) (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) (δ : List ℤ) (hδ : δ.length = n)
    (hg : genusC δ = 0) : taylorC n mc xA a δ (genusC δ) = [] := by
  have h := length_holoIdxC n δ hδ
  rw [hg] at h
  rw [taylorC_eq, List.eq_nil_of_length_eq_zero h, List.map_nil]

/-- The empty left inverse passes `leftInvPK` at size `0`. -/
theorem leftInvPK_nil (R : DegOnePrime ℚ) : leftInvPK R [] [] 0 = true := by
  simp [leftInvPK]

end Risch.GC.C5c
