import Risch.GC.Irreducible
import Risch.G0.Subst
import Risch.GC.K.Infinity
import Risch.K0.CompatPl

/-!
# General curves: the curve at infinity (ADR 0025 S5; stage G1b)

`σ : ℚ(x) → ℚ(x)`, `x ↦ 1/x` (`Risch.G0.substRF`), is an involution. With `E = infExp`, the
coefficient reversal `recip` gives `ι (recip a k) = xᵏ σ(ι a)` for `deg a ≤ k`, hence

  `f∞ = C(x^{nE}) · (f^σ).comp (C(x^{−E}) · W)`   (`toPolyK_atInf`).

So `f∞` is irreducible with `f` (S5, `irreducible_atInf`), and `AdjoinRoot.lift` in both directions
gives `FF C ≃ FF C.atInf` with `x ↦ 1/t`, `y ↦ w / t^E` (S5, `atInf_equiv`).
-/

open Polynomial CompPoly

namespace Risch.GC

local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)
local notation "tp" => CPolynomial.toPoly

/-! ## `σ : x ↦ 1/x` (generic over the field, to avoid the `Algebra ℚ` diamond) -/

section Sigma

variable {k : Type} [Field k]

lemma X_inv_not_const : ¬∃ c, (RatFunc.X : RatFunc k)⁻¹ = RatFunc.C c := by
  k0wrap Risch.GC.K.X_inv_not_const

/-- `σ : x ↦ 1/x` on `k(x)`. -/
noncomputable def sigG : RatFunc k →+* RatFunc k := Risch.G0.substRF _ (X_inv_not_const (k := k))

end Sigma

/-- `σ` on `ℚ(x)`. -/
noncomputable abbrev sigK : RatFunc ℚ →+* RatFunc ℚ := sigG

lemma sigK_comp_sigK : sigK.comp sigK = RingHom.id _ := by
  k0wrap Risch.GC.K.sigK_comp_sigK

/-- `σ` as a ring automorphism. -/
noncomputable def sigE : RatFunc ℚ ≃+* RatFunc ℚ :=
  RingEquiv.ofRingHom sigK sigK sigK_comp_sigK sigK_comp_sigK

/-! ## Coefficient reversal -/

lemma toPoly_recip (a : PQ) (k : ℕ) :
    tp (recip a k) = ∑ j ∈ Finset.range (k + 1), Polynomial.C ((tp a).coeff (k - j)) * X ^ j := by
  k0wrap Risch.GC.K.toPoly_recip

/-! ## The exponent `E` -/

lemma natDegree_le_infExp (C : Curve) (i : ℕ) (hi : i < C.n) :
    (tp (C.low.getD i 0)).natDegree ≤ (C.n - i) * C.infExp := by
  k0wrap Risch.GC.K.natDegree_le_infExp

/-! ## `f∞` from `f` -/

/-! ## S5 -/

section S5

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **S5 (G1).** The curve at infinity is irreducible, and its function field is that of `C`, with
`x ↦ 1/t` and `y ↦ w / t^E`. -/
theorem irreducible_atInf : Irreducible C.atInf.toPolyK := by
  k0wrap Risch.GC.K.irreducible_atInf

theorem atInf_equiv [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by
  obtain ⟨φ, h1, h2, -⟩ := Risch.GC.K.atInf_equiv C
  exact ⟨φ, h1, h2⟩

end S5

end Risch.GC
