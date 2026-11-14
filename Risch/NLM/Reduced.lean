import Risch.NLM.Special
import Risch.Monomial.AnyConstants
import Risch.Monomial.Converse

/-!
# ADR 0028 stage X2: the reduced form (G1), Theorem NL for Bernoulli monomials (B4), closure (B5)

Appendix A's statements verbatim. B5 by H7 (`liouville_anyConstants`) and H8
(`hasElementaryIntegral_of_liouville`), as the re-review's L-1′ proposed.
-/

namespace Risch.NLM

open Risch CompPoly
open scoped Differential

universe u

section Bernoulli

open Polynomial

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- **B5. Closure** (v2, review M-1; v3, re-review L-1′): `C`-linear combinations of elements
of `K` with elementary integrals (any constants) have one, when `K`'s constants are
algebraically closed. Proof: H7 (`liouville_anyConstants`, needs `ConstantsAlgClosed K`) gives
Liouville forms for `a` and `b`; their `C`-combination is one (`c·cᵢ` is constant by
`hconst`); H8 (`hasElementaryIntegral_of_liouville`) gives the integral. Without
`ConstantsAlgClosed K` the two antiderivatives' extensions would need amalgamating. -/
theorem hasElementaryIntegralAnyConstants_lincomb {C : Type u} [Field C] [Algebra C K]
    (hK : ConstantsAlgClosed K)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)
    (ha : HasElementaryIntegralAnyConstants K a) (hb : HasElementaryIntegralAnyConstants K b) :
    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) := by
  obtain ⟨ι, hι, ca, hca, ua, va, hA⟩ := liouville_anyConstants hK ha
  obtain ⟨κ, hκ, cb, hcb, ub, vb, hB⟩ := liouville_anyConstants hK hb
  apply HasElementaryIntegral.anyConstants
  apply hasElementaryIntegral_of_liouville
  refine ⟨ι ⊕ κ, inferInstance,
    Sum.elim (fun i => algebraMap C K c * ca i) (fun j => algebraMap C K d * cb j), ?_,
    Sum.elim ua ub, algebraMap C K c * va + algebraMap C K d * vb, ?_⟩
  · rintro (i | j)
    · simp only [Sum.elim_inl, Derivation.leibniz, smul_eq_mul, hca i, hconst c, mul_zero,
        add_zero]
    · simp only [Sum.elim_inr, Derivation.leibniz, smul_eq_mul, hcb j, hconst d, mul_zero,
        add_zero]
  · rw [hA, hB, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Derivation.map_add, Derivation.leibniz, smul_eq_mul,
      hconst c, hconst d, mul_zero, add_zero, mul_add, Finset.mul_sum]
    ring

end Bernoulli

end Risch.NLM
