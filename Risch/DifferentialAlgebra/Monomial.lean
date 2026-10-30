import Risch.DifferentialAlgebra.Basic

/-!
# Monomials, logarithms, exponentials, regularity (ADR 0004, S3–S5)

Terminology (ADR 0004): a **monomial** is Bronstein's Def. 3.4.1 (SI-I,
p.91): transcendental with `t′ ∈ K[t]`; it may add constants. A
**logarithm** or **exponential** is Bronstein's Def. 5.1.3 (p.133), with no
condition on transcendence or constants. **Regular** (this project's word)
means transcendental with no new constants; an **elementary monomial**
(Def. 5.1.3) is a regular logarithm or exponential.

Constants are stated inside `E` (`NoNewConstants`), so no derivation on the
intermediate field `K⟮t⟯` is needed.
-/

namespace Risch

open Polynomial
open scoped Differential

section Preds

variable (K : Type*) {E : Type*} [Field K] [Differential K] [Field E] [Differential E]
  [Algebra K E] [DifferentialAlgebra K E]

/-- `t` is a **monomial** over `K` (Bronstein SI-I Def. 3.4.1, p.91). -/
def IsMonomial (t : E) : Prop := Transcendental K t ∧ ∃ η : K[X], t′ = aeval t η

/-- `t` is a **logarithm** over `K`: `t′ = b′/b` for some `b ∈ K*`
(Bronstein SI-I Def. 5.1.3, p.133). -/
def IsLogarithmic (t : E) : Prop :=
  ∃ b : K, b ≠ 0 ∧ t′ = algebraMap K E (Differential.logDeriv b)

/-- `t` is an **exponential** over `K`: `t ≠ 0` and `t′/t = b′` for some
`b ∈ K` (Bronstein SI-I Def. 5.1.3, p.133). -/
def IsExponential (t : E) : Prop :=
  t ≠ 0 ∧ ∃ b : K, Differential.logDeriv t = algebraMap K E b′

/-- Every constant of `K⟮t⟯ ⊆ E` lies in `K`. -/
def NoNewConstants (t : E) : Prop :=
  ∀ y ∈ IntermediateField.adjoin K {t}, y′ = 0 → y ∈ (algebraMap K E).range

/-- `t` is **regular** over `K`: transcendental, with no new constants. -/
def IsRegular (t : E) : Prop := Transcendental K t ∧ NoNewConstants K t

/-- `t` is an **elementary monomial** over `K`: a regular logarithm or
exponential (Bronstein SI-I Def. 5.1.3, p.133). -/
def IsElementaryMonomial (t : E) : Prop :=
  IsRegular K t ∧ (IsLogarithmic K t ∨ IsExponential K t)

end Preds

/-- A transcendental element is not in the image of the base. -/
lemma not_mem_range_of_transcendental {K E : Type*} [Field K] [Field E] [Algebra K E] {t : E}
    (ht : Transcendental K t) : t ∉ (algebraMap K E).range := by
  rintro ⟨c, rfl⟩
  exact ht (isAlgebraic_algebraMap c)

/-- `a` is the **logarithmic derivative of a `K`-radical**: `n·a = v′/v` for
some integer `n ≠ 0` and `v ∈ K*` (Bronstein SI-I Def. 3.4.3, p.97). -/
def IsLogDerivRadical {K : Type*} [Field K] [Differential K] (a : K) : Prop :=
  ∃ (n : ℤ) (v : K), n ≠ 0 ∧ v ≠ 0 ∧ (n : K) * a = Differential.logDeriv v

end Risch
