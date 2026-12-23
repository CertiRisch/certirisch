import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Trace.Basic
import Risch.Lint.DroppedHyp

/-!
# Generic declarations from `Conductor`

The declarations of `Risch.GC.C2.Conductor` (ADR 0065 C2, amendment A: A-S1 and A-S2 (the index and the conductor))
that do not depend on ℚ: no ℚ in their types, and nothing ℚ-located among the declarations they use. They live here
so that the generic layer (layer 2c) can use them without importing ℚ-located modules.
-/

namespace Risch.GC.C2
open Module
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **A-S1.** `b.det(θⁱ) • s ∈ R[θ]` for every `s`. -/
theorem det_smul_mem_adjoin {n : ℕ} (b : Basis (Fin n) R S) (θ : S) (s : S) :
    b.det (fun i : Fin n => θ ^ (i : ℕ)) • s ∈ Algebra.adjoin R {θ} := by
  classical
  set V : Matrix (Fin n) (Fin n) R := b.toMatrix (fun i : Fin n => θ ^ (i : ℕ))
  have hpow : ∀ i : Fin n, θ ^ (i : ℕ) ∈ Algebra.adjoin R {θ} := fun i =>
    Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R θ) _
  -- `d • bⱼ = Σᵢ adj(V) i j • θⁱ`
  have hb : ∀ j : Fin n, V.det • b j = ∑ i : Fin n, V.adjugate i j • θ ^ (i : ℕ) := by
    intro j
    have hv : ∀ i : Fin n, θ ^ (i : ℕ) = ∑ l : Fin n, V l i • b l := fun i => by
      simp only [V, Basis.toMatrix_apply]; exact (b.sum_repr _).symm
    simp_rw [hv, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ l : Fin n, ∑ i : Fin n, V.adjugate i j * V l i = (V * V.adjugate) l j := fun l => by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [← Finset.sum_smul, this, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Basis.det_apply]
  rw [← b.sum_repr s]
  rw [Finset.smul_sum]
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [smul_comm, hb j]
  exact Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (hpow i) _) _

/-- **A-S2.** If the index `d = b.det(θⁱ)` is outside the maximal ideal `p`, the conductor of `θ` meets `R` outside
`p`. -/
theorem conductor_sup_eq_top {n : ℕ} (b : Basis (Fin n) R S) (θ : S) (p : Ideal R) [hp : p.IsMaximal]
    (hd : b.det (fun i : Fin n => θ ^ (i : ℕ)) ∉ p) :
    (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤ := by
  have hmem : b.det (fun i : Fin n => θ ^ (i : ℕ)) ∈ (conductor R θ).comap (algebraMap R S) := by
    rw [Ideal.mem_comap, mem_conductor_iff]
    intro s
    rw [← Algebra.smul_def]
    exact det_smul_mem_adjoin b θ s
  rw [sup_comm]
  exact hp.out.2 _ (lt_of_le_of_ne le_sup_left fun h => hd (by rw [h]; exact Ideal.mem_sup_right hmem))

end Risch.GC.C2
