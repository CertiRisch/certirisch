import Risch.GC.C6.C5b.BJ3

/-!
# ADR 0065 C5b-3: the trace of a table algebra (for Lemma C9 and step 6)

`Tr(u) = trace(mulMat u)`, over any commutative ring:
* `Tr(vᵢ·w) = det(T)·wᵢ` for `vᵢ = Σⱼ adj(T)ᵢⱼ·eⱼ` (`T` the trace form: Lemma C3 with the denominator cleared);
* on a rank-one idempotent (`u·ε = κ(u)·ε`, `κ` linear): `Tr(u·ε) = κ(u)·κ(ε)`;
* if `tᵐ` divides every coordinate of `u`, it divides `Tr(u)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5b.OverK.TabAlg

open Risch.GC.C5b.TabAlg

variable {S : Type*} [CommRing S] {n : ℕ} {𝒯 : Table S n}

/-- The trace. -/
def tr (u : TabAlg 𝒯) : S := (mulMat u).trace

theorem mulMat_add (u v : TabAlg 𝒯) : mulMat (u + v) = mulMat u + mulMat v := by
  ext m j; simp only [mulMat_apply, coord_add, add_mul, Finset.sum_add_distrib, Matrix.add_apply]

theorem mulMat_smul (r : S) (u : TabAlg 𝒯) : mulMat (r • u) = r • mulMat u := by
  ext m j; simp only [mulMat_apply, coord_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem tr_add (u v : TabAlg 𝒯) : tr (u + v) = tr u + tr v := by
  rw [tr, mulMat_add, Matrix.trace_add]; rfl

theorem tr_smul (r : S) (u : TabAlg 𝒯) : tr (r • u) = r * tr u := by
  rw [tr, mulMat_smul, Matrix.trace_smul, smul_eq_mul]; rfl

theorem tr_zero : tr (0 : TabAlg 𝒯) = 0 := by
  have := tr_smul (0 : S) (0 : TabAlg 𝒯); rwa [zero_smul, zero_mul] at this

theorem tr_sub (u v : TabAlg 𝒯) : tr (u - v) = tr u - tr v := by
  rw [sub_eq_add_neg, tr_add, ← neg_one_smul S v, tr_smul]; ring

theorem tr_sum {ι : Type*} (s : Finset ι) (f : ι → TabAlg 𝒯) : tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tr_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tr_add, ih]

/-- `u·w = Σₖ wₖ·(u·eₖ)`. -/
theorem mul_eq_sum (u w : TabAlg 𝒯) : u * w = ∑ k, coord w k • (u * basis k) := by
  conv_lhs => rw [← basis.sum_repr w]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [basis_repr, mul_smul_comm]

theorem tr_mul (u w : TabAlg 𝒯) : tr (u * w) = ∑ k, coord w k * tr (u * basis k) := by
  rw [mul_eq_sum, tr_sum]
  exact Finset.sum_congr rfl fun k _ => tr_smul _ _

/-- The dual element `vᵢ = Σⱼ adj(T)ᵢⱼ·eⱼ`. -/
noncomputable def vD (i : Fin n) : TabAlg 𝒯 := ofCoord fun j => (trMat 𝒯).adjugate i j

/-- **Lemma C3, denominators cleared**: `Tr(vᵢ·w) = det(T)·wᵢ`. -/
theorem tr_vD_mul (i : Fin n) (w : TabAlg 𝒯) : tr (vD i * w) = (trMat 𝒯).det * coord w i := by
  classical
  rw [tr_mul]
  have h : ∀ k, tr (vD i * basis k : TabAlg 𝒯) = (trMat 𝒯).det * if i = k then 1 else 0 := fun k => by
    rw [tr, trace_mul_basis]
    simp only [vD, coord_ofCoord]
    have := congrFun (congrFun (Matrix.adjugate_mul (trMat 𝒯)) i) k
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **On a rank-one idempotent**: `Tr(u·ε) = κ(u)·κ(ε)`. -/
theorem tr_mul_rankOne (κ : TabAlg 𝒯 →+* S) (hκ : ∀ (r : S) v, κ (r • v) = r * κ v) (ε : TabAlg 𝒯)
    (hε : ∀ v, v * ε = κ v • ε) (u : TabAlg 𝒯) : tr (u * ε) = κ u * κ ε := by
  have hm : ∀ m j, mulMat (u * ε) m j = κ u * κ (basis j) * coord ε m := fun m j => by
    rw [← coord_mul_basis, mul_right_comm, hε, coord_smul, map_mul]
  rw [tr, Matrix.trace]
  simp only [Matrix.diag, hm]
  conv_rhs => rw [← basis.sum_repr ε]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hκ, basis_repr]; ring

/-- `tᵐ ∣ u` coordinatewise gives `tᵐ ∣ Tr(u)`. -/
theorem dvd_tr {R : Type*} [CommRing R] {𝒯 : Table (PowerSeries R) n} (m : ℕ) (u : TabAlg 𝒯) (hu : DvT m u) :
    (PowerSeries.X : PowerSeries R) ^ m ∣ tr u := by
  rw [tr, Matrix.trace]
  refine Finset.dvd_sum fun j _ => ?_
  simp only [Matrix.diag, mulMat_apply]
  exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hu i) _

end Risch.GC.C5b.OverK.TabAlg
