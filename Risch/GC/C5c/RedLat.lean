import Risch.GC.C5c.RedA

/-!
# ADR 0065 C5c-4, S9's infrastructure: the lattice ring `Λ = ⊕ ℤ_(p)[x]·wᵢ`

On a curve over `ℚ` with a checked basis whose table is `p`-integral and whose `1` has `p`-integral coordinates:
* `latRing`: `Λ` as a subring of `FF D` (closed under the table product);
* `latι`: the ring map `ℤ_(p)[x] → Λ`, making `Λ` a finite, hence integral, `ℤ_(p)[x]`-algebra (`lat_finite`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime] {D : Curve ℚ} [Nontrivial (FF D)] {B : OrderBasis ℚ} {c : MaxCert ℚ}

/-- `ℤ_(p)[x] → ℚ[x]`. -/
noncomputable def zqPoly : (Zq q)[X] →+* ℚ[X] := Polynomial.mapRingHom (Zq q).subtype

lemma IntP_zqPoly (r : (Zq q)[X]) : IntP q (zqPoly q r) := fun k => by
  rw [zqPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; exact (r.coeff k).2

lemma exists_zqPoly {r : ℚ[X]} (hr : IntP q r) : ∃ r' : (Zq q)[X], zqPoly q r' = r := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  exact ⟨r', hr'.symm⟩

lemma LamF_add (v w : Fin D.n → ℚ[X]) : LamF D B (v + w) = LamF D B v + LamF D B w := by
  simp only [LamF, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma LamF_neg (v : Fin D.n → ℚ[X]) : LamF D B (-v) = -LamF D B v := by
  simp only [LamF, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

lemma LamF_zero : LamF D B (0 : Fin D.n → ℚ[X]) = 0 := by simp [LamF]

variable (D B) in
/-- **The lattice ring** `Λ = {Σ cᵢ·wᵢ : cᵢ ∈ ℤ_(p)[x]}`. -/
noncomputable def latRing (hf : KR.BasisFacts D B c) (hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k)))
    (ho : ∃ o : Fin D.n → ℚ[X], (∀ i, IntP q (o i)) ∧ LamF D B o = 1) : Subring (FF D) where
  carrier := {z | ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = z}
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨tabMul D c v w, IntP_tabMul hI hv hw, (LamF_mul hf v w).symm⟩
  one_mem' := ho
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, fun i => (hv i).add (hw i), LamF_add v w⟩
  zero_mem' := ⟨0, fun _ => IntP_zero, LamF_zero⟩
  neg_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, fun i => (hv i).neg, LamF_neg v⟩

variable {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → ℚ[X], (∀ i, IntP q (o i)) ∧ LamF D B o = 1}

lemma mem_latRing {z : FF D} : z ∈ latRing q D B hf hI ho ↔ ∃ v : Fin D.n → ℚ[X], (∀ i, IntP q (v i)) ∧ LamF D B v = z :=
  Iff.rfl

lemma alg_mem_latRing (r : (Zq q)[X]) : algebraMap ℚ[X] (FF D) (zqPoly q r) ∈ latRing q D B hf hI ho := by
  obtain ⟨o, hoI, ho1⟩ := ho
  refine ⟨fun i => zqPoly q r * o i, fun i => (IntP_zqPoly q r).mul (hoI i), ?_⟩
  rw [LamF_smul, ho1, mul_one]

lemma elem_mem_latRing (j : Fin D.n) : B.elemR D j ∈ latRing q D B hf hI ho := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact fun k => by
        rw [Polynomial.coeff_one]; split_ifs
        · exact (Zq q).one_mem
        · exact (Zq q).zero_mem
    · exact IntP_zero
  · rw [LamF, Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, map_one, one_mul]

/-- `ℤ_(p)[x] → Λ`. -/
noncomputable def latι : (Zq q)[X] →+* latRing q D B hf hI ho where
  toFun r := ⟨_, alg_mem_latRing q r⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

noncomputable instance latAlgebra : Algebra (Zq q)[X] (latRing q D B hf hI ho) := (latι q).toAlgebra

lemma latι_coe (r : (Zq q)[X]) : ((latι q (hf := hf) (hI := hI) (ho := ho) r : latRing q D B hf hI ho) : FF D) =
    algebraMap ℚ[X] (FF D) (zqPoly q r) := rfl

/-- `Λ` is spanned by the `wⱼ` over `ℤ_(p)[x]`. -/
lemma lat_finite : Module.Finite (Zq q)[X] (latRing q D B hf hI ho) := by
  classical
  refine ⟨⟨Finset.univ.image fun j => (⟨B.elemR D j, elem_mem_latRing q j⟩ : latRing q D B hf hI ho), ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨z, v, hv, rfl⟩ -
  choose r hr using fun i => exists_zqPoly q (hv i)
  have : (⟨LamF D B v, v, hv, rfl⟩ : latRing q D B hf hI ho) =
      ∑ j, r j • (⟨B.elemR D j, elem_mem_latRing q j⟩ : latRing q D B hf hI ho) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    change ∑ i, algebraMap ℚ[X] (FF D) (v i) * B.elemR D i = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Subring.coe_mul, latAlgebra, RingHom.algebraMap_toAlgebra, latι_coe, hr]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma lat_isIntegral : Algebra.IsIntegral (Zq q)[X] (latRing q D B hf hI ho) := by
  have := lat_finite q (hf := hf) (hI := hI) (ho := ho)
  exact Algebra.IsIntegral.of_finite _ _

end Risch.GC.C5c
