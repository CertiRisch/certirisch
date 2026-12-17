import Risch.GC.C5c.RedLat
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedA

/-!
# ADR 0065 C5c-4, S9's infrastructure: the lattice ring `Λ = ⊕ ℤ_(p)[x]·wᵢ`

On a curve over `K` with a checked basis whose table is `p`-integral and whose `1` has `p`-integral coordinates:
* `latRing`: `Λ` as a subring of `FF D` (closed under the table product);
* `latι`: the ring map `ℤ_(p)[x] → Λ`, making `Λ` a finite, hence integral, `ℤ_(p)[x]`-algebra (`lat_finite hR`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable {R : Risch.GC.K.DegOnePrime K} [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) {D : Curve K} [Nontrivial (FF D)] {B : OrderBasis K} {c : MaxCert K}

set_option hygiene false in
local notation "qR" => RedData.ofPrime R hR

/-- `ℤ_(p)[x] → K[x]`. -/
noncomputable def zqPoly : (ZS hR)[X] →+* K[X] := Polynomial.mapRingHom (ZS hR).subtype

lemma IntP_zqPoly (r : (ZS hR)[X]) : IntP hR (zqPoly hR r) := fun k => by
  rw [zqPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; exact (r.coeff k).2

lemma exists_zqPoly {r : K[X]} (hr : IntP hR r) : ∃ r' : (ZS hR)[X], zqPoly hR r' = r := by
  obtain ⟨r', hr'⟩ := lift_of_IntP hr
  exact ⟨r', hr'.symm⟩

lemma LamF_add (v w : Fin D.n → K[X]) : LamF D B (v + w) = LamF D B v + LamF D B w := by
  simp only [LamF, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma LamF_neg (v : Fin D.n → K[X]) : LamF D B (-v) = -LamF D B v := by
  simp only [LamF, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

include hR in
lemma LamF_zero : LamF D B (0 : Fin D.n → K[X]) = 0 := by simp [LamF]

variable (D B) in
/-- **The lattice ring** `Λ = {Σ cᵢ·wᵢ : cᵢ ∈ ℤ_(p)[x]}`. -/
noncomputable def latRing (hf : KR.BasisFacts D B c) (hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k)))
    (ho : ∃ o : Fin D.n → K[X], (∀ i, IntP hR (o i)) ∧ LamF D B o = 1) : Subring (FF D) where
  carrier := {z | ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF D B v = z}
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨tabMul D c v w, IntP_tabMul hI hv hw, (LamF_mul hf v w).symm⟩
  one_mem' := ho
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, fun i => (hv i).add (hw i), LamF_add v w⟩
  zero_mem' := ⟨0, fun _ => IntP_zero, LamF_zero hR⟩
  neg_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, fun i => (hv i).neg, LamF_neg v⟩

variable {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP hR (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → K[X], (∀ i, IntP hR (o i)) ∧ LamF D B o = 1}

lemma mem_latRing {z : FF D} : z ∈ latRing hR D B hf hI ho ↔ ∃ v : Fin D.n → K[X], (∀ i, IntP hR (v i)) ∧ LamF D B v = z :=
  Iff.rfl

lemma alg_mem_latRing (r : (ZS hR)[X]) : algebraMap K[X] (FF D) (zqPoly hR r) ∈ latRing hR D B hf hI ho := by
  obtain ⟨o, hoI, ho1⟩ := ho
  refine ⟨fun i => zqPoly hR r * o i, fun i => (IntP_zqPoly hR r).mul (hoI i), ?_⟩
  rw [LamF_smul, ho1, mul_one]

lemma elem_mem_latRing (j : Fin D.n) : B.elemR D j ∈ latRing hR D B hf hI ho := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact fun k => by
        rw [Polynomial.coeff_one]; split_ifs
        · exact (ZS hR).one_mem
        · exact (ZS hR).zero_mem
    · exact IntP_zero
  · rw [LamF, Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, map_one, one_mul]

/-- `ℤ_(p)[x] → Λ`. -/
noncomputable def latι : (ZS hR)[X] →+* latRing hR D B hf hI ho where
  toFun r := ⟨_, alg_mem_latRing hR r⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

noncomputable instance latAlgebra : Algebra (ZS hR)[X] (latRing hR D B hf hI ho) := (latι hR).toAlgebra

lemma latι_coe (r : (ZS hR)[X]) : ((latι hR (hf := hf) (hI := hI) (ho := ho) r : latRing hR D B hf hI ho) : FF D) =
    algebraMap K[X] (FF D) (zqPoly hR r) := rfl

/-- `Λ` is spanned by the `wⱼ` over `ℤ_(p)[x]`. -/
lemma lat_finite : Module.Finite (ZS hR)[X] (latRing hR D B hf hI ho) := by
  classical
  refine ⟨⟨Finset.univ.image fun j => (⟨B.elemR D j, elem_mem_latRing hR j⟩ : latRing hR D B hf hI ho), ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨z, v, hv, rfl⟩ -
  choose r hr using fun i => exists_zqPoly hR (hv i)
  have : (⟨LamF D B v, v, hv, rfl⟩ : latRing hR D B hf hI ho) =
      ∑ j, r j • (⟨B.elemR D j, elem_mem_latRing hR j⟩ : latRing hR D B hf hI ho) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    change ∑ i, algebraMap K[X] (FF D) (v i) * B.elemR D i = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Subring.coe_mul, latAlgebra, RingHom.algebraMap_toAlgebra, latι_coe hR, hr]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma lat_isIntegral : Algebra.IsIntegral (ZS hR)[X] (latRing hR D B hf hI ho) := by
  have := lat_finite hR (hf := hf) (hI := hI) (ho := ho)
  exact Algebra.IsIntegral.of_finite _ _

end Risch.GC.C5c.OverK
