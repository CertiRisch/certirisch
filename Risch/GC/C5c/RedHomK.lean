import Risch.GC.C5c.RedLat

/-!
# ADR 0065 C5c-4, S9's infrastructure: extending a ring map `Λ → K̄` to `Ō → K̄`

A ring map `ρ₀ : Λ → K̄` (`Λ = ⊕ ℤ_(p)[x]·wᵢ`) reduces `ℤ_(p)` mod `p` (`rho0_latι`: every ring map out of `ℤ_(p)`
does), so with `ξ = ρ₀(x)` and `κⱼ = ρ₀(wⱼ)` the map `Σ cⱼ(x)·w̄ⱼ ↦ Σ cⱼ(ξ)·κⱼ` on the reduced order `Ō = ⊕ K̄[x]·w̄ⱼ` is
a ring map (`rhoOrd`), by the reduced table. On the reductions of lattice elements it is `ρ₀` (`rhoOrd_LamK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable (q : ℕ) [Fact q.Prime]

/-- Every ring map out of `ℤ_(p)` into `K̄` is reduction mod `p`. -/
lemma ringHom_Zq_eq (f : Zq q →+* Kbar q) : f = (algebraMap (ZMod q) (Kbar q)).comp (σq q) := by
  haveI := isLocalization_Zq q
  exact IsLocalization.ringHom_ext (Ideal.span {(q : ℤ)}).primeCompl (RingHom.ext_int _ _)

lemma redK_zqPoly (r : (Zq q)[X]) :
    redK q (zqPoly q r) = r.map ((algebraMap (ZMod q) (Kbar q)).comp (σq q)) := by
  ext k
  rw [coeff_redK, zqPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_map]
  rfl

variable {D : Curve ℚ} [Nontrivial (FF D)] {B : OrderBasis ℚ} {c : MaxCert ℚ}
  {hf : KR.BasisFacts D B c} {hI : ∀ i j k : ℕ, IntP q (tp (m3 c i j k))}
  {ho : ∃ o : Fin D.n → ℚ[X], (∀ i, IntP q (o i)) ∧ LamF D B o = 1}

/-- `ρ₀` on `ℤ_(p)[x]` is reduction followed by evaluation at `ξ = ρ₀(x)`. -/
lemma rho0_latι (ρ0 : latRing q D B hf hI ho →+* Kbar q) (r : (Zq q)[X]) :
    ρ0 (latι q r) = (redK q (zqPoly q r)).eval (ρ0 (latι q X)) := by
  rw [redK_zqPoly, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  suffices hh : ρ0.comp (latι q) = Polynomial.eval₂RingHom ((algebraMap (ZMod q) (Kbar q)).comp (σq q))
      (ρ0 (latι q X)) from congrArg (fun f => f r) hh
  refine Polynomial.ringHom_ext (fun a => ?_) (by simp)
  have h := ringHom_Zq_eq q ((ρ0.comp (latι q)).comp Polynomial.C)
  have := congrArg (fun f => f a) h
  simp only [RingHom.coe_comp, Function.comp_apply] at this
  rw [RingHom.comp_apply, this, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

variable {D' : Curve (Kbar q)} [Nontrivial (FF D')] {B' : OrderBasis (Kbar q)} {c' : MaxCert (Kbar q)}

section Rho

variable (hf' : KR.BasisFacts D' B' c') (hn : D'.n = D.n) (ρ0 : latRing q D B hf hI ho →+* Kbar q)

/-- `κⱼ = ρ₀(wⱼ)`, indexed by `D'`. -/
noncomputable def kap (j : Fin D'.n) : Kbar q := ρ0 ⟨B.elemR D (finCongr hn j), elem_mem_latRing q _⟩

/-- **`ρ` on `Ō`**: `Σ cⱼ·w̄ⱼ ↦ Σ cⱼ(ξ)·κⱼ`. -/
noncomputable def rhoFun (z : KR.ord hf') : Kbar q :=
  ∑ j, ((KR.bO hf').repr z j).eval (ρ0 (latι q X)) * kap q hn ρ0 j

lemma rhoFun_add (z w : KR.ord hf') : rhoFun q hf' hn ρ0 (z + w) = rhoFun q hf' hn ρ0 z + rhoFun q hf' hn ρ0 w := by
  simp only [rhoFun, map_add, Finsupp.add_apply, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]

lemma rhoFun_smul (r : (Kbar q)[X]) (z : KR.ord hf') :
    rhoFun q hf' hn ρ0 (r • z) = r.eval (ρ0 (latι q X)) * rhoFun q hf' hn ρ0 z := by
  simp only [rhoFun, map_smul, Finsupp.smul_apply, smul_eq_mul, Polynomial.eval_mul, Finset.mul_sum, mul_assoc]

lemma rhoFun_zero : rhoFun q hf' hn ρ0 0 = 0 := by simp [rhoFun]

lemma rhoFun_sum {ι : Type*} (s : Finset ι) (f : ι → KR.ord hf') :
    rhoFun q hf' hn ρ0 (∑ i ∈ s, f i) = ∑ i ∈ s, rhoFun q hf' hn ρ0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rhoFun_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rhoFun_add, ih]

lemma rhoFun_basis (j : Fin D'.n) : rhoFun q hf' hn ρ0 (KR.bO hf' j) = kap q hn ρ0 j := by
  classical
  rw [rhoFun, Module.Basis.repr_self, Finset.sum_eq_single j (fun i _ hi => by
    rw [Finsupp.single_eq_of_ne hi, Polynomial.eval_zero, zero_mul]) (fun h => absurd (Finset.mem_univ j) h),
    Finsupp.single_eq_same, Polynomial.eval_one, one_mul]

lemma kap_mul (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k))) (i j : Fin D'.n) :
    kap q hn ρ0 i * kap q hn ρ0 j =
      ∑ k : Fin D'.n, (KR.mm c' (i : ℕ) (j : ℕ) (k : ℕ)).eval (ρ0 (latι q X)) * kap q hn ρ0 k := by
  classical
  set e : Fin D'.n ≃ Fin D.n := finCongr hn
  have hmul : B.elemR D (e i) * B.elemR D (e j) =
      ∑ k : Fin D.n, algebraMap ℚ[X] (FF D) (tp (m3 c (e i) (e j) k)) * B.elemR D k := by
    have := KR.bv_mul hf (e i) (e j)
    rw [KR.bv_eq_elem hf] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _
  choose r hr using fun k : Fin D.n => exists_zqPoly q (hI (e i) (e j) k)
  have hL : (⟨B.elemR D (e i), elem_mem_latRing q _⟩ : latRing q D B hf hI ho) * ⟨B.elemR D (e j), elem_mem_latRing q _⟩ =
      ∑ k, latι q (r k) * ⟨B.elemR D k, elem_mem_latRing q _⟩ := by
    apply Subtype.ext
    rw [Subring.coe_mul, hmul, AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subring.coe_mul, latι_coe, hr]
  have h1 := congrArg ρ0 hL
  rw [map_mul, map_sum] at h1
  rw [kap, kap, h1, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, rho0_latι, hr, KR.mm]
  simp only [Equiv.apply_symm_apply, kap]
  rw [show (e.symm k : ℕ) = (k : ℕ) from rfl, hm]
  rfl

lemma rhoFun_mul (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k))) (z w : KR.ord hf') :
    rhoFun q hf' hn ρ0 (z * w) = rhoFun q hf' hn ρ0 z * rhoFun q hf' hn ρ0 w := by
  classical
  set b := KR.bO hf'
  set ξ := ρ0 (latι q X)
  have hz := b.sum_repr z
  have hw := b.sum_repr w
  have hbb : ∀ i j, rhoFun q hf' hn ρ0 (b i * b j) = kap q hn ρ0 i * kap q hn ρ0 j := fun i j => by
    rw [KR.bO_mul hf' i j, rhoFun_sum, kap_mul q hn ρ0 hm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rhoFun_smul, rhoFun_basis]
  conv_lhs => rw [← hz, ← hw, Finset.sum_mul_sum]
  rw [rhoFun_sum]
  conv_rhs => rw [rhoFun, rhoFun, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rhoFun_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, rhoFun_smul, hbb, Polynomial.eval_mul]
  ring

/-- **The bridge.** `ρ(LamK v) = ρ₀(LamF v)` for `p`-integral `v`. -/
lemma rhoFun_LamK {v : Fin D.n → ℚ[X]} (hv : ∀ i, IntP q (v i)) (hmem : LamK D D' B' v ∈ KR.ord hf') :
    rhoFun q hf' hn ρ0 ⟨LamK D D' B' v, hmem⟩ = ρ0 ⟨LamF D B v, v, hv, rfl⟩ := by
  classical
  set e : Fin D'.n ≃ Fin D.n := finCongr hn
  have hsum : (⟨LamK D D' B' v, hmem⟩ : KR.ord hf') = ∑ j, redK q (v (e j)) • KR.bO hf' j := by
    apply Subtype.ext
    show LamK D D' B' v = _
    rw [AddSubmonoidClass.coe_finset_sum, LamK_eq hn, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SetLike.val_smul, KR.bO_apply, KR.bv_eq_elem hf', Algebra.smul_def]
    simp only [e, Equiv.symm_symm, finCongr_apply]
    rfl
  choose r hr using fun i => exists_zqPoly q (hv i)
  have hL : (⟨LamF D B v, v, hv, rfl⟩ : latRing q D B hf hI ho) =
      ∑ i, latι q (r i) * ⟨B.elemR D i, elem_mem_latRing q _⟩ := by
    apply Subtype.ext
    show LamF D B v = _
    rw [AddSubmonoidClass.coe_finset_sum, LamF]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subring.coe_mul, latι_coe, hr]
  rw [hsum, rhoFun_sum, hL, map_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rhoFun_smul, rhoFun_basis, map_mul, rho0_latι q ρ0 (r (e j)), hr]
  rfl

/-- **`ρ` as a ring map** on `Ō` (`1 = LamF o` and `1 = LamK o` give `ρ(1) = 1`). -/
noncomputable def rhoOrd (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (o : Fin D.n → ℚ[X]) (hoI : ∀ i, IntP q (o i)) (hoF : LamF D B o = 1) (hoK : LamK D D' B' o = 1) :
    KR.ord hf' →+* Kbar q where
  toFun := rhoFun q hf' hn ρ0
  map_add' := rhoFun_add q hf' hn ρ0
  map_zero' := rhoFun_zero q hf' hn ρ0
  map_mul' := rhoFun_mul q hf' hn ρ0 hm
  map_one' := by
    have hmem : LamK D D' B' o ∈ KR.ord hf' := by rw [hoK]; exact (KR.ord hf').one_mem
    have h1 : (1 : KR.ord hf') = ⟨LamK D D' B' o, hmem⟩ := Subtype.ext hoK.symm
    rw [h1, rhoFun_LamK q hf' hn ρ0 hoI hmem]
    have h2 : (⟨LamF D B o, o, hoI, rfl⟩ : latRing q D B hf hI ho) = 1 := Subtype.ext hoF
    rw [h2, map_one]

lemma rhoOrd_apply (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (o : Fin D.n → ℚ[X]) (hoI : ∀ i, IntP q (o i)) (hoF : LamF D B o = 1) (hoK : LamK D D' B' o = 1)
    (z : KR.ord hf') : rhoOrd q hf' hn ρ0 hm o hoI hoF hoK z = rhoFun q hf' hn ρ0 z := rfl


lemma rhoOrd_LamK_of (hm : ∀ i j k : ℕ, tp (m3 c' i j k) = redK q (tp (m3 c i j k)))
    (o : Fin D.n → ℚ[X]) (hoI : ∀ i, IntP q (o i)) (hoF : LamF D B o = 1) (hoK : LamK D D' B' o = 1)
    {v : Fin D.n → ℚ[X]} (hv : ∀ i, IntP q (v i)) (hmem : LamK D D' B' v ∈ KR.ord hf')
    (z : latRing q D B hf hI ho) (hz : (z : FF D) = LamF D B v) :
    rhoOrd q hf' hn ρ0 hm o hoI hoF hoK ⟨LamK D D' B' v, hmem⟩ = ρ0 z := by
  rw [rhoOrd_apply, rhoFun_LamK q hf' hn ρ0 hv hmem]
  congr 1
  exact Subtype.ext hz.symm


include hn in
lemma LamK_mem_ord (v : Fin D.n → ℚ[X]) : LamK D D' B' v ∈ KR.ord hf' := by
  rw [LamK_eq hn]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  have := (KR.bO hf' (finCongr hn.symm i)).2
  rwa [KR.bO_apply, KR.bv_eq_elem hf'] at this

end Rho

end Risch.GC.C5c
