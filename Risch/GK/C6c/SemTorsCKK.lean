import Risch.GK.C6c.SemTorsKK
import Risch.GK.C6c.SemRBHolds
import Risch.GK.M2.RB.PsiRowK
import Risch.GK.M2.RB.AvgK

/-!
# ADR 0065 GK group 5 (over a constant field `K`): S10, the structure argument over `Kᵢ`, by coordinates

Port of `Risch/GC/C6c/SemTorsCK.lean` (`torsion_of_elementary_CK_of`) and of `Risch/AlgC/M2/RB/TorsionK.lean`'s
functional (`avgOver_mem_range`, `lam0`, `lamK`, `lamK_spec`) over `K`, with decisions (5)–(7) (§28.53): the residue
field `Kᵢ = NF (presField w)` of a factor `Rᵢ`, `τ_ρ = embP` at a root `ρ`, the averaging map `π_ρ` relative to `K`
(`avgOverF K`), and the coordinate `(k, j)`: `coordQ(coordₖ(·))ⱼ` (`crdKQ`, decision 5). Internal, unsigned.

* `crdK_add`, `crdK_presHom_mul`: the coordinates over `K` are `K`-linear (`embP`, `pow_coeffs_uniqueK`);
* `avgOverF_mem_rangeK`: `π_ρ` of an element algebraic over `K` lies in `τ_ρ(Kᵢ)`;
* `lamKK`: the ℚ-linear functional `λ` on `Ck` extending `v ↦ coordQ(coordₖ(τ_ρ⁻¹ π_ρ(v)))ⱼ` from the elements
  algebraic over `K`, and `lamKK_spec`;
* **`torsion_of_elementary_CKK_of`**: from S2 over `Kᵢ` (`hS2`, any `τ` extending `algebraMap K Ck`) and the
  algebraicity over `K` of the residues (`halg`), a positive multiple of the coordinate divisor is principal on
  `C_{Kᵢ}` (Trager's span step at `λ`, `res_unseen_K`, and the generic descent with `embRKK`'s inputs).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open Polynomial CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.NumField
open Risch.GCInt (DPlace)
open Risch.GC.C6c (DOverG principal_descent_gen)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-! ## Coordinates over `K` are `K`-linear -/

section Crd

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]
/-- The ℚ-subspace of the elements of `Ck` algebraic over `K`. -/
noncomputable abbrev algSubK (K Ck : Type) [Field K] [Field Ck] [CharZero K] [CharZero Ck] [Algebra K Ck] :
    Submodule ℚ Ck :=
  (Subalgebra.toSubmodule (integralClosure K Ck)).restrictScalars ℚ

lemma isAlgebraic_of_mem_algSubK {v : Ck} (hv : v ∈ algSubK K Ck) : IsAlgebraic K v :=
  (show IsIntegral K v from hv).isAlgebraic

variable (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (hm : (tp π).Monic)
  (ρ : Ck) (hρ : (tp π).eval₂ (algebraMap K Ck) ρ = 0)

include hm in
/-- The coordinates over `K` are read off `τ_ρ`. -/
lemma crdK_eq_of_embP (y : NF (presField w)) (a : Fin π.natDegree → K)
    (ha : Risch.GK.M2.embP π w h ρ hρ y = ∑ j, algebraMap K Ck (a j) * ρ ^ (j : ℕ)) (k : ℕ) (hk : k < π.natDegree) :
    Risch.GK.M2.crdK (K := K) π.natDegree w y k = a ⟨k, hk⟩ := by
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm
  have hR : ρ ∈ rootsZK Ck π := (Risch.GK.M2.mem_rootsZK hπ0 ρ).2 hρ
  have hint := Risch.GK.M2.isIntegral_of_rootsZK π hm Fact.out ρ hR
  have hmin := Risch.GK.M2.minpoly_rootsZK π hm Fact.out ρ hR
  have hrep : Risch.GK.M2.embP π w h ρ hρ y =
      ∑ j : Fin π.natDegree, algebraMap K Ck (Risch.GK.M2.crdK (K := K) π.natDegree w y j) * ρ ^ (j : ℕ) := by
    rw [Risch.GK.M2.embP_apply, Finset.sum_range]
  have := Risch.GK.M2.pow_coeffs_uniqueK ρ π.natDegree (by rw [hmin, CPolynomial.natDegree_toPoly]) hint _ a
    (hrep.symm.trans ha)
  exact congrFun this ⟨k, hk⟩

include h hm hρ in
lemma crdK_add (y y' : NF (presField w)) (k : ℕ) :
    Risch.GK.M2.crdK (K := K) π.natDegree w (y + y') k =
      Risch.GK.M2.crdK (K := K) π.natDegree w y k + Risch.GK.M2.crdK (K := K) π.natDegree w y' k := by
  by_cases hk : k < π.natDegree
  · refine crdK_eq_of_embP π w h hm ρ hρ (y + y')
      (fun j => Risch.GK.M2.crdK (K := K) π.natDegree w y j + Risch.GK.M2.crdK (K := K) π.natDegree w y' j) ?_ k hk
    rw [map_add, Risch.GK.M2.embP_apply, Risch.GK.M2.embP_apply, Finset.sum_range, Finset.sum_range,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, add_mul]
  · rw [Risch.GK.M2.crdK_ge π w _ k (by omega), Risch.GK.M2.crdK_ge π w _ k (by omega),
      Risch.GK.M2.crdK_ge π w _ k (by omega), add_zero]

include h hm hρ in
lemma crdK_presHom_mul (q : K) (y : NF (presField w)) (k : ℕ) :
    Risch.GK.M2.crdK (K := K) π.natDegree w (Risch.GK.M2.presHom π w h q * y) k =
      q * Risch.GK.M2.crdK (K := K) π.natDegree w y k := by
  by_cases hk : k < π.natDegree
  · refine crdK_eq_of_embP π w h hm ρ hρ _ (fun j => q * Risch.GK.M2.crdK (K := K) π.natDegree w y j) ?_ k hk
    rw [map_mul, embP_presHom, Risch.GK.M2.embP_apply, Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
  · rw [Risch.GK.M2.crdK_ge π w _ k (by omega), Risch.GK.M2.crdK_ge π w _ k (by omega), mul_zero]

include hm in
/-- **`π_ρ` of an element algebraic over `K` lies in `τ_ρ(Kᵢ)`** (it lies in `K(ρ) = τ_ρ(Kᵢ)`). -/
lemma avgOverF_mem_rangeK (v : Ck) : ∃ a : NF (presField w),
    Risch.GK.M2.embP π w h ρ hρ a = Risch.GK.M2.avgOverF K ρ v := by
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm
  have hR : ρ ∈ rootsZK Ck π := (Risch.GK.M2.mem_rootsZK hπ0 ρ).2 hρ
  obtain ⟨a, ha⟩ := Risch.GK.M2.embPK_surj π w h ρ hρ hm hR ⟨_, Risch.GK.M2.avgOverF_mem_adjoin ρ v⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- `coordQ(coordₖ(τ_ρ⁻¹ π_ρ(·)))ⱼ` on the elements algebraic over `K` (ℚ-linear by M2-S8a over `K`). -/
noncomputable def lam0K (k : ℕ) (j : Fin (ClassCBase.d K)) : algSubK K Ck →ₗ[ℚ] ℚ where
  toFun v := Risch.GK.C6a.crdKQ (K := K) π.natDegree w (Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v)) k j
  map_add' v v' := by
    have hv := Classical.choose_spec (avgOverF_mem_rangeK π w h hm ρ hρ v)
    have hv' := Classical.choose_spec (avgOverF_mem_rangeK π w h hm ρ hρ v')
    have hvv := Classical.choose_spec (avgOverF_mem_rangeK π w h hm ρ hρ (v + v'))
    have he : Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ (v + v')) =
        Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v) +
          Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v') := by
      have := Risch.GK.M2.fact_presField π w h
      apply (Risch.GK.M2.embP π w h ρ hρ).injective
      rw [hvv, map_add, hv, hv']
      exact Risch.GK.M2.avgOverF_add ρ _ _ (isAlgebraic_of_mem_algSubK v.2) (isAlgebraic_of_mem_algSubK v'.2)
    show Risch.GK.C6a.crdKQ π.natDegree w _ k j = Risch.GK.C6a.crdKQ π.natDegree w _ k j +
      Risch.GK.C6a.crdKQ π.natDegree w _ k j
    rw [he]
    unfold Risch.GK.C6a.crdKQ
    have := crdK_add π w h hm ρ hρ (Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v))
      (Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v')) k
    unfold Risch.GK.M2.crdK at this
    rw [this, ClassCBase.coordQ_add, Pi.add_apply]
  map_smul' q v := by
    have hv := Classical.choose_spec (avgOverF_mem_rangeK π w h hm ρ hρ v)
    have hqv := Classical.choose_spec (avgOverF_mem_rangeK π w h hm ρ hρ (q • v))
    have he : Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ (q • v)) =
        Risch.GK.M2.presHom π w h (q : K) * Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v) := by
      have := Risch.GK.M2.fact_presField π w h
      apply (Risch.GK.M2.embP π w h ρ hρ).injective
      rw [hqv, map_mul, embP_presHom, hv]
      have hsm : q • (v : Ck) = algebraMap K Ck (q : K) * (v : Ck) := by
        rw [Rat.smul_def, map_ratCast]
      rw [hsm]
      exact Risch.GK.M2.avgOverF_smul ρ _ _ (isAlgebraic_of_mem_algSubK v.2)
    show Risch.GK.C6a.crdKQ π.natDegree w _ k j = q • Risch.GK.C6a.crdKQ π.natDegree w _ k j
    rw [he]
    unfold Risch.GK.C6a.crdKQ
    have := crdK_presHom_mul π w h hm ρ hρ (q : K) (Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v)) k
    unfold Risch.GK.M2.crdK at this
    rw [this, ClassCBase.coordQ_ratMul, Pi.smul_apply, smul_eq_mul]

/-- **The functional `λ` over `K`**: `lam0K` extended to `Ck`. -/
noncomputable def lamKK (k : ℕ) (j : Fin (ClassCBase.d K)) : Ck →ₗ[ℚ] ℚ :=
  Classical.choose (LinearMap.exists_extend (lam0K π w h hm ρ hρ k j))

/-- `λ(v) = coordQ(coordₖ(a))ⱼ` when `τ_ρ a = π_ρ(v)`, `v` algebraic over `K`. -/
lemma lamKK_spec (k : ℕ) (j : Fin (ClassCBase.d K)) (v : Ck) (hv : IsAlgebraic K v) (a : NF (presField w))
    (ha : Risch.GK.M2.embP π w h ρ hρ a = Risch.GK.M2.avgOverF K ρ v) :
    lamKK π w h hm ρ hρ k j v = Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j := by
  have hmem : v ∈ algSubK K Ck := show IsIntegral K v from hv.isIntegral
  have h' := congrArg (fun g : algSubK K Ck →ₗ[ℚ] ℚ => g ⟨v, hmem⟩)
    (Classical.choose_spec (LinearMap.exists_extend (lam0K π w h hm ρ hρ k j)))
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at h'
  rw [lamKK, h']
  show Risch.GK.C6a.crdKQ π.natDegree w
    (Classical.choose (avgOverF_mem_rangeK π w h hm ρ hρ v)) k j = _
  congr 1
  have := Risch.GK.M2.fact_presField π w h
  apply (Risch.GK.M2.embP π w h ρ hρ).injective
  rw [Classical.choose_spec (avgOverF_mem_rangeK π w h hm ρ hρ v), ha]

end Crd

/-! ## S10 over `Kᵢ` from S2 -/

section TorsionK

variable [PresComplete K] [Differential K] [Fact (∀ c : K, c′ = 0)]
variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L] (R : AlgRealK inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **S10 from S2 over `K`** (the structure argument over `Kᵢ = NF (presField w)`), for one coordinate divisor
`(k, j)`. -/
theorem torsion_of_elementary_CKK_of (hC : CHypK inp.C) {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K}
    {mci : MaxCert K} {δ : List ℤ} (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (π : Poly K) (w : PresW) (h : checkPres π w = true) [Fact (Irreducible (tp π))] (hm : (tp π).Monic)
    [Fact (Irreducible (presField w).poly)] [Fact (Irreducible (CM.mapC (Risch.GK.M2.presHom π w h) inp.C).toPolyK)]
    {m : ℕ} {s : Risch.GC.K.WSuppK (NF (presField w)) Unit} {mD : Mults} (k : ℕ) (j : Fin (ClassCBase.d K))
    (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (hS2 : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e →
      ∃ a : NF (presField w), τ a = Risch.GK.M2.avgOverF K (τ (NF.ofCPoly w.θ)) (p.res R.gVal) ∧
        (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j =
          (e : ℚ) * (Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s mD Q : ℚ))
    (halg : ∀ (τ : NF (presField w) →+* Ck) (hτ : ∀ q, τ (Risch.GK.M2.presHom π w h q) = algebraMap K Ck q)
      (p : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R τ hτ) p Q e → IsAlgebraic K (p.res R.gVal))
    (D : Risch.GC.K.Divisor (CM.mapC (Risch.GK.M2.presHom π w h) inp.C))
    (hD : ⇑D = Risch.GC.K.wdivFun (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) s mD) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (CM.mapC (Risch.GK.M2.presHom π w h) inp.C) (N • D) 0 a := by
  classical
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hm; exact Polynomial.not_monic_zero hm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, (tp π).eval₂ (algebraMap K Ck) ρ = 0 := by
    have hdeg : ((tp π).map (algebraMap K Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible (Fact.out : Irreducible (tp π))).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [← Polynomial.eval_map]; exact hρ⟩
  have hτ := embP_presHom π w h ρ hρ
  have hτg : Risch.GK.M2.embP π w h ρ hρ (NF.ofCPoly w.θ) = ρ := Risch.GK.M2.embP_θ π w h ρ hρ
  have hK := isAlgebraic_NF (presField w) (Risch.GK.M2.presHom π w h)
  obtain ⟨m', u, hm', hu, hordu⟩ := trager_span_anyK L R R.gVal hel (lamKK π w h hm ρ hρ k j)
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ m)).order = (m : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord' : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (CM.mapC (Risch.GK.M2.presHom π w h) inp.C)) (e : ℕ),
      DOverG (embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ) hτ) q Q e → (q.φ (u ^ m)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    obtain ⟨a, ha, hma⟩ := hS2 _ hτ q Q e hqQ
    have hal := halg _ hτ q Q e hqQ
    rw [hτg] at ha
    have hlam := lamKK_spec π w h hm ρ hρ k j _ hal a ha
    have h2 := hordu q
    rw [hlam] at h2
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have hma' : (m : ℚ) * Risch.GK.C6a.crdKQ (K := K) π.natDegree w a k j = (e : ℚ) * (D Q : ℚ) := by
      rw [congrFun hD Q]; exact hma
    have h3 : (((m : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2]
      linear_combination (m' : ℚ) * hma'
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF (CM.mapC (Risch.GK.M2.presHom π w h) inp.C), a ≠ 0 →
      (q.φ (embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ) hτ a)).order = 0) → (q.φ (u ^ m)).order = 0 := by
    intro q hq
    have hq0 : ∀ a : FF inp.C, a ≠ 0 → (q.φ (phiK R hC a)).order = 0 := fun a ha => by
      rw [← embRKK_bcMap _ R _ hτ hC a]
      exact hq _ ((_root_.map_ne_zero _).2 ha)
    have h2 := hordu q
    rw [res_unseen_K R hC q hq0, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descent_gen (embRKK (Risch.GK.M2.presHom π w h) R (Risch.GK.M2.embP π w h ρ hρ) hτ)
    (Risch.GK.M2.embP π w h ρ hρ) R.x (embRKK_C _ R _ hτ) (embRKK_xF _ R _ hτ)
    (readsKK_fin _ R _ hτ hC hK hA) (readsKK_inf _ R _ hτ hC hK hA) (coordKK _ R _ hτ hC hA)
    (kconstKK _ hA) (m' • D) (u ^ m) (pow_ne_zero _ hu) hord' hunseen'
  exact ⟨m', hm', a, ha⟩

end TorsionK

end Risch.GK.C6c
