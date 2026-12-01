import Risch.AlgC.M2.RB.DescKMain
import Risch.AlgC.M2.RB.ResDivKSpec
import Risch.AlgC.M2.RB.TragerSpan
import Risch.AlgC.M2.RB.ResRoot
import Risch.AlgC.M2.RB.NFEmb
import Risch.AlgC.M1.ResRational
import Risch.AlgC.M1.RunNE

/-!
# ADR 0058 part B, B3: M2-S16 `torsion_of_elementary` (the "only if", assembled)

If the `y^{≥1}` part has an elementary integral, every per-factor divisor `Δ_{i,k}` is torsion over
`Kᵢ`: with `τ : Kᵢ → Ck` sending the generator to a root `ρ` of `Rᵢ` and `λ` extending
`v ↦ coord_k(τ⁻¹ π_ρ(v))` from the algebraic elements of `Ck` (ℚ-linear there by M2-S8a), M2-S9
gives `u` with `ord u = m′·λ(res)`; at a place of `L` over a `Kᵢ`-place `Q`, the residue is
algebraic (M2-S21′) and M2-S19K gives `m·coord_k(τ⁻¹ π_ρ(res)) = e·Δ_{i,k}(Q)`, so `u^m` has order
`e·m′·Δ_{i,k}(Q)`; where nothing of `FF(C_{Kᵢ})` is seen the residue is `0`; M2-S25K then makes
`m′·Δ_{i,k}` principal.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.NumField
open scoped Differential

namespace Risch.AlgC.M2

section Res

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "tp" => CPolynomial.toPoly
local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

include Ck in
/-- `resPoly (upper J)` is nonzero (milestone 1's `resPoly_rat_iff`, first part; read through any
algebraically closed `Ck`). -/
lemma resPoly_upper_ne_zero {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0) {T : PQ}
    (hT : superF J.C = some T) : resPoly (upper J) ≠ 0 := by
  have : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T', hTT, hn2, -⟩ := infData_facts hS
  have hh := checkHerm_hermOf J.C hS (gOf J) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hrd : tp (hermOf J.C (gOf J)).r.d ≠ 0 := by
    simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
    intro h0; exact hh.1.1.2 (CPolynomial.toPoly_injective (h0.trans CPolynomial.toPoly_zero.symm))
  have hDs : (mC (tp (hermOf J.C (gOf J)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf J.C (gOf J)).r.d).Separable from hcop)
  have hres : resPoly (upper J) = rPoly J.C.n T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c := by
    simp only [resPoly, show (upper J).C = J.C from rfl, hT, gOf_upper]
  have hP := toPoly_rPoly J.C.n (by omega) T (hermOf J.C (gOf J)).r.d (hermOf J.C (gOf J)).r.c
  have hmap := rMath_map (algebraMap ℚ Ck) J.C.n (by omega) (tp T) (tp (hermOf J.C (gOf J)).r.d)
    (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))
  have hD' : mC (tp (hermOf J.C (gOf J)).r.d) ≠ 0 := hDs.ne_zero
  have hlc : (mC (tp (hermOf J.C (gOf J)).r.d)).leadingCoeff ^ degB J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
      (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.2 hD')
  have hb : ∀ ab ∈ ptsPairs (algebraMap ℚ Ck) J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
      (fun k => tp (lget (hermOf J.C (gOf J)).r.c k)), ab.2 ≠ 0 := by
    intro ab hab
    simp only [ptsPairs, Multiset.mem_bind, Multiset.mem_map] at hab
    obtain ⟨α, hα, β, -, rfl⟩ := hab
    have := hDs.aeval_derivative_ne_zero (x := α) (by rw [coe_aeval_eq_eval]; exact (mem_roots hD').1 hα)
    rw [coe_aeval_eq_eval] at this
    exact neg_ne_zero.2 this
  have hne0 : Polynomial.C ((mC (tp (hermOf J.C (gOf J)).r.d)).leadingCoeff ^ degB J.C.n (tp T)
      (tp (hermOf J.C (gOf J)).r.d) (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))) *
      ((ptsPairs (algebraMap ℚ Ck) J.C.n (tp T) (tp (hermOf J.C (gOf J)).r.d)
        (fun k => tp (lget (hermOf J.C (gOf J)).r.c k))).map fun ab =>
          Polynomial.C ab.1 - X * Polynomial.C ab.2).prod ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.2 hlc) (Multiset.prod_ne_zero fun h => ?_)
    obtain ⟨ab, hab, h0⟩ := Multiset.mem_map.1 h
    have := congrArg (fun q => q.coeff 1) h0
    simp only [coeff_sub, coeff_C, coeff_X_mul, Polynomial.coeff_zero] at this
    exact hb ab hab (by simpa using this)
  have hne : resPoly (upper J) ≠ 0 := by
    intro h0; apply hne0; rw [← hmap, ← hP, ← hres, h0, CPolynomial.toPoly_zero, Polynomial.map_zero]
  exact hne

/-- **Residues are algebraic** (M2-S21′: `res = e·z`, `z` a root of `resPoly ≠ 0` or `0`). -/
lemma res_isAlgebraic {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    (R : AlgReal inp Ck L) (p : DPlace Ck L) : IsAlgebraic ℚ (p.res (R.gVal - g0Val R)) := by
  obtain ⟨e, z, -, hez, hz⟩ := res_root hS hlen R p
  rw [hez]
  refine IsAlgebraic.mul ?_ ?_
  · rw [show ((e : ℕ) : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact isAlgebraic_algebraMap _
  · rcases hz with rfl | hz
    · exact isAlgebraic_zero
    · have hS' : superM1 (red inp).C = true := hS.1
      have hd' : (red inp).den ≠ 0 := hS.2
      obtain ⟨T, hT, -⟩ := infData_facts hS'
      have hne := resPoly_upper_ne_zero (Ck := Ck) hS' hd' hT
      refine ⟨tp (resPoly (upper (red inp))), fun h0 => hne (CPolynomial.toPoly_injective
        (h0.trans CPolynomial.toPoly_zero.symm)), ?_⟩
      rw [aeval_def]; exact hz

end Res

section Lam

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  (ρ : Ck) (hρ : aeval ρ P.poly = 0)

/-- **`π_ρ` of an algebraic element lies in `τ(Kᵢ)`** (`τ = embAt ρ`): it lies in `ℚ(ρ)`. -/
lemma avgOver_mem_range (v : Ck) (hv : IsAlgebraic ℚ v) : ∃ a : NF P, embAt P ρ hρ a = avgOver ρ v := by
  set F := IntermediateField.adjoin ℚ {ρ}
  set M : IntermediateField F Ck := IntermediateField.adjoin F {v}
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    rw [Set.mem_singleton_iff] at hx; subst hx; exact isIntegral_over_adjoin ρ x hv)
  have hvM : v ∈ M := IntermediateField.subset_adjoin F _ (by simp)
  rw [avgOver_eq_trace ρ v M hvM]
  set t := Algebra.trace F M ⟨v, hvM⟩
  have h1 : algebraMap F Ck t / (Module.finrank F M : Ck) =
      ((t / (Module.finrank F M : F) : F) : Ck) := by
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_div]
    congr 1
  rw [h1]
  have hle : F ≤ (embAt P ρ hρ).toRatAlgHom.fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨NF.gen, embAt_gen P _ hρ⟩
  obtain ⟨a, ha⟩ := hle (t / (Module.finrank F M : F)).2
  exact ⟨a, ha⟩

include hρ in
lemma isAlgebraic_root : IsAlgebraic ℚ ρ :=
  ⟨P.poly, (Fact.out : Irreducible P.poly).ne_zero, hρ⟩

/-- The ℚ-subspace of algebraic elements of `Ck`. -/
noncomputable abbrev algSub (Ck : Type) [Field Ck] [CharZero Ck] : Submodule ℚ Ck :=
  Subalgebra.toSubmodule (integralClosure ℚ Ck)

lemma isAlgebraic_of_mem_algSub {v : Ck} (hv : v ∈ algSub Ck) : IsAlgebraic ℚ v :=
  (show IsIntegral ℚ v from hv).isAlgebraic

/-- `coord_k ∘ τ⁻¹ ∘ π_ρ` on the algebraic elements (ℚ-linear by M2-S8a). -/
noncomputable def lam0 (k : ℕ) : algSub Ck →ₗ[ℚ] ℚ where
  toFun v := crdK P (Classical.choose (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub v.2))) k
  map_add' v w := by
    have hv := Classical.choose_spec (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub v.2))
    have hw := Classical.choose_spec (avgOver_mem_range P ρ hρ w (isAlgebraic_of_mem_algSub w.2))
    have hvw := Classical.choose_spec (avgOver_mem_range P ρ hρ (v + w) (isAlgebraic_of_mem_algSub (v + w).2))
    have he : Classical.choose (avgOver_mem_range P ρ hρ (v + w) (isAlgebraic_of_mem_algSub (v + w).2)) =
        Classical.choose (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub v.2)) +
          Classical.choose (avgOver_mem_range P ρ hρ w (isAlgebraic_of_mem_algSub w.2)) := by
      apply (embAt P ρ hρ).injective
      rw [hvw, map_add, hv, hw, avgOver_add ρ _ _ (isAlgebraic_root P ρ hρ)
        (isAlgebraic_of_mem_algSub v.2) (isAlgebraic_of_mem_algSub w.2)]
    show crdK P _ k = crdK P _ k + crdK P _ k
    rw [he, crdK_add]
  map_smul' q v := by
    have hv := Classical.choose_spec (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub v.2))
    have hqv := Classical.choose_spec (avgOver_mem_range P ρ hρ (q • v) (isAlgebraic_of_mem_algSub (q • v).2))
    have he : Classical.choose (avgOver_mem_range P ρ hρ (q • v) (isAlgebraic_of_mem_algSub (q • v).2)) =
        (q : NF P) * Classical.choose (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub v.2)) := by
      apply (embAt P ρ hρ).injective
      rw [hqv, map_mul, map_ratCast, hv, Rat.smul_def,
        avgOver_smul ρ _ q (isAlgebraic_root P ρ hρ) (isAlgebraic_of_mem_algSub v.2)]
    show crdK P _ k = q • crdK P _ k
    rw [he, crdK_ratMul, smul_eq_mul]

/-- **The functional `λ`**: `lam0` extended to `Ck`. -/
noncomputable def lamK (k : ℕ) : Ck →ₗ[ℚ] ℚ :=
  Classical.choose (LinearMap.exists_extend (lam0 P ρ hρ k))

/-- `λ(v) = coord_k(a)` when `τ a = π_ρ(v)`, `v` algebraic. -/
lemma lamK_spec (k : ℕ) (v : Ck) (hv : IsAlgebraic ℚ v) (a : NF P) (ha : embAt P ρ hρ a = avgOver ρ v) :
    lamK P ρ hρ k v = crdK P a k := by
  have hmem : v ∈ algSub Ck := show IsIntegral ℚ v from hv.isIntegral
  have h := congrArg (fun g : algSub Ck →ₗ[ℚ] ℚ => g ⟨v, hmem⟩)
    (Classical.choose_spec (LinearMap.exists_extend (lam0 P ρ hρ k)))
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at h
  rw [lamK, h]
  show crdK P (Classical.choose (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub hmem))) k = _
  congr 1
  apply (embAt P ρ hρ).injective
  rw [Classical.choose_spec (avgOver_mem_range P ρ hρ v (isAlgebraic_of_mem_algSub hmem)), ha]

end Lam

section Main

/-- **M2-S16 (new; H-2: the "only if" of §4.2's test, assembled).** If the `y^{≥1}` part has an
elementary integral (new constants allowed), every per-factor divisor `Δ_{i,k}` is torsion over
`Kᵢ` (M2-S9 with `λ` extending `coord_k ∘ π_{τ z}` from the span of the roots, linear there by
M2-S8a; M2-S19K; M2-S25K). -/
theorem torsion_of_elementary (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R))
    (k : ℕ) (hk : k < ((resFactors inp).getD i 0).natDegree)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (resField inp i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i)))
      (resDivNF F Unit inp i).2.1 ((resDivNF F Unit inp i).2.2.getD k default)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resField inp i))) (N • D) 0 a := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  -- `τ`: the generator to a root `ρ` of `Rᵢ`'s modulus
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, aeval ρ (resField inp i).poly = 0 := by
    have hirr : Irreducible (resField inp i).poly := Fact.out
    have hdeg : ((resField inp i).poly.map (algebraMap ℚ Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [aeval_def, ← Polynomial.eval_map]; exact hρ⟩
  set τ := embAt (resField inp i) ρ hρ with hτ
  have hτg : τ NF.gen = ρ := embAt_gen _ ρ hρ
  -- M2-S9 at `λ = coord_k ∘ τ⁻¹ ∘ π_ρ`
  obtain ⟨m', u, hm', hu, hordu⟩ := trager_span hS hlen L R hel (lamK (resField inp i) ρ hρ k)
  -- M2-S19K
  obtain ⟨-, -, -, -, -, -, -, hk19⟩ := resDivNF_spec F inp hS hlen i hi h2 (F (resField inp i)).toIrrCert
  have hres := (hk19 k hk).2.2 Ck L R τ
  set M := (resDivNF F Unit inp i).1
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ M)).order = (M : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord' : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ),
      DOverK (NF (resField inp i)) R τ q Q e → (q.φ (u ^ M)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    obtain ⟨a, ha, hma⟩ := hres q Q e hqQ
    rw [hτg] at ha
    have hlam := lamK_spec (resField inp i) ρ hρ k _ (res_isAlgebraic hS hlen R q) a ha
    have h2 := hordu q
    rw [hlam] at h2
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have hma' : (M : ℚ) * crdK (resField inp i) a k = (e : ℚ) * (D Q : ℚ) := by
      rw [congrFun hD Q]; exact hma
    have h3 : (((M : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2]
      linear_combination (m' : ℚ) * hma'
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange (NF (resField inp i))), a ≠ 0 →
      (q.φ (embRK (NF (resField inp i)) R τ a)).order = 0) → (q.φ (u ^ M)).order = 0 := by
    intro q hq
    have hq0 : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0 := fun a ha => by
      rw [← embRK_bcMap (NF (resField inp i)) R τ a]
      exact hq _ ((_root_.map_ne_zero _).2 ha)
    have h2 := hordu q
    rw [res_unseen₀ R q hq0, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descentK_core hS.1 (NF (resField inp i)) Ck L R τ (m' • D) (u ^ M)
    (pow_ne_zero _ hu) hord' hunseen'
  exact ⟨m', hm', a, ha⟩

end Main

end Risch.AlgC.M2
