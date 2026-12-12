import Risch.AlgC.M2.RB.Compositum

/-!
# ADR 0062 P8-S3's compositum (§2.29.2 step 5, §2.29.12 (1); M2-S20 for any irreducible `φ`)

Given `σ : Kᵢ = NF P → ℚ_p` and a root `β ∈ ℚ_p` of `φ = P_φ.poly`, **`h` is the irreducible factor of `φ` over `Kᵢ`
with `h^σ(β) = 0`** (`φ = Π hⱼ` over `Kᵢ`, so `β` is a root of one `hⱼ^σ`). With `L = Kᵢ[Y]/(h)`, presented as a number
field `NF P'` (primitive element, as M2-S20), `ι₁ : Kᵢ → L`, `ι₂ : NF(φ) → L` (`gen ↦ root h`), and `σ'` extends `σ`
by `root h ↦ β`. In P8-S3, `β` is the Hensel lift of the root `r` of `φ` mod `p` that `nfAt P_φ p` reads, so
`σ' ∘ ι₂` realizes `nfAt P_φ p` and `σ' ∘ ι₁ = σ` realizes `R`: one degree-one prime of `K'` (realized by `σ'`) lies
over both, and the base-point rows and the torsion theorem concern the same point `(x_A, ι₂ gen)`.
-/

namespace Risch.AlgC.M4.P8

open Polynomial Risch.NumField

set_option linter.style.haveILetI false

/-- **The compositum at `β`.** -/
theorem exists_compositumP (P Pφ : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    [Fact (Irreducible Pφ.poly)] (p : ℕ) [Fact p.Prime] (σ : NF P →+* ℚ_[p]) (β : ℚ_[p])
    (hβ : (Pφ.poly.map (algebraMap ℚ ℚ_[p])).eval β = 0) :
    ∃ (P' : CompPoly.Extension.ExtensionParams ℚ) (_ : Fact (Irreducible P'.poly))
      (ι₁ : NF P →+* NF P') (ι₂ : NF Pφ →+* NF P') (σ' : NF P' →+* ℚ_[p]),
      σ'.comp ι₁ = σ ∧ σ' (ι₂ NF.gen) = β := by
  classical
  set K₁ := NF P
  set Gk : K₁[X] := Pφ.poly.map (algebraMap ℚ K₁) with hGk
  have hGk0 : Gk ≠ 0 := by
    rw [hGk]; exact (Polynomial.map_ne_zero_iff (algebraMap ℚ K₁).injective).2 Pφ.monic_poly.ne_zero
  -- `h`: the irreducible factor of `φ` over `Kᵢ` with `h^σ(β) = 0`
  have hev : Gk.eval₂ σ β = 0 := by
    rw [hGk, eval₂_map, RingHom.ext_rat (σ.comp (algebraMap ℚ K₁)) (algebraMap ℚ ℚ_[p]), ← eval_map]; exact hβ
  obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.factors_prod hGk0)
  have hprod : (eval₂RingHom σ β) (UniqueFactorizationMonoid.factors Gk).prod = 0 := by
    have h1 := congrArg (eval₂RingHom σ β) hu
    rw [map_mul, coe_eval₂RingHom, hev] at h1
    have hu0 : (eval₂RingHom σ β) (u : K₁[X]) ≠ 0 := ((u.isUnit).map (eval₂RingHom σ β)).ne_zero
    exact (mul_eq_zero.1 h1).resolve_right hu0
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
  obtain ⟨h, hmem, hh0⟩ := Multiset.mem_map.1 hprod
  haveI hirr : Fact (Irreducible h) := ⟨UniqueFactorizationMonoid.irreducible_of_factor h hmem⟩
  have hdvd : h ∣ Gk := UniqueFactorizationMonoid.dvd_of_mem_factors hmem
  have hr' : h.eval₂ σ β = 0 := hh0
  -- `L = Kᵢ[Y]/(h)` as a number field
  set L := AdjoinRoot h
  haveI : Module.Finite K₁ L := (AdjoinRoot.powerBasis hirr.out.ne_zero).finite
  haveI : Module.Finite ℚ L := Module.Finite.trans K₁ L
  haveI : Algebra.IsSeparable ℚ L := Algebra.IsSeparable.of_integral ℚ L
  set pb := Field.powerBasisOfFiniteOfSeparable ℚ L
  set m := minpoly ℚ pb.gen with hmdef
  have hmi : IsIntegral ℚ pb.gen := pb.isIntegral_gen
  have hmon : m.Monic := minpoly.monic hmi
  have hdim : 2 ≤ m.natDegree := by
    rw [hmdef, pb.natDegree_minpoly, ← pb.finrank, ← Module.finrank_mul_finrank ℚ K₁ L]
    have h1 : 2 ≤ Module.finrank ℚ K₁ := by
      have e1 := (NF.algEquivAdjoinRoot (P := P)).toLinearEquiv.finrank_eq
      have e2 := (AdjoinRoot.powerBasis P.monic_poly.ne_zero).finrank
      rw [AdjoinRoot.powerBasis_dim, CompPoly.Extension.ExtensionParams.natDegree_poly] at e2
      change 2 ≤ Module.finrank ℚ (NF P)
      rw [← e1, e2]; exact P.two_le
    have h2 : 0 < Module.finrank K₁ L := Module.finrank_pos
    nlinarith
  obtain ⟨P', hP'⟩ := Risch.AlgC.M2.exists_params_poly m hmon hdim
  haveI hP'irr : Fact (Irreducible P'.poly) := ⟨hP' ▸ minpoly.irreducible hmi⟩
  have h1 : aeval (AdjoinRoot.root P'.poly) (minpoly ℚ pb.gen) = 0 := by
    rw [← hmdef, ← hP', aeval_def]; exact AdjoinRoot.eval₂_root P'.poly
  have h2 : aeval pb.gen P'.poly = 0 := by rw [hP']; exact minpoly.aeval ℚ pb.gen
  set eL : NF P' ≃+* L :=
    (NF.equivAdjoinRoot P').trans (AdjoinRoot.equiv' P'.poly pb h1 h2).toRingEquiv
  -- `ι₁`, `ι₂`, `σ'`
  have hGroot : Pφ.poly.eval₂ (algebraMap ℚ L) (AdjoinRoot.root h) = 0 := by
    have : Gk.eval₂ (algebraMap K₁ L) (AdjoinRoot.root h) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, eval₂_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, zero_mul]
    rwa [hGk, eval₂_map, ← IsScalarTower.algebraMap_eq] at this
  set ι₁ : NF P →+* NF P' := eL.symm.toRingHom.comp (algebraMap K₁ L)
  set ι₂ : NF Pφ →+* NF P' := eL.symm.toRingHom.comp
    ((AdjoinRoot.lift (algebraMap ℚ L) (AdjoinRoot.root h) hGroot).comp (NF.equivAdjoinRoot Pφ).toRingHom)
  set σL : L →+* ℚ_[p] := AdjoinRoot.lift σ β hr'
  refine ⟨P', hP'irr, ι₁, ι₂, σL.comp eL.toRingHom, ?_, ?_⟩
  · ext x
    simp only [ι₁, σL, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    exact AdjoinRoot.lift_of hr'
  · simp [ι₂, σL, Risch.NumField.equivAdjoinRoot_gen]
    exact AdjoinRoot.lift_root hr'

end Risch.AlgC.M4.P8
