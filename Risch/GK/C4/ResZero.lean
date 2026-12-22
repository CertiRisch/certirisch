import Risch.GK.C4.ResInf
import Risch.GK.C4.ResFin
import Risch.GK.C4.Root2
import Risch.GK.C4.Hom
import Risch.GK.C4.Sigma
import Risch.GK.C4.HermLink
import Risch.GK.C3.HermCTot

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C4-D3/D4 `resInfC`, `resZeroC` and C4-S1/S2/S4

Ported from `Risch/GC/C4/{Defs,Root,Root2,ResFin,ResInf}.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with
`ClassCBase K` and `PresComplete K`. The ℚ code fixes its services (`S := irrQZ`, `F := factorSystemNF`); here they are
the run's generic ones: `Fk = ClassCBase.fs` (factoring over `K`, `factorQ`'s role), `Sk = Fk.toIrrCert`,
`FDk = factorSystemNF` (over the presentations `K[x]/(π)`), passed to the generic `fibreC2`. Same bodies and proofs
otherwise; `ℚ̄` becomes `AlgebraicClosure K`, embeddings are over `K`. Not ported (by the lead's scope): `resRatC`,
`resSuppC`, `resDivC` and the lemmas only they use (`resRatC_iff`, `resFin_lin_iff`, `resInf_lin_iff`).

* `resInfC` (C4-D3), `resZeroC` (C4-D4);
* `prec_fibreC2`, **`readFin_root`** (C4-S1), **`root_readFin`** (C4-S2; with `exists_hom_of_eigenK`, the eigenvalue
  point with its restriction to `K[x]`), `fibre_mu`, `fin_reading_root`, `resFin_mono_iff`;
* `resInfC_eq`, `inf_setting`, `readInfC_isSome_fibre`, `resInfC_isSome`, `entries_monic`, `inf_reading_root`,
  `inf_root_reading`, `resInf_mono_iff`;
* **`resZeroC_iff`** (C4-S4 v3), `resZeroC_iff_hermC`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding resInfC resZeroC prec_fibreC2 readFin_root fibre_mu fin_reading_root root_readFin
  resFin_mono_iff resInfC_eq inf_setting readInfC_isSome_fibre resInfC_isSome entries_monic inf_reading_root
  inf_root_reading resInf_mono_iff resZeroC_iff resZeroC_iff_hermC exists_hom_of_eigen exists_emb readFinC_red
  readInfC_red resFinC_monic sigma_u_pC exists_factor_root leftMulMatrix_bOC dvd_of_mem_factorQ ev_evalMod
  readFin_root_W readFin_value_W emb_eq_iff infEntry hermC_V normAt readInfC readFinC resFinC evalMod multMat
  exists_sigma

open Risch.AlgC (IrrCertSystem FactorSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2
open Risch.GC hiding BasisFacts IsExpansion Kμ PlaceCheck algebraMap_injective bE checkMaxAt_basis checkMaxAt_of_checkMax eps_algebraMap ev ev_nred ev_pC hk rhoW toPoly_denAll_ne_zero vecL xPS

local notation "tp" => CPolynomial.toPoly
local notation "Qb" => AlgebraicClosure K

variable (K) in
/-- The run's factorization over `K` (`factorQ`'s role). -/
abbrev Fk : FactorSystem K := Risch.AlgCK.ClassCBase.fs
variable (K) in
/-- The run's irreducibility certificates over `K` (`irrQZ`'s role). -/
abbrev Sk : IrrCertSystem K Unit := (Fk K).toIrrCert
/-- The run's factorization over the presentations `K[x]/(π)` (`F`'s role). -/
abbrev FDk : Risch.AlgC.FactorDeliverable := Risch.AlgC.F2.factorSystemNF

section Eigen
open TensorProduct
variable {O : Type} [CommRing O] [Algebra K[X] O] {n : ℕ} (b : Module.Basis (Fin n) K[X] O)
variable {Ck : Type} [Field Ck] [Algebra K Ck] [IsAlgClosed Ck]

/-- **An eigenvalue gives a point**, over `K`: `exists_hom_of_eigen` with the point's restriction to `K[x]`
(`p ↦ p(α′)`; the generic statement keeps only `x ↦ α′`, which over `ℚ` determines it). -/
theorem exists_hom_of_eigenK (α' : Ck) (A : O) (lam : Ck)
    (hdet : ((Matrix.scalar (Fin n) lam) -
      (Algebra.leftMulMatrix b A).map (Polynomial.aeval α' : K[X] →ₐ[K] Ck)).det = 0) :
    ∃ φ : O →+* Ck, (∀ p : K[X], φ (algebraMap K[X] O p) = Polynomial.aeval α' p) ∧ φ A = lam := by
  classical
  letI : Algebra K[X] Ck := (Polynomial.aeval α' : K[X] →ₐ[K] Ck).toRingHom.toAlgebra
  set T := Ck ⊗[K[X]] O
  set b' : Module.Basis (Fin n) Ck T := Algebra.TensorProduct.basis Ck b
  set y : T := (1 : Ck) ⊗ₜ A - algebraMap Ck T lam
  -- the matrix of `y` is `M_A(α′) − λ`
  have hM : Algebra.leftMulMatrix b' ((1 : Ck) ⊗ₜ A) =
      (Algebra.leftMulMatrix b A).map (Polynomial.aeval α' : K[X] →ₐ[K] Ck) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    change ((Algebra.TensorProduct.basis Ck b).repr ((1 : Ck) ⊗ₜ A * Algebra.TensorProduct.basis Ck b j)) i = _
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, RingHom.algebraMap_toAlgebra]
    rfl
  have hy : ¬ IsUnit y := by
    intro hu
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 (hu.map (Algebra.leftMulMatrix b'))
    simp only [y, map_sub, AlgHom.commutes, hM] at h1
    have : (algebraMap Ck (Matrix (Fin n) (Fin n) Ck) lam) = Matrix.scalar (Fin n) lam := rfl
    rw [this, ← neg_sub, Matrix.det_neg, hdet, mul_zero] at h1
    exact not_isUnit_zero h1
  obtain ⟨m, hm, hym⟩ := Ideal.exists_le_maximal (Ideal.span {y}) (by
    rwa [Ne, Ideal.span_singleton_eq_top])
  letI := Ideal.Quotient.field m
  haveI : Module.Finite Ck T := Module.Finite.of_basis b'
  haveI : Module.Finite Ck (T ⧸ m) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ Ck m).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral Ck (T ⧸ m) := Algebra.IsIntegral.of_finite Ck (T ⧸ m)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ck) (K := T ⧸ m)
  set e := RingEquiv.ofBijective (algebraMap Ck (T ⧸ m)) hbij
  set χ : T →+* Ck := e.symm.toRingHom.comp (Ideal.Quotient.mk m)
  have hχ : ∀ c : Ck, χ (algebraMap Ck T c) = c := fun c => by
    simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact e.symm_apply_apply c
  have hχy : χ y = 0 := by
    simp only [χ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hym (Ideal.mem_span_singleton_self y)),
      map_zero]
  refine ⟨χ.comp (Algebra.TensorProduct.includeRight : O →ₐ[K[X]] T).toRingHom, ?_, ?_⟩
  · intro p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply K[X] Ck T, hχ, RingHom.algebraMap_toAlgebra]
    rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have : (1 : Ck) ⊗ₜ[K[X]] A = y + algebraMap Ck T lam := by simp [y]
    rw [this, map_add, hχy, hχ, zero_add]

end Eigen

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- **C4-D3. The residue polynomial at infinity** `R_∞ = Πw N(Z − ρ_w/e_w)` over C2's places at `∞` (C1's global basis
`Bi` on `C.atInf`), interpolated; `none` if a reading fails or there is no basis. -/
def resInfC (C : Curve K) (B : OrderBasis K) (R : BElt K) : Option (Poly K) :=
  match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => do
    let ws := (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places
    let zs ← ws.mapM fun w => (readInfC C B R w).map fun v => (w.μ, nred w.μ (pCK (1 / (w.e : K)) * v))
    let D := (zs.map fun p => p.1.natDegree).sum
    let p := CPolynomial.CLagrange.interpolate (Finset.range (D + 1)) (fun i : ℕ => (i : K))
      (fun i => (zs.map fun p => normAt p.1 p.2 (i : K)).prod)
    pure (pCK (p.leadingCoeff)⁻¹ * p)

/-- **C4-D4.** Residue-free: both polynomials are monomials. -/
def resZeroC (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (R : BElt K) : Bool :=
  Risch.GK.M1.isMonoZ (resFinC C.n mc R) && match resInfC C B R with
    | some p => Risch.GK.M1.isMonoZ p | none => false


/-- The places of `fibreC2` carry more than `e·v_π(dall)` coefficients (`NC = e_max·precK + 3`, ADR 0065 amendment F;
before it `e·deg dall` with `deg` in place of `v_π` (amendment D, G1), and before G1 the exact length with `n`). -/
lemma prec_fibreC2 (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (π : Poly K)
    (w : Risch.GC.K.PlaceWK K Unit) (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places) :
    w.e * vpi π (denExcept B C.n C.n) < w.ys.length := by
  unfold Risch.GK.C2.fibreC2 at hw
  split at hw
  · simp at hw
  · rename_i u _
    simp only [fibreTr, List.mem_map] at hw
    obtain ⟨wθ, hwθ, rfl⟩ := hw
    have he := Risch.GK.C2.fibreP_e_le (Fk K) FDk (Sk K) (thetaCurve C.n mc u) π _ wθ hwθ
    have hlen : (placeTr C B mc u wθ (Risch.GK.C2.emaxOf (Fk K) FDk (thetaCurve C.n mc u) π * Risch.GK.C2.precK C B mc π + 3)).ys.length =
        Risch.GK.C2.emaxOf (Fk K) FDk (thetaCurve C.n mc u) π * Risch.GK.C2.precK C B mc π + 3 := by
      simp only [placeTr, List.length_take]
      rw [min_eq_left]
      simp [ySeriesT, smul']
    rw [hlen]
    show wθ.e * _ < _
    have hk : vpi π (denExcept B C.n C.n) ≤ Risch.GK.C2.precK C B mc π :=
      le_trans (Nat.le_add_left _ _) (Risch.GK.C2.vpi_le_precK_N C B mc π)
    have : wθ.e * vpi π (denExcept B C.n C.n) ≤ Risch.GK.C2.emaxOf (Fk K) FDk (thetaCurve C.n mc u) π * Risch.GK.C2.precK C B mc π :=
      Nat.mul_le_mul he hk
    omega

/-- **C4-S1 (v2: `V` monic, as `hermC`'s is) (Trager p. 57; the `e_P` factor).** At every place `w` of C2's fibre over
a factor `π` of `V`, the reading `v` exists and `v/e_w` is a root of `R_fin` (in `ℚ(θ_w)`): the residue is `e_w` times a
root. -/
theorem readFin_root (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic) (π : Poly K)
    (hπ : π ∈ ((Fk K).factor R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK K Unit)
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places) :
    ∃ v, readFinC C B R w = some v ∧
      evalMod w.μ (resFinC C.n mc R) (nred w.μ (pCK (1 / (w.e : K)) * v)) = 0 := by
  classical
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := ((Fk K).spec _ hd).2.2 qe hqe
  have hdvd := dvd_of_mem_factorQ (Fk K) hd hqe
  set fw := Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmaxK hspan qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C B mc qe.1) hw
  have hμi : Irreducible (tp w.μ) := (Sk K).sound _ _ pc.μIrr
  haveI : Fact (Irreducible (tp w.μ)) := ⟨hμi⟩
  have hprec : w.e * vpi qe.1 (denExcept B C.n C.n) < w.ys.length :=
    prec_fibreC2 C B mc qe.1 w hw
  obtain ⟨Pf, -, hexp, -, -⟩ := Risch.GC.K.fibre_complete (S := Sk K) C B mc hB fw hfw
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hw
  obtain ⟨ε, hε, -⟩ := hexp i
  have hε' : IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε := hε
  have hεK' : ∀ a : K, ε (algebraMap K (FF C) a) =
      HahnSeries.C (algebraMap K (Kμ (fw.places.get i).μ) a) := fun a => by
    have h := hε.2.2.2 a
    simp only [RingEquiv.refl_apply] at h ⊢
    exact h
  exact readFin_root_W hB R hR hVm hdvd pc ε hε' hεK' hprec


/-- At a place of C2's fibre over a factor of `V`: `μ` monic and irreducible, `e ≥ 1`. -/
lemma fibre_mu (hB : checkMax C B mc = true) {g : Poly K} (hd : g ≠ 0) {π : Poly K}
    (hπ : π ∈ ((Fk K).factor g).map (·.1))
    {w : Risch.GC.K.PlaceWK K Unit}
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places) :
    (tp w.μ).Monic ∧ Irreducible (tp w.μ) ∧ 1 ≤ w.e := by
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hπ
  obtain ⟨hlc, hirr, -⟩ := ((Fk K).spec _ hd).2.2 qe hqe
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmaxK hspan qe.1 hlc hirr
  have pc := placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C B mc qe.1) hw
  exact ⟨Risch.GC.K.monic_of_lc pc.μlc, (Sk K).sound _ _ pc.μIrr, pc.e_pos⟩


/-- **S1 through an embedding.** -/
theorem fin_reading_root (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) (π : Poly K) (hπ : π ∈ ((Fk K).factor R.d).map (·.1))
    (w : Risch.GC.K.PlaceWK K Unit)
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places) :
    ∃ v, readFinC C B R w = some v ∧ ∃ y : Qb, Polynomial.aeval y (tp (resFinC C.n mc R)) = 0 ∧
      ∀ r : K, (y = algebraMap K Qb r ↔ v = pCK (w.e * r)) := by
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  obtain ⟨hμm, hirr, he⟩ := fibre_mu hB hd hπ hw
  have : Fact (Irreducible (tp w.μ)) := ⟨hirr⟩
  obtain ⟨v, hv, hev⟩ := readFin_root C B mc hB R hR hVm π hπ w hw
  obtain ⟨σ⟩ := exists_emb hirr
  set u := nred w.μ (pCK (1 / (w.e : K)) * v)
  have hroot : Polynomial.aeval (Risch.GC.K.ev w.μ u) (tp (resFinC C.n mc R)) = 0 := by
    have := congrArg (Risch.GC.K.ev w.μ) hev
    rwa [ev_evalMod hμm, map_zero] at this
  refine ⟨v, hv, σ (Risch.GC.K.ev w.μ u), ?_, fun r => ?_⟩
  · rw [Polynomial.aeval_algHom_apply, hroot, map_zero]
  · have hred : v = 0 ∨ ∃ x, v = nred w.μ x := readFinC_red (C := C) (B := B) (R := R) (w := w) hv
    have key := ev_u_iff hμm hirr.natDegree_pos hred (by omega : w.e ≠ 0) r
    rw [← key, ← σ.commutes r]
    exact σ.toRingHom.injective.eq_iff


/-- **C4-S2 (v2: `V` monic) (the converse of S1).** Every root `z ∈ ℚ̄` of `R_fin` is `σ(v/e_w)` for a place `w` of C2's
fibre over a factor `π` of `V`, its reading `v`, and an embedding `σ : ℚ(θ_w) → ℚ̄`. -/
theorem root_readFin (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic)
    (z : AlgebraicClosure K) (hz : Polynomial.aeval z (CPolynomial.toPoly (resFinC C.n mc R)) = 0) :
    ∃ π ∈ ((Fk K).factor R.d).map (·.1), ∃ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places, ∃ v,
      readFinC C B R w = some v ∧
      ∃ σ : AdjoinRoot (CPolynomial.toPoly w.μ) →ₐ[K] AlgebraicClosure K,
        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pCK (1 / (w.e : K)) * v)))) = z := by
  classical
  have hmaxQ : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxK : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  have hVs : (tp R.d).Separable := hR
  -- a root `α′` of `V` with `det(z·V′(α′)·I − M_A(α′)) = 0`
  have hPC := (resFinC_root_iff (Ck := AlgebraicClosure K) C.n mc R hVs hVm z).1 hz
  rw [PC, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hPC
  obtain ⟨α', hα', hdet0⟩ := Multiset.mem_map.1 hPC
  simp only [Function.comp_apply] at hdet0
  have hαV : Polynomial.aeval α' (tp R.d) = 0 := by
    rw [Polynomial.mem_roots (hVm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      at hα'
    exact hα'
  have hV' : Polynomial.aeval α' (derivative (tp R.d)) ≠ 0 := hVs.aeval_derivative_ne_zero hαV
  set lam := z * Polynomial.aeval α' (derivative (tp R.d))
  -- the ring map `φ : O → ℚ̄`
  have hbO : ∀ j < C.n, bE C B j ∈ Risch.GC.K.OC C := fun j hj => Risch.GK.C3.bE_mem_OC hmaxK hspan ⟨j, hj⟩
  have hAO : vecL B C R.c ∈ Risch.GC.K.OC C :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbO j j.2) _
  set A' : Risch.GC.K.OC C := ⟨vecL B C R.c, hAO⟩
  have hdet : ((Matrix.scalar (Fin C.n) lam) - (Algebra.leftMulMatrix (bOC hmaxK hspan) A').map
      (Polynomial.aeval α' : K[X] →ₐ[K] AlgebraicClosure K)).det = 0 := by
    rw [← Matrix.det_transpose]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det] at hdet0
    convert hdet0 using 2
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, matZ, Matrix.of_apply, Polynomial.coe_evalRingHom,
      eval_sub, eval_C]
    rw [leftMulMatrix_bOC hB R.c hAO j i]
    by_cases h : i = j
    · subst h
      simp only [if_true, eval_mul, eval_C, eval_X, lam, mul_comm]
    · have h' : j ≠ i := fun e => h e.symm
      simp only [h, h', if_false, zero_sub, eval_zero]
  obtain ⟨φ, hφp, hφA⟩ := exists_hom_of_eigenK (bOC hmaxK hspan) α' A' lam hdet
  have hφx : φ (algebraMap K[X] (Risch.GC.K.OC C) X) = α' := by rw [hφp, Polynomial.aeval_X]
  -- the factor `π` and the prime `P = ker φ` over it
  obtain ⟨qe, hqe, hqα⟩ := exists_factor_root (Fk K) hd hαV
  obtain ⟨hlc, hirr, -⟩ := ((Fk K).spec _ hd).2.2 qe hqe
  have hπm : (tp qe.1).Monic := Risch.GC.K.monic_of_lc hlc
  have hφQ : φ.comp (algebraMap K[X] (Risch.GC.K.OC C)) = (Polynomial.aeval α' : K[X] →ₐ[K] _).toRingHom :=
    RingHom.ext fun p => by rw [RingHom.comp_apply, hφp]; rfl
  set P := RingHom.ker φ
  have hmin : minpoly K α' = tp qe.1 := (minpoly.eq_of_irreducible_of_monic hirr hqα hπm).symm
  have hLO : P.LiesOver (Ideal.span {tp qe.1}) := by
    refine ⟨?_⟩
    ext p
    rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_span_singleton, ← hmin,
      minpoly.dvd_iff, ← RingHom.comp_apply, hφQ]
    rfl
  -- C2's place at `P`
  set fw := Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc qe.1
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hB hmaxK hspan qe.1 hlc hirr
  have hfπ : fw.π = qe.1 := Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C B mc qe.1
  obtain ⟨Pf, -, hexp, -, hcover⟩ := Risch.GC.K.fibre_complete (S := Sk K) C B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcover P (RingHom.ker_isPrime φ) (by rw [hfπ]; exact hLO)
  set w := fw.places.get i
  have hw : w ∈ fw.places := List.get_mem _ _
  have hdvd := dvd_of_mem_factorQ (Fk K) hd hqe
  have pc := placeCheck_ofK hfw hfπ hw
  have hμi : Irreducible (tp w.μ) := (Sk K).sound _ _ pc.μIrr
  haveI : Fact (Irreducible (tp w.μ)) := ⟨hμi⟩
  haveI : Fact (Irreducible (tp w.μ)) := ⟨hμi⟩
  have hμm : (tp w.μ).Monic := Risch.GC.K.monic_of_lc pc.μlc
  have hprec : w.e * vpi qe.1 (denExcept B C.n C.n) < w.ys.length :=
    prec_fibreC2 C B mc qe.1 w hw
  obtain ⟨ε, hε, hPV⟩ := hexp i
  have hε' : IsExpansion C w (RingEquiv.refl _) ε := hε
  have hεK' : ∀ a : K, ε (algebraMap K (FF C) a) =
      HahnSeries.C (algebraMap K (Kμ w.μ) a) := fun a => by
    have h := hε.2.2.2 a
    simp only [RingEquiv.refl_apply] at h ⊢
    exact h
  -- the embedding `σ`
  have hcheck : Risch.GC.K.checkPlaceK (Sk K) C B fw.π w = true :=
    (Risch.GC.K.checkFibre_spec hfw).1 _ hw
  obtain ⟨σ, hσ⟩ := exists_sigma (Sk K) hmaxK hcheck hε hPV φ (by rw [← hi]) (fun a => by
    rw [IsScalarTower.algebraMap_apply K K[X] (Risch.GC.K.OC C), hφp]; exact (Polynomial.aeval α').commutes a)
  -- the reading and its value
  have hsA : ε (vecL B C R.c) = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.sigmaW hε A') :=
    (Risch.GC.K.ofPS_sigma (ε := ε) (ρ := Risch.GC.K.rhoW w) (hρ := Risch.GC.K.eps_algebraMap hε) A').symm
  obtain ⟨v, hv, hval⟩ := readFin_value_W hB R hR hVm hdvd pc ε hε' hεK' hprec _ hsA
  refine ⟨qe.1, List.mem_map.2 ⟨qe, hqe, rfl⟩, w, hw, v, hv, σ, ?_⟩
  -- `σ(α) = α′`
  have he : 1 ≤ w.e := pc.e_pos
  have hσα : σ (Risch.GC.K.ev w.μ w.α) = α' := by
    have h1 : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (algebraMap K[X] (Risch.GC.K.OC C) X)) =
        Risch.GC.K.ev w.μ w.α := by
      rw [Risch.GC.K.sigmaW, Risch.GC.K.sigma_algebraMap, Risch.GC.K.constantCoeff_rhoW he, Risch.GC.K.ev2,
        Polynomial.eval₂_X]
    rw [← h1, hσ, hφx]
  have hσv : σ (Risch.GC.K.ev w.μ v) = w.e * z := by
    have hval' : Risch.GC.K.ev w.μ v = (w.e : Risch.GC.K.Kμ w.μ) *
        PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε A') /
        Polynomial.aeval (Risch.GC.K.ev w.μ w.α) (derivative (tp R.d)) := hval
    rw [hval', map_div₀, map_mul, hσ A', hφA, map_natCast, ← Polynomial.aeval_algHom_apply, hσα]
    simp only [lam]
    field_simp
  change σ (Risch.GC.K.ev w.μ (nred w.μ (pCK (1 / (w.e : K)) * v))) = z
  rw [Risch.GC.K.ev_nred hμm, map_mul, map_mul]
  erw [Risch.GC.K.ev_pC]
  erw [σ.commutes]
  rw [hσv]
  have hne : (w.e : AlgebraicClosure K) ≠ 0 := by exact_mod_cast (by omega : w.e ≠ 0)
  simp only [one_div, map_inv₀, map_natCast]
  field_simp


/-- **S4, the finite half.** -/
theorem resFin_mono_iff (hB : checkMax C B mc = true) (R : BElt K) (hR : IsCoprime (tp R.d) (derivative (tp R.d)))
    (hVm : (tp R.d).Monic) :
    Risch.GK.M1.isMonoZ (resFinC C.n mc R) = true ↔
      ∀ π ∈ ((Fk K).factor R.d).map (·.1), ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places,
        readFinC C B R w = some 0 := by
  have hd : R.d ≠ 0 := by
    intro h0
    rw [h0, CPolynomial.toPoly_zero, Polynomial.derivative_zero] at hR
    exact not_isCoprime_zero_zero hR
  rw [isMonoZ_iff_roots (resFinC_monic C.n mc R hR hVm)]
  constructor
  · intro h π hπ w hw
    obtain ⟨v, hv, y, hy, hiff⟩ := fin_reading_root hB R hR hVm π hπ w hw
    have := (hiff 0).1 (by rw [h y hy, map_zero])
    rw [hv, this, mul_zero, pC_zero]
  · intro h z hz
    obtain ⟨π, hπ, w, hw, v, hv, σ, hσ⟩ := root_readFin C B mc hB R hR hVm z hz
    obtain ⟨hμm, -, -⟩ := fibre_mu hB hd hπ hw
    have hv0 : v = pCK 0 := by rw [pC_zero]; exact Option.some.inj (hv.symm.trans (h π hπ w hw))
    rw [← hσ, hv0]
    erw [sigma_u_pC hμm σ.toRingHom (fun a => σ.commutes a)]
    rw [mul_zero, map_zero]


lemma resInfC_eq {C : Curve K} (B : OrderBasis K) (R : BElt K) {Bi : OrderBasis K} {mci : MaxCert K}
    (h : Risch.GC.R2.finite C.atInf = some (Bi, mci)) :
    resInfC C B R = (((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R)).map normPoly := by
  unfold resInfC
  rw [h]
  change (((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) >>= fun zs => pure (normPoly zs)) = _
  cases ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) <;> rfl


/-- The setting at infinity, from the valid-curve hypotheses. -/
lemma inf_setting (hn : 2 ≤ C.n) (hl : C.low.length = C.n) :
    ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      ∀ a ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places,
        (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi, mci, hfin, hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  refine ⟨Bi, mci, hfin, fun a ha => ?_⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ _ ∧ w = a := ⟨a, ha, rfl⟩
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmaxI hspanI pXK (by simp [pXK])
    (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  have pc := placeCheck_ofK hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C.atInf Bi mci pXK) hw
  exact ⟨Risch.GC.K.monic_of_lc pc.μlc, (Sk K).sound _ _ pc.μIrr, pc.e_pos⟩

/-- **§28.21 (ii) on C2's fibre at infinity:** every reading at a place of the fibre succeeds. -/
theorem readInfC_isSome_fibre (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax C B mc = true) {R : BElt K} (hd : R.d ≠ 0) {Bi : OrderBasis K} {mci : MaxCert K}
    (hfin : Risch.GC.R2.finite C.atInf = some (Bi, mci))
    {w : Risch.GC.K.PlaceWK K Unit}
    (hw : w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places) : ∃ v, readInfC C B R w = some v := by
  have hirrI : Irreducible C.atInf.toPolyK := Risch.GC.R2.irreducible_atInf C hl (Fact.out)
  haveI : Fact (Irreducible C.atInf.toPolyK) := ⟨hirrI⟩
  obtain ⟨Bi', mci', hf', hBi⟩ := Risch.GC.R2.round2_total (C := C.atInf) hn (Risch.GC.R2.atInf_low_length C)
    (Risch.GC.R2.discOf_powBasis_ne_zero_of_irr C.atInf hirrI hn (Risch.GC.R2.atInf_low_length C))
  rw [hfin] at hf'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
  have hmax : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  have hmaxI : Risch.GC.K.BasisFacts C.atInf Bi mci :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hBi)
  have hspanI := Risch.GC.K.span_eq_integralClosure C.atInf Bi mci hBi
  have hfw := Risch.GK.C2.checkFibre_fibreC2 (Fk K) FDk (Sk K) hBi hmaxI hspanI pXK (by simp [pXK])
    (by rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X)
  exact readInfC_isSome hmax hd (checkPlaceK_of_fibre hfw (Risch.GK.C2.fibreC2_π (Fk K) FDk (Sk K) C.atInf Bi mci pXK) hw)

/-- **§28.21 (ii): the residue polynomial at infinity always exists** on a valid curve with a checked basis
(`resInfC = some`), so `resZeroC`/`resRatC` never fail on a missing reading at infinity. -/
theorem resInfC_isSome (hn : 2 ≤ C.n) (hl : C.low.length = C.n) {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax C B mc = true) {R : BElt K} (hd : R.d ≠ 0) : ∃ p, resInfC C B R = some p := by
  obtain ⟨Bi, mci, hfin, -⟩ := inf_setting hn hl
  rw [resInfC_eq B R hfin]
  obtain ⟨zs, hzs⟩ := mapM_some_of (infEntry C B R) ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places) (fun a ha => by
    obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ _ ∧ w = a := ⟨a, ha, rfl⟩
    obtain ⟨v, hv⟩ := readInfC_isSome_fibre hn hl hB hd hfin hw
    simp [infEntry, hv])
  exact ⟨_, by rw [hzs]; rfl⟩

/-- The entries' `μ` are monic. -/
lemma entries_monic {Bi : OrderBasis K} {mci : MaxCert K} (B : OrderBasis K) (R : BElt K)
    (hfac : ∀ a ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places,
      (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e) {zs : List (Poly K × Poly K)}
    (hzs : ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) = some zs) :
    ∀ p ∈ zs, (tp p.1).Monic := fun p hp => by
  obtain ⟨a, ha, hfa⟩ := (mapM_mem _ _ _ hzs).2 p hp
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hfa
  exact (hfac a ha).1

/-- **Readings → roots of `R_∞`:** each reading `v` gives a root `y` with `y = r ↔ v = e·r`. -/
lemma inf_reading_root {Bi : OrderBasis K} {mci : MaxCert K} (B : OrderBasis K) (R : BElt K)
    (hfac : ∀ a ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places,
      (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e) {zs : List (Poly K × Poly K)}
    (hzs : ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) = some zs)
    (a : Risch.GC.K.PlaceWK K Unit) (ha : a ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places) :
    ∃ v, readInfC C B R a = some v ∧ ∃ y : Qb, Polynomial.aeval y (tp (normPoly zs)) = 0 ∧
      ∀ r : K, (y = algebraMap K Qb r ↔ v = pCK (a.e * r)) := by
  obtain ⟨hμm, hirr, he⟩ := hfac a ha
  haveI : Fact (Irreducible (tp a.μ)) := ⟨hirr⟩
  obtain ⟨b, hb, hfb⟩ := (mapM_mem _ _ _ hzs).1 a ha
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hfb
  obtain ⟨σ⟩ := exists_emb hirr
  refine ⟨v, hv, σ (Risch.GC.K.ev a.μ (nred a.μ (pCK (1 / (a.e : K)) * v))), ?_, fun r => ?_⟩
  · refine (normPoly_root_iff zs (entries_monic B R hfac hzs) _).2
      ⟨_, hb, σ (AdjoinRoot.root (tp a.μ)), ?_, ?_⟩
    · change Polynomial.aeval (σ (AdjoinRoot.root (tp a.μ))) (tp a.μ) = 0
      rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
      erw [AdjoinRoot.eval₂_root]
      rw [map_zero]
    · change _ = Polynomial.aeval (σ (AdjoinRoot.root (tp a.μ))) (tp (nred a.μ (pCK (1 / (a.e : K)) * v)))
      rw [Polynomial.aeval_algHom_apply]
      erw [AdjoinRoot.aeval_eq]
      rfl
  · rw [emb_eq_iff σ, ev_u_iff hμm hirr.natDegree_pos (readInfC_red hv) (by omega : a.e ≠ 0) r]

/-- **Roots of `R_∞` → readings:** every root is `σ(u)` for some entry. -/
lemma inf_root_reading {Bi : OrderBasis K} {mci : MaxCert K} (B : OrderBasis K) (R : BElt K)
    (hfac : ∀ a ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places,
      (tp a.μ).Monic ∧ Irreducible (tp a.μ) ∧ 1 ≤ a.e) {zs : List (Poly K × Poly K)}
    (hzs : ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) = some zs)
    (z : Qb) (hz : Polynomial.aeval z (tp (normPoly zs)) = 0) :
    ∃ a ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places, ∃ v, readInfC C B R a = some v ∧
      ∃ σ : AdjoinRoot (tp a.μ) →ₐ[K] Qb, σ (Risch.GC.K.ev a.μ (nred a.μ (pCK (1 / (a.e : K)) * v))) = z := by
  obtain ⟨p, hp, θ, hθ, rfl⟩ := (normPoly_root_iff zs (entries_monic B R hfac hzs) z).1 hz
  obtain ⟨a, ha, hfa⟩ := (mapM_mem _ _ _ hzs).2 p hp
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hfa
  dsimp only at hθ ⊢
  refine ⟨a, ha, v, hv, AdjoinRoot.liftAlgHom (tp a.μ) (Algebra.ofId K Qb) θ
    (by rw [Polynomial.aeval_def] at hθ; exact hθ), ?_⟩
  rw [Risch.GC.K.ev_apply]
  erw [AdjoinRoot.liftAlgHom_mk]

/-- **S4, the half at infinity.** -/
theorem resInf_mono_iff (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (B : OrderBasis K) (R : BElt K) :
    (match resInfC C B R with | some p => Risch.GK.M1.isMonoZ p | none => false) = true ↔
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places, readInfC C B R w = some 0 := by
  obtain ⟨Bi, mci, hfin, hfac⟩ := inf_setting hn hl
  rw [resInfC_eq B R hfin]
  constructor
  · intro h
    refine ⟨Bi, mci, hfin, fun w hw => ?_⟩
    have ha := hw
    cases hzs : ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places).mapM (infEntry C B R) with
    | none => rw [hzs] at h; exact absurd h (by simp)
    | some zs =>
      rw [hzs] at h
      simp only [Option.map_some] at h
      have hm := normPoly_monic zs (entries_monic B R hfac hzs)
      obtain ⟨v, hv, y, hy, hiff⟩ := inf_reading_root B R hfac hzs _ ha
      have := (hiff 0).1 (by rw [(isMonoZ_iff_roots hm).1 h y hy, map_zero])
      rw [hv, this, mul_zero, pC_zero]
  · rintro ⟨Bi', mci', hfin', h⟩
    have hBB : (Bi, mci) = (Bi', mci') := Option.some.inj (hfin.symm.trans hfin')
    obtain ⟨hB1, hB2⟩ := Prod.mk.inj hBB
    subst hB1 hB2
    obtain ⟨zs, hzs⟩ := mapM_some_of (infEntry C B R) ((Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places) fun a ha => by
      obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ _ ∧ w = a := ⟨a, ha, rfl⟩
      simp [infEntry, h w hw]
    rw [hzs]
    simp only [Option.map_some]
    refine (isMonoZ_iff_roots (normPoly_monic zs (entries_monic B R hfac hzs))).2 fun z hz => ?_
    obtain ⟨a, ha, v, hv, σ, rfl⟩ := inf_root_reading B R hfac hzs z hz
    obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ _ ∧ w = a := ⟨a, ha, rfl⟩
    have hv0 : v = 0 := Option.some.inj (hv.symm.trans (h w hw))
    rw [hv0, ev_u (hfac _ ha).1, map_zero, mul_zero, map_zero]


/-- **C4-S4 v3.** `resZeroC` holds iff every reading, finite and at infinity, is zero. -/
theorem resZeroC_iff (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt K)
    (hR : IsCoprime (tp R.d) (derivative (tp R.d))) (hVm : (tp R.d).Monic) :
    resZeroC C B mc R = true ↔
      (∀ π ∈ ((Fk K).factor R.d).map (·.1), ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places,
        readFinC C B R w = some 0) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places, readInfC C B R w = some 0 := by
  rw [resZeroC, Bool.and_eq_true]
  exact and_congr (resFin_mono_iff hB R hR hVm) (resInf_mono_iff hn hl B R)


/-- **C4-S4 on `hermC`'s remainder** (no hypothesis on `V` left). -/
theorem resZeroC_iff_hermC (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (g : BElt K)
    (hg : g.d ≠ 0) :
    resZeroC C B mc (Risch.GK.C3.hermC C B g).r = true ↔
      (∀ π ∈ ((Fk K).factor (Risch.GK.C3.hermC C B g).r.d).map (·.1), ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C B mc π).places,
        readFinC C B (Risch.GK.C3.hermC C B g).r w = some 0) ∧
      ∃ Bi mci, Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
        ∀ w ∈ (Risch.GK.C2.fibreC2 (Fk K) FDk (Sk K) C.atInf Bi mci pXK).places, readInfC C B (Risch.GK.C3.hermC C B g).r w = some 0 :=
  resZeroC_iff hB hn hl _ (hermC_V hB g hg).2 (hermC_V hB g hg).1


end Risch.GK.C4
