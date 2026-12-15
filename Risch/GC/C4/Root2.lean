import Risch.GC.C4.Sigma
import Risch.GC.C2.ThetaBridge

/-!
# ADR 0065 C4-S2 assembled: every root of `R_fin` is `reading/e` at some place

* `leftMulMatrix_bOC`: the matrix of multiplication by `A` on C2's basis `bOC` is `M_Aᵀ`;
* **`root_readFin`** (C4-S2 v2: with `V` monic).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C2

local notation "tp" => CPolynomial.toPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- The matrix of multiplication by `A = Σ Aₖ bₖ` on `bOC` is the transpose of `M_A`. -/
lemma leftMulMatrix_bOC (hB : checkMax C B mc) (A : List PQ) (hA : vecL B C A ∈ Risch.GC.K.OC C) (i j : Fin C.n) :
    Algebra.leftMulMatrix (bOC (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
      (Risch.GC.K.span_eq_integralClosure C B mc hB)) ⟨vecL B C A, hA⟩ i j = tp (mget (multMat mc C.n A) j i) := by
  classical
  have hmaxQ : BasisFacts C B mc := checkMaxAt_basis (checkMaxAt_of_checkMax hB)
  set b := bOC (Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB))
    (Risch.GC.K.span_eq_integralClosure C B mc hB)
  set c : Fin C.n → ℚ[X] := fun k => tp (mget (multMat mc C.n A) j k)
  have hprod : (⟨vecL B C A, hA⟩ : Risch.GC.K.OC C) * b j = ∑ k : Fin C.n, c k • b k := by
    apply Subtype.ext
    change vecL B C A * (b j : FF C) = (Risch.GC.K.OC C).val (∑ k : Fin C.n, c k • b k)
    rw [map_sum]
    simp only [Subalgebra.coe_val, Subalgebra.coe_smul, b, bOC_apply, Risch.GC.K.bv]
    erw [vecL_mul_bE hmaxQ A j.2]
    rw [← Fin.sum_univ_eq_sum_range (fun k => algebraMap ℚ[X] (FF C)
      (tp (mget (multMat mc C.n A) j k)) * bE C B k)]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; rfl
  rw [Algebra.leftMulMatrix_eq_repr_mul, hprod, ← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]


/-- A root of `g` is a root of one of `factorQ g`'s factors. -/
lemma exists_factor_root {Ck : Type} [Field Ck] [Algebra ℚ Ck] {g : PQ} (hg : g ≠ 0) {α' : Ck}
    (h : Polynomial.aeval α' (tp g) = 0) : ∃ qe ∈ Risch.AlgC.factorQ g, Polynomial.aeval α' (tp qe.1) = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hex, -, -⟩ := Risch.AlgC.factorQ_spec g hg
  have hlc : g.leadingCoeff ≠ 0 := by
    rw [CPolynomial.leadingCoeff_toPoly]; exact leadingCoeff_ne_zero.2 (Risch.Poly.toPoly_ne_zero hg)
  rw [← hex, Risch.AlgC.expandF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, map_mul, Polynomial.aeval_C] at h
  have h2 : tp (((Risch.AlgC.factorQ g).map fun qe => qe.1 ^ qe.2).prod) =
      (((Risch.AlgC.factorQ g).map fun qe => qe.1 ^ qe.2).map tp).prod := by
    have := map_list_prod (CPolynomial.ringEquiv (R := ℚ)) ((Risch.AlgC.factorQ g).map fun qe => qe.1 ^ qe.2)
    exact this
  rw [h2, map_list_prod, List.map_map, List.map_map] at h
  rcases mul_eq_zero.1 h with h0 | h0
  · exact hlc ((map_eq_zero_iff _ (algebraMap ℚ Ck).injective).1 h0)
  · obtain ⟨x, hx, hx0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
    simp only [Function.comp_apply, CPolynomial.toPoly_pow, map_pow] at hx0
    exact hcon x hx (pow_eq_zero_iff'.1 hx0).1

/-- **C4-S2 (v2: `V` monic) (the converse of S1).** Every root `z ∈ ℚ̄` of `R_fin` is `σ(v/e_w)` for a place `w` of C2's
fibre over a factor `π` of `V`, its reading `v`, and an embedding `σ : ℚ(θ_w) → ℚ̄`. -/
theorem root_readFin (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMax C B mc = true) (R : BElt) (hR : IsCoprime (CPolynomial.toPoly R.d)
      (Polynomial.derivative (CPolynomial.toPoly R.d))) (hVm : (CPolynomial.toPoly R.d).Monic)
    (z : AlgebraicClosure ℚ) (hz : Polynomial.aeval z (CPolynomial.toPoly (resFinC C.n mc R)) = 0) :
    ∃ π ∈ (Risch.AlgC.factorQ R.d).map (·.1), ∃ w ∈ (fibreC2 F S C B mc π).places, ∃ v,
      readFinC C B R (ofK w) = some v ∧
      ∃ σ : AdjoinRoot (CPolynomial.toPoly w.μ) →+* AlgebraicClosure ℚ,
        σ (AdjoinRoot.mk _ (CPolynomial.toPoly (nred w.μ (pC (1 / (w.e : ℚ)) * v)))) = z := by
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
  have hPC := (resFinC_root_iff (Ck := AlgebraicClosure ℚ) C.n mc R hVs hVm z).1 hz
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
  have hbO : ∀ j < C.n, bE C B j ∈ Risch.GC.K.OC C := fun j hj => Risch.GC.C3.bE_mem_OC hmaxK hspan ⟨j, hj⟩
  have hAO : vecL B C R.c ∈ Risch.GC.K.OC C :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbO j j.2) _
  set A' : Risch.GC.K.OC C := ⟨vecL B C R.c, hAO⟩
  have hdet : ((Matrix.scalar (Fin C.n) lam) - (Algebra.leftMulMatrix (bOC hmaxK hspan) A').map
      (Polynomial.aeval α' : ℚ[X] →ₐ[ℚ] AlgebraicClosure ℚ)).det = 0 := by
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
  obtain ⟨φ, hφx, hφA⟩ := exists_hom_of_eigen (bOC hmaxK hspan) α' A' lam hdet
  -- the factor `π` and the prime `P = ker φ` over it
  obtain ⟨qe, hqe, hqα⟩ := exists_factor_root hd hαV
  obtain ⟨hlc, hirr, -⟩ := (Risch.AlgC.factorQ_spec _ hd).2.2 qe hqe
  have hπm : (tp qe.1).Monic := Risch.GC.K.monic_of_lc hlc
  have hφQ : φ.comp (algebraMap ℚ[X] (Risch.GC.K.OC C)) = (Polynomial.aeval α' : ℚ[X] →ₐ[ℚ] _).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
      have := RingHom.ext_rat (φ.comp ((algebraMap ℚ[X] (Risch.GC.K.OC C)).comp Polynomial.C))
        (algebraMap ℚ (AlgebraicClosure ℚ))
      exact congrArg (· a) this
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, hφx]
  set P := RingHom.ker φ
  have hmin : minpoly ℚ α' = tp qe.1 := (minpoly.eq_of_irreducible_of_monic hirr hqα hπm).symm
  have hLO : P.LiesOver (Ideal.span {tp qe.1}) := by
    refine ⟨?_⟩
    ext p
    rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_span_singleton, ← hmin,
      minpoly.dvd_iff, ← RingHom.comp_apply, hφQ]
    rfl
  -- C2's place at `P`
  set fw := fibreC2 F S C B mc qe.1
  have hfw := checkFibre_fibreC2 F S hB hmaxK hspan qe.1 hlc hirr
  have hfπ : fw.π = qe.1 := fibreC2_π F S C B mc qe.1
  obtain ⟨Pf, -, hexp, -, hcover⟩ := Risch.GC.K.fibre_complete (S := S) C B mc hB fw hfw
  obtain ⟨i, hi⟩ := hcover P (RingHom.ker_isPrime φ) (by rw [hfπ]; exact hLO)
  set w := fw.places.get i
  have hw : w ∈ fw.places := List.get_mem _ _
  have hdvd := dvd_of_mem_factorQ hd hqe
  have pc := placeCheck_ofK hfw hfπ hw
  have hμi : Irreducible (tp w.μ) := Risch.GC.irreducible_of_checkIrrQZ _ _ _ pc.μIrr
  haveI : Fact (Irreducible (tp w.μ)) := ⟨hμi⟩
  haveI : Fact (Irreducible (tp (ofK w).μ)) := ⟨hμi⟩
  have hμm : (tp w.μ).Monic := monic_of_checkIrrQZ pc.μIrr
  have hprec : (ofK w).e * (tp (denExcept B C.n C.n)).natDegree < (ofK w).ys.length := by
    have hlen := ys_length_fibreC2 C B mc qe.1 w hw
    have hen : w.e ≤ C.n := e_le_of_checkFibreK S C B fw hfw w hw
    change w.e * _ < w.ys.length
    rw [hlen, ← CPolynomial.natDegree_toPoly]
    have : w.e * (tp (denExcept B C.n C.n)).natDegree ≤ C.n * (tp (denExcept B C.n C.n)).natDegree :=
      Nat.mul_le_mul_right _ hen
    rw [← CPolynomial.natDegree_toPoly] at this
    nlinarith
  obtain ⟨ε, hε, hPV⟩ := hexp i
  have hε' : IsExpansion C (ofK w) (RingEquiv.refl _) ε := ⟨hε.1, hε.2.1, hε.2.2.1⟩
  have hεK' : ∀ a : ℚ, ε (algebraMap ℚ (FF C) a) =
      HahnSeries.C (algebraMap ℚ (Kμ (ofK w).μ) a) := fun a => by
    have h := hε.2.2.2 a
    simp only [eq_ratCast, RingEquiv.refl_apply] at h ⊢
    exact h
  -- the embedding `σ`
  have hcheck : Risch.GC.K.checkPlaceK S C B fw.π w = true :=
    (Risch.GC.K.checkFibre_spec hfw).1 _ hw
  obtain ⟨σ, hσ⟩ := exists_sigma S hmaxK hcheck hε hPV φ (by rw [← hi])
  -- the reading and its value
  have hsA : ε (vecL B C R.c) = HahnSeries.ofPowerSeries ℤ _ (Risch.GC.K.sigmaW hε A') :=
    (Risch.GC.K.ofPS_sigma (ε := ε) (ρ := Risch.GC.K.rhoW w) (hρ := Risch.GC.K.eps_algebraMap hε) A').symm
  obtain ⟨v, hv, hval⟩ := readFin_value_W hB R hR hVm hdvd pc ε hε' hεK' hprec _ hsA
  refine ⟨qe.1, List.mem_map.2 ⟨qe, hqe, rfl⟩, w, hw, v, hv, σ.toRingHom, ?_⟩
  -- `σ(α) = α′`
  have he : 1 ≤ w.e := pc.e_pos
  have hσα : σ (Risch.GC.K.ev w.μ w.α) = α' := by
    have h1 : PowerSeries.constantCoeff (Risch.GC.K.sigmaW hε (algebraMap ℚ[X] (Risch.GC.K.OC C) X)) =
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
  change σ (Risch.GC.K.ev w.μ (nred w.μ (pC (1 / (w.e : ℚ)) * v))) = z
  rw [Risch.GC.K.ev_nred hμm, map_mul, map_mul]
  erw [Risch.GC.K.ev_pC]
  erw [σ.commutes]
  rw [hσv]
  have hne : (w.e : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast (by omega : w.e ≠ 0)
  simp only [one_div, map_inv₀, map_natCast]
  field_simp

end Risch.GC.C4
