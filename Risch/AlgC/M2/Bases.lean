import Risch.AlgC.M2.BCMap
import Risch.AlgC.M2.BCData
import Risch.AlgC.M1.P2
import Risch.G5.K.IntBasis
import Risch.GC.K.Maximal
import Risch.GK.BC.Bases

/-!
# ADR 0058 part A, S3, bridge B2: the closed-form bases, base-changed to `K`

`OrderBasis.bc`, `MaxCert.bc` (coefficients mapped along `ℚ → K`); the transfer of `BasisFacts`
along a ring hom `FF C → FF D` fixing `y` and `ratBC` on `ℚ(x)` (`cb_basisFacts_transfer`); the two
instances on `C.baseChange K` and its chart at infinity; the span equality over `K` (`cb_powB_span`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC
open scoped Risch.GK.BC.RatInst

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma cb_lget_map (u : List PQ) (i : ℕ) :
    lget (u.map (mapP (K := K))) i = (mapP (K := K)) (lget u i) :=
  Risch.GK.BC.cb_lget_map (Rat.castHom K) u i

lemma cb_getD_map_nil {α β : Type} (l : List (List α)) (f : α → β) (n : ℕ) :
    (l.map (List.map f)).getD n [] = (l.getD n []).map f :=
  Risch.GK.BC.cb_getD_map_nil l f n

lemma cb_num_bc (B : OrderBasis) (j : ℕ) :
    (OrderBasis.bc (K := K) B).num.getD j [] = (B.num.getD j []).map (mapP (K := K)) :=
  Risch.GK.BC.cb_num_bc (Rat.castHom K) B j

lemma cb_den_bc (B : OrderBasis) (j : ℕ) :
    lget (OrderBasis.bc (K := K) B).den j = (mapP (K := K)) (lget B.den j) :=
  Risch.GK.BC.cb_den_bc (Rat.castHom K) B j

lemma cb_one_bc (mc : MaxCert) (j : ℕ) :
    lget (MaxCert.bc (K := K) mc).one j = (mapP (K := K)) (lget mc.one j) :=
  Risch.GK.BC.cb_one_bc (Rat.castHom K) mc j

lemma cb_m3_bc (mc : MaxCert) (i j k : ℕ) :
    m3 (MaxCert.bc (K := K) mc) i j k = (mapP (K := K)) (m3 mc i j k) :=
  Risch.GK.BC.cb_m3_bc (Rat.castHom K) mc i j k

/-! ### `mdet` commutes with ring homs -/

lemma cb_detAux_map (a : ℕ → ℕ → PQ) (rs cols : List ℕ) :
    detAux (fun i j => (mapP (K := K)) (a i j)) rs cols = (mapP (K := K)) (detAux a rs cols) :=
  Risch.GK.BC.cb_detAux_map (Rat.castHom K) a rs cols

lemma cb_mget_map (A : Mat) (i j : ℕ) :
    mget (A.map (List.map (mapP (K := K)))) i j = (mapP (K := K)) (mget A i j) :=
  Risch.GK.BC.cb_mget_map (Rat.castHom K) A i j

lemma cb_mdet_map (A : Mat) (n : ℕ) : mdet (A.map (List.map (mapP (K := K)))) n = (mapP (K := K)) (mdet A n) :=
  Risch.GK.BC.cb_mdet_map (Rat.castHom K) A n

/-! ### The transfer of `BasisFacts` -/

section Transfer

variable (C : Curve) (D : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible D.toPolyK)]
  (ψ : FF C →+* FF D) (hy : ψ (yF C) = yF D)
  (hr : ∀ r, ψ (algebraMap (RatFunc ℚ) (FF C) r) = algebraMap (RatFunc K) (FF D) (ratBC K r))

include hr in
lemma cb_psi_poly (p : ℚ[X]) :
    ψ (algebraMap ℚ[X] (FF C) p) = algebraMap K[X] (FF D) (p.map (Rat.castHom K)) :=
  Risch.GK.BC.cb_psi_poly (Rat.castHom K) C D ψ hr p

include hy hr in
lemma cb_psi_yval (u : List PQ) :
    ψ (Risch.GC.K.yval C u) = Risch.GC.K.yval D (u.map (mapP (K := K))) :=
  Risch.GK.BC.cb_psi_yval (Rat.castHom K) C D ψ hy hr u

include hy hr in
lemma cb_psi_bE (B : OrderBasis) (j : ℕ) :
    ψ (Risch.GC.K.bE C B j) = Risch.GC.K.bE D (OrderBasis.bc (K := K) B) j :=
  Risch.GK.BC.cb_psi_bE (Rat.castHom K) C D ψ hy hr B j

include hy hr in
/-- **The transfer of `BasisFacts`** along a ring hom `FF C → FF D` with `y ↦ y` and `ratBC` on
`ℚ(x)`, for `D` the coefficientwise image of `C`. -/
theorem cb_basisFacts_transfer (hn : D.n = C.n) (hlow : D.low = C.low.map (mapP (K := K)))
    {B : OrderBasis} {mc : MaxCert} (h : Risch.GC.K.BasisFacts C B mc) :
    Risch.GC.K.BasisFacts D (OrderBasis.bc (K := K) B) (MaxCert.bc (K := K) mc) :=
  Risch.GK.BC.cb_basisFacts_transfer (Rat.castHom K) C D ψ hy hr hn hlow h

end Transfer

/-! ### The two instances: `powB` on `C.baseChange K`, `biInf` on its chart at infinity -/

section Instances

variable (K)
variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

lemma cb_bcMapInf_algebraMap (r : RatFunc ℚ) :
    bcMapInf K C (algebraMap (RatFunc ℚ) (FF C.atInf) r) =
      algebraMap (RatFunc K) (FF (C.baseChange K).atInf) (ratBC K r) :=
  Risch.GK.BC.cb_bcMapInf_algebraMap (Rat.castHom K) C r

/-- `cb_basisFacts_powB` from (c0)–(c1) (generalized in place, ADR 0060 S3). -/
theorem cb_basisFacts_powB_of (hC : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) :
    Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc (K := K) (powB C.n))
      (MaxCert.bc (K := K) (M1.mcPow C)) :=
  cb_basisFacts_transfer C (C.baseChange K) (bcMap K C) (bcMap_y K C) (bcMap_algebraMap K C) rfl rfl
    (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis hC))

/-- **`BasisFacts` for the power basis over `K`** (finite places). -/
theorem cb_basisFacts_powB (h : M1.superM1 C = true) :
    Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc (K := K) (powB C.n))
      (MaxCert.bc (K := K) (M1.mcPow C)) :=
  cb_basisFacts_powB_of K C (M1.checkC01_mcPow C h)

/-- `cb_basisFacts_biInf` from (c0)–(c1) (generalized in place, ADR 0060 S3). -/
theorem cb_basisFacts_biInf_of (hC : M1.checkC01 C.atInf (M1.biInf C) (M1.mcInf C) = true) :
    Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc (K := K) (M1.biInf C))
      (MaxCert.bc (K := K) (M1.mcInf C)) :=
  cb_basisFacts_transfer C.atInf (C.baseChange K).atInf (bcMapInf K C) (bcMapInf_y K C)
    (cb_bcMapInf_algebraMap K C) (by rw [atInf_baseChange]; rfl) (by rw [atInf_baseChange]; rfl)
    (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis hC))

/-- **`BasisFacts` for the basis at infinity over `K`.** -/
theorem cb_basisFacts_biInf (h : M1.superM1 C = true) :
    Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc (K := K) (M1.biInf C))
      (MaxCert.bc (K := K) (M1.mcInf C)) :=
  cb_basisFacts_biInf_of K C (M1.checkC01_mcInf C h)

end Instances

/-! ### The span equality over `K` (port of M1's `powB_span`) -/

section Span

variable (K)

lemma cb_superF_bc (C : Curve) {f : PQ} (hf : G5.superF C = some f) :
    Risch.GC.K.superF (C.baseChange K) = some ((mapP (K := K)) f) := by
  unfold G5.superF at hf
  split_ifs at hf with h
  simp only [Option.some.injEq] at hf
  subst hf
  have hV : (C.baseChange K).Valid = C.Valid := by
    simp only [Curve.Valid, Curve.baseChange, List.length_map]
    rfl
  have hD : ((C.baseChange K).low.drop 1).all (· == 0) = (C.low.drop 1).all (· == 0) := by
    simp only [Curve.baseChange, List.map_drop.symm, List.all_map]
    congr 1
    funext a
    simp only [Function.comp_apply, beq_eq_beq]
    exact mapRingHom_eq_zero_iff K a
  unfold Risch.GC.K.superF
  rw [hV, hD, ite_eq_left h, map_neg]
  congr 2
  have := List.getD_map C.low 0 (n := 0) (mapP (K := K))
  rwa [map_zero] at this

/-- `f` squarefree over ℚ stays squarefree over `K` (characteristic 0). -/
lemma cb_squarefree_map {f : PQ} (hsq : Squarefree (CPolynomial.toPoly f)) :
    Squarefree (CPolynomial.toPoly ((mapP (K := K)) f)) :=
  Risch.GK.BC.cb_squarefree_map (Rat.castHom K) hsq

variable (C : Curve) [Fact (Irreducible (C.baseChange K).toPolyK)]

/-- The base-changed power basis's `j`-th element is `yʲ`. -/
lemma cb_powB_bc_elem (j : Fin (C.baseChange K).n) :
    (OrderBasis.bc (K := K) (powB C.n)).elem (C.baseChange K) j = yF (C.baseChange K) ^ (j : ℕ) := by
  have hj : (j : ℕ) < C.n := j.2
  rw [OrderBasis.elem, cb_den_bc, M1.lget_powB_den C.n j hj, map_one, CPolynomial.toPoly_one,
    map_one, map_one, inv_one, mul_one]
  rw [Finset.sum_eq_single (j : ℕ)]
  · rw [cb_num_bc, cb_lget_map, M1.lget_powB_num C.n j j hj, ite_eq_left ⟨rfl, hj⟩, map_one,
      CPolynomial.toPoly_one, map_one, map_one, one_mul]
  · intro i _ hij
    rw [cb_num_bc, cb_lget_map, M1.lget_powB_num C.n j i hj, ite_eq_right (fun h => hij h.1.symm),
      map_zero, CPolynomial.toPoly_zero, map_zero, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- `cb_powB_span` from its inputs (generalized in place, ADR 0060 S3). -/
theorem cb_powB_span_of {f0 : PQ} (hf0 : Risch.G5.superF C = some f0) (hsq0 : Squarefree (CPolynomial.toPoly f0)) :
    (OrderBasis.bc (K := K) (powB C.n)).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule := by
  set D := C.baseChange K
  have hf : Risch.GC.K.superF D = some ((mapP (K := K)) f0) := cb_superF_bc K C hf0
  have hsq := cb_squarefree_map (K := K) hsq0
  set f := (mapP (K := K)) f0
  apply le_antisymm
  · rw [OrderBasis.span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [cb_powB_bc_elem]
    exact (integralClosure (Polynomial K) (FF D)).pow_mem (Risch.GC.K.isIntegral_yF D) _
  · intro z hzint
    have hn : 2 ≤ D.n := G5.K.two_le_n_of_superFK hf
    have hF0 : CPolynomial.toPoly f ≠ 0 := hsq.ne_zero
    obtain ⟨c, hc, hdisc⟩ := G5.K.discr_pbYK D hf
    have h1 := Algebra.discr_mul_isIntegral_mem_adjoin (RatFunc K) (B := G5.K.pbY D)
      (by rw [G5.K.pbY_genK]; exact Risch.GC.K.isIntegral_yF D) hzint
    rw [hdisc, G5.K.pbY_genK, algebraMap_smul] at h1
    have hmem := G5.K.mem_adjoin_of_smulK D hf hsq _ (mul_ne_zero (Polynomial.C_ne_zero.2 hc)
      (pow_ne_zero _ hF0)) (fun q hq hqd => hq.dvd_of_dvd_pow
        ((Polynomial.isUnit_C.2 (Ne.isUnit hc)).dvd_mul_left.1 hqd)) z hzint h1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨P, hP⟩ := hmem
    have hdegT : D.toPoly.natDegree = D.n := by
      rw [G5.K.toPoly_of_superFK D hf, Polynomial.natDegree_X_pow_sub_C]
    have hQ : aeval (yF D) (P %ₘ D.toPoly) = z := by
      rw [aeval_modByMonic_eq_self_of_root (G5.K.aeval_yF_toPolyK D)]; exact hP
    have hdeg : (P %ₘ D.toPoly).natDegree < D.n := by
      have := natDegree_modByMonic_lt P (Risch.GC.K.toPoly_monic D) (fun h => by
        have := congrArg Polynomial.natDegree h; rw [hdegT, natDegree_one] at this; omega)
      rwa [hdegT] at this
    rw [← hQ, aeval_eq_sum_range' hdeg, OrderBasis.span]
    refine Submodule.sum_mem _ fun k hk => ?_
    have := cb_powB_bc_elem K C ⟨k, Finset.mem_range.1 hk⟩
    rw [← this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **M1-S4 over `K`.** On G5's curves the base-changed power basis spans the integral closure of
`K[x]` in `FF (C.baseChange K)`. -/
theorem cb_powB_span (h : M1.superM1 C = true) :
    (OrderBasis.bc (K := K) (powB C.n)).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule := by
  obtain ⟨f0, hf0, hsq0⟩ := M1.squarefree_of_superM1 h
  exact cb_powB_span_of K C hf0 hsq0

end Span

end Risch.AlgC.M2
