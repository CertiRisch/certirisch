import Risch.GK.BC.BCMap
import Risch.AlgC.M1.P2
import Risch.G5.K.IntBasis
import Risch.GC.K.Maximal
/-!
# ADR 0065 GK group 4: base-changed bases along `φ` (generic `Risch/AlgC/M2/Bases.lean`, the parts the support
base change needs; the ℚ lemmas are its instances at `φ = Rat.castHom K`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.BC
open Polynomial CompPoly Risch.GC
variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K)
lemma cb_lget_map (u : List (Poly K₀)) (i : ℕ) :
    lget (u.map ((CM.pm φ))) i = ((CM.pm φ)) (lget u i) := by
  unfold lget
  rw [← List.getD_map u 0 (((CM.pm φ))), map_zero]

lemma cb_getD_map_nil {α β : Type} (l : List (List α)) (f : α → β) (n : ℕ) :
    (l.map (List.map f)).getD n [] = (l.getD n []).map f := by
  have := List.getD_map l [] (n := n) (List.map f)
  simpa using this

lemma cb_num_bc (B : OrderBasis K₀) (j : ℕ) :
    ((CM.mapB φ) B).num.getD j [] = (B.num.getD j []).map ((CM.pm φ)) :=
  cb_getD_map_nil B.num _ j

lemma cb_den_bc (B : OrderBasis K₀) (j : ℕ) :
    lget ((CM.mapB φ) B).den j = ((CM.pm φ)) (lget B.den j) :=
  cb_lget_map φ B.den j

lemma cb_one_bc (mc : MaxCert K₀) (j : ℕ) :
    lget ((CM.mapMC φ) mc).one j = ((CM.pm φ)) (lget mc.one j) :=
  cb_lget_map φ mc.one j

lemma cb_m3_bc (mc : MaxCert K₀) (i j k : ℕ) :
    m3 ((CM.mapMC φ) mc) i j k = ((CM.pm φ)) (m3 mc i j k) := by
  unfold m3
  show lget (((mc.m.map (·.map (·.map ((CM.pm φ))))).getD i []).getD j []) k = _
  rw [cb_getD_map_nil, cb_getD_map_nil]
  exact cb_lget_map φ _ k

lemma cb_detAux_map (a : ℕ → ℕ → (Poly K₀)) (rs cols : List ℕ) :
    detAux (fun i j => ((CM.pm φ)) (a i j)) rs cols = ((CM.pm φ)) (detAux a rs cols) := by
  induction rs generalizing cols with
  | nil => simp [detAux]
  | cons r rs ih =>
    simp only [detAux, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_mul, ih]
    congr 2
    split_ifs <;> simp

lemma cb_mget_map (A : Mat K₀) (i j : ℕ) :
    mget (A.map (List.map ((CM.pm φ)))) i j = ((CM.pm φ)) (mget A i j) := by
  unfold mget
  rw [cb_getD_map_nil]
  exact cb_lget_map φ _ j

lemma cb_mdet_map (A : Mat K₀) (n : ℕ) : mdet (A.map (List.map ((CM.pm φ)))) n = ((CM.pm φ)) (mdet A n) := by
  unfold mdet
  rw [show mget (A.map (List.map ((CM.pm φ)))) = fun i j => ((CM.pm φ)) (mget A i j) from
    funext fun i => funext fun j => cb_mget_map φ A i j]
  exact cb_detAux_map φ _ _ _

section Transfer
variable (C : Curve K₀) (D : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible D.toPolyK)]
  (ψ : FF C →+* FF D) (hy : ψ (yF C) = yF D)
  (hr : ∀ r, ψ (algebraMap (RatFunc K₀) (FF C) r) = algebraMap (RatFunc K) (FF D) (ratBC φ r))
omit hy in
include hr in
lemma cb_psi_poly (p : K₀[X]) :
    ψ (algebraMap K₀[X] (FF C) p) = algebraMap K[X] (FF D) (p.map φ) := by
  rw [IsScalarTower.algebraMap_apply K₀[X] (RatFunc K₀) (FF C), hr, ratBC_algebraMap,
    ← IsScalarTower.algebraMap_apply]

include hy hr in
lemma cb_psi_yval (u : List (Poly K₀)) :
    ψ (Risch.GC.K.yval C u) = Risch.GC.K.yval D (u.map ((CM.pm φ))) := by
  simp only [Risch.GC.K.yval, Risch.GC.K.toPolyY, eval₂_finsetSum, eval₂_mul, eval₂_C,
    eval₂_X_pow, map_sum, map_mul, map_pow, hy, List.length_map, cb_lget_map,
    CPolynomial.toPoly_mapRingHom, cb_psi_poly φ C D ψ hr]

include hy hr in
lemma cb_psi_bE (B : OrderBasis K₀) (j : ℕ) :
    ψ (Risch.GC.K.bE C B j) = Risch.GC.K.bE D ((CM.mapB φ) B) j := by
  simp only [Risch.GC.K.bE, map_mul, map_inv₀, cb_psi_yval φ C D ψ hy hr, cb_psi_poly φ C D ψ hr,
    cb_num_bc, cb_den_bc, CPolynomial.toPoly_mapRingHom]

include hy hr in
theorem cb_basisFacts_transfer (hn : D.n = C.n) (hlow : D.low = C.low.map ((CM.pm φ)))
    {B : OrderBasis K₀} {mc : MaxCert K₀} (h : Risch.GC.K.BasisFacts C B mc) :
    Risch.GC.K.BasisFacts D ((CM.mapB φ) B) ((CM.mapMC φ) mc) := by
  obtain ⟨⟨hv, hlen, hden, hmul, hone⟩, hdet⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hn, hlow, List.length_map]; exact hv
  · intro j hj
    rw [hn] at hj ⊢
    rw [cb_num_bc, List.length_map]; exact hlen j hj
  · intro j hj
    rw [hn] at hj
    rw [cb_den_bc]
    exact fun h0 => hden j hj ((mapRingHom_eq_zero_iff φ _).1 h0)
  · intro i hi j hj
    rw [hn] at hi hj ⊢
    rw [← cb_psi_bE φ C D ψ hy hr, ← cb_psi_bE φ C D ψ hy hr, ← map_mul, hmul i hi j hj, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, cb_psi_bE φ C D ψ hy hr, cb_psi_poly φ C D ψ hr, cb_m3_bc,
      CPolynomial.toPoly_mapRingHom]
  · rw [hn, ← map_one ψ, hone, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, cb_psi_bE φ C D ψ hy hr, cb_psi_poly φ C D ψ hr, cb_one_bc,
      CPolynomial.toPoly_mapRingHom]
  · rw [hn]
    simp only [cb_num_bc, cb_lget_map φ]
    have e : ((List.range C.n).map fun i => (List.range C.n).map fun j =>
        ((CM.pm φ)) (lget (B.num.getD j []) i)) = ((List.range C.n).map fun i => (List.range C.n).map
          fun j => lget (B.num.getD j []) i).map (List.map ((CM.pm φ))) := by
      simp only [List.map_map, Function.comp_def]
    rw [e, cb_mdet_map]
    exact fun h0 => hdet ((mapRingHom_eq_zero_iff φ _).1 h0)

end Transfer
section Instances
variable (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
lemma cb_bcMapInf_algebraMap (r : RatFunc K₀) :
    bcMapInf φ C (algebraMap (RatFunc K₀) (FF C.atInf) r) =
      algebraMap (RatFunc K) (FF (CM.mapC φ C).atInf) (ratBC φ r) :=
  AdjoinRoot.lift_of _

end Instances
section Span
lemma cb_squarefree_map {f : (Poly K₀)} (hsq : Squarefree (CPolynomial.toPoly f)) :
    Squarefree (CPolynomial.toPoly (((CM.pm φ)) f)) := by
  rw [CPolynomial.toPoly_mapRingHom]
  have hsep : (CPolynomial.toPoly f).Separable := PerfectField.separable_iff_squarefree.2 hsq
  exact (hsep.map (f := φ)).squarefree

end Span
end Risch.GK.BC
