import Risch.AlgC.M4.P7.InfSpecP
import Risch.AlgC.M4.P6.DegZero

/-!
# ADR 0062 P7 (A3, step 9): specialization of orders on P

For `F, B ∈ ℤ_p[x][y]` (P's shape, `F` monic of degree `n`, `deg_y B < n`) with good reduction and both resultants
nonzero, and `Z` any finite set of `𝕂`-points of `F = 0` containing the zeros of `B` and the points at infinity:
at every point `P̄` of `F̄ = 0`, `ord_{P̄}(B̄) = Σ_{P ∈ Z, P ↦ P̄} ord_P(B)` (`spec_eq`).

* `≤` at every point (`spec_le`): the affine bound `ordAff_red_le_aff` where `ξ̄` is a root of `Res_y(F̄, B̄)`
  (elsewhere `ord_{P̄}(B̄) = 0`), and `ordInf_red_le` at infinity;
* both sides sum to `0` over all points (`sum_ordP_zero` over `𝓀` and over `𝕂`), so `≤` is `=`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued Risch.JacK Risch.G5 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M3

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

/-- A root of a monic polynomial over `F_p[x]`, at an algebraic `ξ`, is algebraic. -/
lemma integral_of_fibre_root (Q : (ZMod p)[X][X]) (hQ : Q.Monic) {ξ η : 𝓀[𝕂]}
    (hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξ = 0)
    (hη : evalAt (Q.map (mapRingHom zmodK)) ξ η = 0) :
    ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval η = 0 := by
  let _ : Algebra (ZMod p) 𝓀[𝕂] := zmodK.toAlgebra
  have hI : ∀ z : 𝓀[𝕂], IsIntegral (ZMod p) z ↔
      ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval z = 0 := fun z => by
    constructor
    · rintro ⟨g, hg, h⟩; exact ⟨g, hg, by rw [eval_map]; exact h⟩
    · rintro ⟨g, hg, h⟩; exact ⟨g, hg, by rw [← eval_map]; exact h⟩
  have hξi : IsIntegral (ZMod p) ξ := (hI ξ).2 hξ
  have hal : ∀ a : ZMod p, IsIntegral (ZMod p) (zmodK a) := fun a => isIntegral_algebraMap (x := a)
  have hfi : ∀ q : (ZMod p)[X], IsIntegral (ZMod p) ((q.map zmodK).eval ξ) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.map_C, eval_C]; exact hal a
    | add q r hq hr => rw [Polynomial.map_add, eval_add]; exact hq.add hr
    | monomial k a _ =>
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, eval_mul, eval_C,
        eval_pow, eval_X]
      exact (hal a).mul (hξi.pow (k + 1))
  set A := integralClosure (ZMod p) 𝓀[𝕂]
  set g := (Q.map (mapRingHom zmodK)).map (evalRingHom ξ)
  have hgm : g.Monic := (hQ.map _).map _
  have hcoe : (↑g.coeffs : Set 𝓀[𝕂]) ⊆ A.toSubring := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    show IsIntegral (ZMod p) (g.coeff i)
    rw [coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom]
    exact hfi _
  have hA : IsIntegral A η := ⟨g.toSubring A.toSubring hcoe, (g.monic_toSubring _ _).2 hgm, by
    rw [← eval_map, show algebraMap A 𝓀[𝕂] = A.toSubring.subtype from rfl, map_toSubring]
    exact hη⟩
  exact (hI η).1 (isIntegral_trans η hA)

section Curve

lemma redP_map_psi (G : ℤ_[p][X]) : redP (G.map ψ) = G.map (zmodK.comp red) := by
  ext k
  rw [coeff_redP, coeff_map, coeff_map]
  exact Risch.JacK.Unram.rd_psi _

lemma intPoly_map_psi (G : ℤ_[p][X]) : IntPoly (G.map ψ) := fun k => by
  rw [coeff_map]; exact Risch.JacK.Unram.norm_psi_le _

/-- **Reduction of a value at an integral point.** -/
lemma rd_evalAt (Q : Biv p) {ξ η : 𝕂} (hξ : ‖ξ‖ ≤ 1) (hη : ‖η‖ ≤ 1) :
    rd (evalAt (Q.map (mapRingHom ψ)) ξ η) = evalAt (Q.map (mapRingHom (zmodK.comp red))) (rd ξ) (rd η) := by
  set H := (Q.map (mapRingHom ψ)).map (evalRingHom ξ)
  have hH : IntPoly H := fun k => by
    rw [coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom]
    exact norm_eval_le_one (intPoly_map_psi _) hξ
  have hred : redP H = (Q.map (mapRingHom (zmodK.comp red))).map (evalRingHom (rd ξ)) := by
    ext k
    rw [coeff_redP, coeff_map, coeff_map, coeff_map, coeff_map, coe_mapRingHom, coe_evalRingHom, coe_mapRingHom,
      coe_evalRingHom, rd_eval (intPoly_map_psi _) hξ, redP_map_psi]
  rw [evalAt, rd_eval hH hη, hred]
  rfl

variable (n : ℕ) (F : Biv p) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hFm : F.Monic)
  (hFd : F.natDegree = n)

include hFm in
lemma norm_le_one_of_onCurve {ξ η : 𝕂} (hξ : ‖ξ‖ ≤ 1) (h0 : evalAt (F.map (mapRingHom ψ)) ξ η = 0) : ‖η‖ ≤ 1 := by
  refine norm_le_one_of_root_int ((hFm.map _).map _) (fun k => ?_) h0
  rw [coeff_map, coe_evalRingHom, coeff_map, coe_mapRingHom]
  exact norm_eval_le_one (intPoly_map_psi _) hξ

include hFm hFd in
lemma topF_monic_int : (topF n (F.map (mapRingHom ψ))).Monic ∧ IntPoly (topF n (F.map (mapRingHom ψ))) := by
  have hcoeffT : ∀ k, (topF n (F.map (mapRingHom ψ))).coeff k =
      if k ≤ n then ψ ((F.coeff k).coeff (n - k)) else 0 := fun k => by
    rw [coeff_topF_le]; split_ifs <;> simp [coeff_map]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_, fun k => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [hcoeffT, if_neg (by exact_mod_cast hk.not_ge)]
  · rw [hcoeffT, if_pos le_rfl, Nat.sub_self, ← hFd, ← leadingCoeff, hFm.leadingCoeff]; simp
  · rw [hcoeffT]; split_ifs
    · exact Risch.JacK.Unram.norm_psi_le _
    · simp

include hFm hFd in
lemma Fst_monic : (Fst n F).Monic := by
  classical
  have hc : ∀ j, (Fst n F).coeff j = if j ≤ n then reflect (n - j) (F.coeff j) else 0 := fun j => by
    rw [Fst, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  refine monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [hc, if_neg (by exact_mod_cast hk.not_ge)]
  · rw [hc, if_pos le_rfl, Nat.sub_self, ← hFd, ← leadingCoeff, hFm.leadingCoeff]
    simp

include hsh hFm hFd in
/-- **Reductions of points of `F = 0` lie on `F̄ = 0`.** -/
theorem onCurve_redPtP (P : PtK3 𝕂) (hP : onCurveP n (F.map (mapRingHom ψ)) P) :
    onCurveP n (F.map (mapRingHom (zmodK.comp red))) (redPtP P) := by
  rcases P with ⟨ξ, η⟩ | u
  · have h0 : evalAt (F.map (mapRingHom ψ)) ξ η = 0 := hP
    by_cases hξ : ‖ξ‖ ≤ 1
    · rw [redPtP_int ξ η hξ]
      show evalAt _ (rd ξ) (rd η) = 0
      rw [← rd_evalAt F hξ (norm_le_one_of_onCurve F hFm hξ h0), h0]
      exact (rd_eq_zero_iff (by simp)).2 (by simp)
    · rw [redPtP_nonint ξ η hξ]
      show (topF n _).IsRoot _
      have hξ0 : ξ ≠ 0 := fun h => hξ (by rw [h, norm_zero]; exact zero_le_one)
      have hs1 : ‖ξ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 hξ)
      have h0' : evalAt ((Fst n F).map (mapRingHom ψ)) ξ⁻¹ (η * ξ⁻¹) = 0 := by
        have := Fst_eval n _ (sh_map ψ n F hsh) ξ η hξ0
        rw [h0] at this
        rw [Fst_map]
        exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hξ0)
      have hw1 := norm_le_one_of_onCurve (Fst n F) (Fst_monic n F hFm hFd) hs1.le h0'
      have hr := rd_evalAt (Fst n F) hs1.le hw1
      rw [h0', (rd_eq_zero_iff (by simp)).2 (by simp), (rd_eq_zero_iff hs1.le).2 hs1, Fst_map,
        evalAt_Fst_zero] at hr
      rw [IsRoot, div_eq_mul_inv]
      exact hr.symm
  · have hu : (topF n (F.map (mapRingHom ψ))).IsRoot u := hP
    show (topF n _).IsRoot (rd u)
    obtain ⟨hm, hi⟩ := topF_monic_int n F hFm hFd
    have hu1 := norm_le_one_of_root_int hm hi hu
    have := rd_eval hi hu1
    rw [hu.eq_zero, redP_topF] at this
    rw [IsRoot, ← this]
    exact (rd_eq_zero_iff (by simp)).2 (by simp)

end Curve

section Spec

variable (n M : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M + 1) (F B : Biv p) (hF : SmoothCp F)
  (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hFm : F.Monic) (hFd : F.natDegree = n)
  (hBsh : ∀ i j, (B.coeff i).coeff j ≠ 0 → i + j ≤ M) (hBn : B.natDegree < n)
  (hsmK : SmoothProjP n (F.map (mapRingHom (algebraMap ℤ_[p] (PadicAlgCl p))))) (hsepK : (topF n (F.map (mapRingHom (algebraMap ℤ_[p] (PadicAlgCl p))))).Separable)
  (hsmb : SmoothProjP n (F.map (mapRingHom (zmodK.comp (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))))
  (hsepb : (topF n (F.map (mapRingHom (zmodK.comp (PadicInt.toZMod : ℤ_[p] →+* ZMod p))))).Separable)
  (hresb : resultant (F.map (mapRingHom (zmodK.comp (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))) (B.map (mapRingHom (zmodK.comp (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))) ≠ 0)
  (Z : Finset (PtK3 (PadicAlgCl p))) (hZ1 : ∀ P ∈ Z, onCurveP n (F.map (mapRingHom (algebraMap ℤ_[p] (PadicAlgCl p)))) P)
  (hZ2 : ∀ P, onCurveP n (F.map (mapRingHom (algebraMap ℤ_[p] (PadicAlgCl p)))) P →
    (∀ ξ η, P = .inl (ξ, η) → evalAt (B.map (mapRingHom (algebraMap ℤ_[p] (PadicAlgCl p)))) ξ η = 0) → P ∈ Z)

lemma resultant_red_eq :
    resultant (F.map (mapRingHom (zmodK.comp red))) (B.map (mapRingHom (zmodK.comp red))) =
      (resultant (F.map (mapRingHom red)) (B.map (mapRingHom red))).map zmodK := by
  have hinj : Function.Injective (mapRingHom (zmodK (p := p))) := Polynomial.map_injective _ zmodK.injective
  have hF' : F.map (mapRingHom (zmodK.comp red)) = (F.map (mapRingHom red)).map (mapRingHom zmodK) := by
    rw [Polynomial.map_map, mapRingHom_comp]
  have hB' : B.map (mapRingHom (zmodK.comp red)) = (B.map (mapRingHom red)).map (mapRingHom zmodK) := by
    rw [Polynomial.map_map, mapRingHom_comp]
  rw [hF', hB']
  show resultant _ _ ((F.map (mapRingHom red)).map (mapRingHom zmodK)).natDegree
    ((B.map (mapRingHom red)).map (mapRingHom zmodK)).natDegree = _
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map]
  rfl

include hn hnM hF hsh hFm hFd hBsh hBn hsmK hsepK hsmb hsepb hresb hZ1 hZ2 in
open Classical in
/-- **`≤` at every point of `F̄ = 0`.** -/
theorem spec_le (Pb : PtK3 𝓀[𝕂]) (hPb : onCurveP n (F.map (mapRingHom (zmodK.comp red))) Pb) :
    ordP n (F.map (mapRingHom (zmodK.comp red))) (vecOf n (B.map (mapRingHom (zmodK.comp red)))) Pb ≤
      ∑ P ∈ Z.filter (fun P => redPtP P = Pb), ordP n (F.map (mapRingHom ψ)) (vecOf n (B.map (mapRingHom ψ))) P := by
  set φb : ℤ_[p] →+* 𝓀[𝕂] := zmodK.comp red
  set F' := F.map (mapRingHom ψ)
  set Fb := F.map (mapRingHom φb)
  set B' := B.map (mapRingHom ψ)
  set Bb := B.map (mapRingHom φb)
  have hB'n : B'.natDegree < n := lt_of_le_of_lt natDegree_map_le hBn
  have hBbn : Bb.natDegree < n := lt_of_le_of_lt natDegree_map_le hBn
  have hFbm : Fb.Monic := hFm.map _
  have hFbd : Fb.natDegree = n := by rw [hFm.natDegree_map, hFd]
  have hshb : ∀ i j, (Fb.coeff i).coeff j ≠ 0 → i + j ≤ n := sh_map φb n F hsh
  rcases Pb with ⟨ξb, ηb⟩ | ub
  · show ofENat (ordAff Fb (bivOfVec (vecOf n Bb)) ξb ηb) ≤ _
    rw [bivOfVec_vecOf n Bb hBbn]
    have hPb' : evalAt Fb ξb ηb = 0 := hPb
    by_cases hroot : (resultant Fb Bb).IsRoot ξb
    · have hRz : resultant (F.map (mapRingHom red)) (B.map (mapRingHom red)) ≠ 0 := fun h => hresb (by
        rw [resultant_red_eq, h, Polynomial.map_zero])
      have hξ : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ξb = 0 :=
        Risch.JacK.integral_of_root hRz (by rw [← resultant_red_eq]; exact hroot)
      have hη : ∃ g : (ZMod p)[X], g.Monic ∧ (g.map zmodK).eval ηb = 0 :=
        integral_of_fibre_root (F.map (mapRingHom red)) (hFm.map _) hξ (by
          rw [Polynomial.map_map, mapRingHom_comp]; exact hPb')
      have hfin : ordAff Fb Bb ξb ηb ≠ ⊤ := ordAff_ne_top n Fb hFbm hsmb Bb hresb ξb ηb hPb'
      set T : Finset (𝕂 × 𝕂) := (Z.filter fun P => redPtP P = .inl (ξb, ηb)).preimage Sum.inl
        (Sum.inl_injective.injOn)
      have h := ordAff_red_le_aff F B hF hsmK.1 hξ hη hPb' (hsmb.1 ξb ηb hPb') hfin T
        (fun ξ η h1 h2 h3 h4 h5 h6 => by
          rw [Finset.mem_preimage, Finset.mem_filter, redPtP_int ξ η h3, h4, h6]
          exact ⟨hZ2 _ h1 fun ξ' η' he => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective he); exact h2, rfl⟩)
      refine (ofENat_mono h).trans (le_of_eq ?_)
      rw [Risch.G5.ofENat_sum, Finset.filter_true_of_mem (s := T) (p := fun Q : 𝕂 × 𝕂 => evalAt F' Q.1 Q.2 = 0)
        (fun Q hQ => hZ1 _ (Finset.mem_filter.1 (Finset.mem_preimage.1 hQ)).1)]
      rw [show (∑ i ∈ T, ofENat (ordAff F' B' i.1 i.2)) = ∑ i ∈ T, ordP n F' (vecOf n B') (Sum.inl i) from
        Finset.sum_congr rfl fun i _ => by
          rw [show ordP n F' (vecOf n B') (Sum.inl i) = ofENat (ordAff F' (bivOfVec (vecOf n B')) i.1 i.2) from rfl,
            bivOfVec_vecOf n B' hB'n]]
      rw [Finset.sum_preimage]
      intro P hP hP'
      rcases P with ⟨ξ, η⟩ | u
      · exact absurd ⟨(ξ, η), rfl⟩ hP'
      · exact absurd (Finset.mem_filter.1 hP).2 (by simp [redPtP, redPt3])
    · rw [ordAff_eq_zero_of_not_root n Fb hFbm hsmb Bb hresb ξb ηb hPb' hroot]
      refine le_trans (le_of_eq rfl) (Finset.sum_nonneg fun P hP => ?_)
      obtain ⟨-, hred⟩ := Finset.mem_filter.1 hP
      rcases P with ⟨ξ, η⟩ | u
      · exact P6.ofENat_nonneg _
      · exact absurd hred (by simp [redPtP, redPt3])
  · have hub : (topF n Fb).IsRoot ub := hPb
    have hub' : (topF n Fb).derivative.eval ub ≠ 0 :=
      hsepb.aeval_derivative_ne_zero (by rw [Polynomial.coe_aeval_eq_eval]; exact hub)
    have hfin : ordP n Fb (vecOf n Bb) (.inr ub) ≠ ⊤ :=
      ordP_ne_top n Fb hshb hFbm hFbd hsmb hsepb _ (by rw [bivOfVec_vecOf n Bb hBbn]; exact hresb) _ hPb
    exact ordInf_red_le n M hn hnM F B hF hsh hFm hFd hBsh hBn hsmK hsepK ub hub hub' hfin _
      (fun P hP => ⟨hZ1 _ (Finset.mem_filter.1 hP).1, (Finset.mem_filter.1 hP).2⟩)
      (fun P hon hred hvan => Finset.mem_filter.2 ⟨hZ2 P hon hvan, hred⟩)

end Spec

end Risch.AlgC.M4.P7
