import Risch.GC.C6c4.Defs
import Risch.GC.C6c4.TubeAlg

/-!
# ADR 0065 C6c-4 S2 `epsC_tube`, S3 `sepC_of_tube` (signed draft v1, `e75550d4…`)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GC.C6c.Srch

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK sgetK)
open Risch.GC.C5b.OverK (discBK checkPtAK checkTubeK checkSepK trMK taylorCK thetaAK)
open Risch.GC.C5c (genusC)
open Risch.GC.C6a (checkYA genericA taylorCKc)
open Risch.GC.C6c.Ord Risch.NumField

local notation "tp" => CPolynomial.toPoly

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (R : DegOnePrime K) [Fact R.p.Prime]

/-- **C6c-4-S2 `epsC_tube`** (R-C6c-1, the tube). At a good prime with `A` integral and `p ∤ D(x_A)`, the produced
`ε̄` passes `checkTubeK`. Proof (linear algebra only, no étale structure theory): `T̄` is invertible, so `ε̄` is the
unique `e` with `Tr(e·y) = χ(y)`. For every `z`, `Tr((z·e)·y) = χ(z)χ(y) = Tr(χ(z)e·y)`, so `z·e = χ(z)·e`
(`w̄ᵢε̄ = āᵢε̄`). Then multiplication by `e` is `y ↦ χ(y)·e`, of rank `≤ 1` and trace `χ(e)`, while its trace is
`Tr(e) = χ(1) = 1`: so `χ(e) = 1`, `e² = χ(e)·e = e`, and `e ≠ 0`. -/
theorem epsC_tube {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true) (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : R.res ((discBK C.n mc).eval xA) ≠ 0) :
    checkTubeK R C.n mc xA a (epsC R C.n mc xA a) = true := by
  have : Fact (Irreducible C.toPolyK) :=
    ⟨Risch.GC.R2.irreducible_toPolyK_of_absIrr (Risch.GC.AC.accept_sound_any _ _ _ _ _ _ hA)⟩
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff xA).1 hxA
  have ha' : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => (hR.isInt_iff _).1 (ha i)
  have hdet : (trRed R C.n mc xA).det ≠ 0 := by
    rw [Tube.det_trRed R σ hR hgood xA hxA']; exact hD
  obtain ⟨hPA0, hPAm⟩ := Risch.GC.C5b.OverK.checkPtA_spec xA a hPA
  set 𝒯 := Risch.GC.C5b.OverK.tabFib R σ hR hA hgood xA hxA'
  have hz : R.res (a.getD (𝒯.z : ℕ) 0) = 1 := by
    show R.res (a.getD 0 0) = 1
    rw [hPA0, Tube.res_one' R σ hR]
  have hm : ∀ i j : Fin C.n, R.res (a.getD i 0) * R.res (a.getD j 0) =
      ∑ k, 𝒯.T i j k * R.res (a.getD k 0) := fun i j => by
    rw [← Tube.res_mul' R σ hR (ha' i) (ha' j), hPAm i j,
      Risch.GC.C5b.OverK.res_sum_mul R σ hR _ _ (fun k => by
        rw [← CPolynomial.eval_toPoly]; exact Tube.norm_m3_eval R σ hR hgood xA hxA' _ _ _) fun k => ha' k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Risch.GC.C5b.OverK.tabFib_T R σ hR hA hgood xA hxA', CPolynomial.eval_toPoly]
  have hspec := Risch.Linear.solve_spec C.n C.n (trRed R C.n mc xA) (fun i => R.res (a.getD i 0))
  unfold epsC
  rcases hs : Risch.Linear.solve C.n C.n (trRed R C.n mc xA) (fun i => R.res (a.getD i 0)) with x | y
  · rw [hs] at hspec
    have htr := Tube.trMat_tabFib R σ hR hA hgood xA hxA'
    obtain ⟨hsq, h0, hw⟩ := Tube.tube_of_trace (𝒯 := 𝒯) (fun i => R.res (a.getD i 0)) hz hm x
      (by rw [htr]; exact hdet) (by rw [htr]; exact hspec)
    have hofL : Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA' (List.ofFn x) = Risch.GC.C5b.TabAlg.ofCoord x :=
      Risch.GC.C5b.TabAlg.ext fun k => by
        show (List.ofFn x).getD k 0 = x k
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact Tube.check_of_tube R σ hR hA hgood xA hxA' a (List.ofFn x) (by simp) (by rw [hofL]; exact hsq)
      (by rw [hofL]; exact h0) (by rw [hofL]; exact hw)
  · rw [hs] at hspec
    exfalso
    obtain ⟨hy, hyu⟩ := hspec
    exact hyu (by rw [Matrix.eq_zero_of_vecMul_eq_zero hdet hy, zero_dotProduct])

/-- **C6c-4-S3 `sepC_of_tube`** (R-C6c-1, the separator). Any tube `ε̄` that passes `checkTubeK` gives a separator:
`θ = −ε` lifted, `η̄ = 1 − ε̄` pass `checkSepK` (`θ̄(Ā) = −χ(ε̄) = −1`, and `w̄₀ = 1` from the accepted table). -/
theorem sepC_of_tube {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ) (C : Curve K) {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true) (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true) :
    checkSepK R C.n mc xA a ε (thetaC R C.n ε) (etaC C.n ε) = true := by
  have : Fact (Irreducible C.toPolyK) :=
    ⟨Risch.GC.R2.irreducible_toPolyK_of_absIrr (Risch.GC.AC.accept_sound_any _ _ _ _ _ _ hA)⟩
  have hxA' : ‖σ xA‖ ≤ 1 := (hR.isInt_iff xA).1 hxA
  have ha' : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => (hR.isInt_iff _).1 (ha i)
  obtain ⟨hsq, h0, hw⟩ := Risch.GC.C5b.OverK.tube_of_check R σ hR hA hgood xA hxA' a ε hε
  set E := Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA' ε with hE
  have hκ := Tube.kap_eq_one_of_tube (fun i => R.res (a.getD i 0)) E hsq h0 hw
  have hlget : ∀ k : Fin C.n, lget (thetaC R C.n ε) k = CPolynomial.C (-(liftZ R (ε.getD k 0))) := fun k => by
    rw [lget, thetaC, Risch.GC.C5b.OverK.getD_map_range _ _ k.2]
  have hnk : ∀ k : Fin C.n, ‖σ ((lget (thetaC R C.n ε) k).eval xA)‖ ≤ 1 := fun k => by
    rw [hlget, CPolynomial.eval_C, map_neg, norm_neg]; exact Tube.norm_liftZ R σ _
  have hevk : ∀ k : Fin C.n, R.res ((lget (thetaC R C.n ε) k).eval xA) = -ε.getD k 0 := fun k => by
    rw [hlget, CPolynomial.eval_C, Tube.res_neg' R σ hR (Tube.norm_liftZ R σ _), Tube.res_liftZ R σ hR]
  have hthA : R.res (thetaAK C.n xA (thetaC R C.n ε) a) = -1 := by
    rw [thetaAK, Risch.GC.list_sum_range, ← Fin.sum_univ_eq_sum_range,
      Risch.GC.C5b.OverK.res_sum_mul R σ hR _ _ hnk fun k => ha' k, ← hκ, Tube.kap, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hevk k]
    show -ε.getD k 0 * R.res (a.getD k 0) = -(ε.getD k 0 * R.res (a.getD k 0))
    ring
  have hz : ∀ k : Fin C.n, (k = (Risch.GC.C5b.OverK.tabFib R σ hR hA hgood xA hxA').z) ↔ (k : ℕ) = 0 :=
    fun k => by
      rw [show (Risch.GC.C5b.OverK.tabFib R σ hR hA hgood xA hxA').z =
        ⟨0, Risch.GC.C5b.OverK.n_pos_of_accept hA⟩ from rfl, Fin.ext_iff]
  have hofL1 : ∀ u : List (ZMod R.p), (∀ k : Fin C.n, u.getD k 0 = (if (k : ℕ) = 0 then 1 else 0) - ε.getD k 0) →
      Risch.GC.C5b.OverK.ofL R σ hR hA hgood xA hxA' u = 1 - E := fun u hu =>
    Risch.GC.C5b.TabAlg.ext fun k => by
      rw [Risch.GC.C5b.TabAlg.coord_sub, Risch.GC.C5b.TabAlg.coord_one]
      show u.getD k 0 = _ - ε.getD k 0
      rw [hu k]
      simp only [hz k]
  have h1E : (1 - E) * (1 - E) = 1 - E := by
    rw [sub_mul, mul_sub, mul_sub, hsq, one_mul, mul_one, one_mul]; abel
  have hv : ∀ k : Fin C.n, ((List.range C.n).map fun i => R.res ((lget (thetaC R C.n ε) i).eval xA) -
      if i = 0 then R.res (thetaAK C.n xA (thetaC R C.n ε) a) else 0).getD k 0 =
        (if (k : ℕ) = 0 then 1 else 0) - ε.getD k 0 := fun k => by
    rw [Risch.GC.C5b.OverK.getD_map_range _ _ k.2, hevk k, hthA]
    split_ifs <;> ring
  have hη : ∀ k : Fin C.n, (etaC C.n ε).getD k 0 = (if (k : ℕ) = 0 then 1 else 0) - ε.getD k 0 := fun k => by
    rw [etaC, Risch.GC.C5b.OverK.getD_map_range _ _ k.2]
  simp only [checkSepK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨by simp [thetaC], ?_⟩, ?_⟩
  · intro t ht j hj
    simp only [thetaC, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    rw [CPolynomial.coeff_C]
    split_ifs
    · exact (hR.isInt_iff _).2 (by rw [map_neg, norm_neg]; exact Tube.norm_liftZ R σ _)
    · exact (hR.isInt_iff _).2 (by simp)
  · refine Tube.list_ext_fin (n := C.n) 0 (by simp [Risch.GC.C5b.OverK.fibMulK]) (by simp) fun k => ?_
    rw [Risch.GC.C5b.OverK.fibMul_getD R σ hR hA hgood xA hxA', hofL1 _ hv, hofL1 _ hη, h1E,
      Risch.GC.C5b.OverK.getD_map_range _ _ k.2, Risch.GC.C5b.TabAlg.coord_sub, Risch.GC.C5b.TabAlg.coord_one]
    simp only [hz k]
    rfl


end Complete

end Risch.GC.C6c.Srch
