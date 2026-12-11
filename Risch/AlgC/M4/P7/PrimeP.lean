import Risch.AlgC.M4.P7.PrimeTestsP
import Risch.AlgC.M4.P7.SmoothCertP
import Risch.AlgC.M4.P7.GoodSmP
import Risch.AlgC.M4.P6.RedHyp
import Risch.AlgC.M4.P6.AtInf
import Risch.AlgC.M4.P2.Check

/-!
# ADR 0062 P7 (C, step 4): `primeTestsP` and its soundness (P7-S4's core)

`primeTestsP R C s x_A y_A` is the conjunction of §2.28.16's rows with §2.28.19's substitution (signed off §2.28.20):
`p ≠ 2`, `p ≥ n + 2`, `curveIntK`, the smoothness certificate `smoothCertP` with `R`-integral coefficients, `F_n(1, ·)`
and `Π π` separable mod `p` (`sepTestK`, a Bézout pair of `f, f′`), the finite and infinite witness rows (`ptTestP`),
and the base point (`pIntK x_A, y_A`, `pUnitK F_y(A)`, `pUnitK det M_g(A)`, the fibre `F(x_A, ·)` separable mod `p`).

`primeTests_sound`: the tests and `R.Realizes σ` give `RedHypP R σ C s`, T1's prime hypotheses at `A` (H9 at every
`d ≤ g` through B5) and H6 mod `p`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Polynomial Valued CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

section Defs

/-- `f` is separable mod `p`: a Bézout pair of `f` and `f′` with `R`-integral data. -/
def sepTestK (R : DegOnePrime K) (f : Poly K) : Bool := copTestK R f (CPolynomial.derivative f)

/-- H4 through the computed certificate `smoothCertP`, with `R`-integral coefficients. -/
def goodTestP (R : DegOnePrime K) (C : Curve K) : Bool :=
  affK C (smoothCertP C).1 && listIntK R (smoothCertP C).1.1 && listIntK R (smoothCertP C).1.2.1 &&
    listIntK R (smoothCertP C).1.2.2 && infK C (smoothCertP C).2 && polyIntK R (smoothCertP C).2.1 &&
    polyIntK R (smoothCertP C).2.2.1 && polyIntK R (smoothCertP C).2.2.2

/-- The finite rows: `π` integral, and the point test at every witness. -/
def finRowsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) : Bool :=
  s.fins.all fun fw => polyIntK R fw.π && fw.places.all fun w => ptTestP R (csC C) w.e w.μ w.α (lget w.ys 0)

/-- The rows at infinity: `e = 1`, and the point test on `F*` with `e = 1`. -/
def infRowsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) : Bool :=
  s.inf.places.all fun w => w.e == 1 && ptTestP R (csC C.atInf) 1 w.μ w.α (lget w.ys 0)

/-- The base point's rows: H5, H10, `det M_g` a unit, H6 mod `p`. -/
def baseTestP (R : DegOnePrime K) (C : Curve K) (xA yA : K) : Bool :=
  pIntK R xA && pIntK R yA && pUnitK R (evalK (csD (csC C)) xA yA) &&
    pUnitK R (detK (taylorPK C xA yA ((C.n - 1) * (C.n - 2) / 2))) && sepTestK R (fibK C xA)

/-- **(C) `primeTestsP`** (§2.28.16, §2.28.19). -/
def primeTestsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) (xA yA : K) : Bool :=
  R.p != 2 && decide (C.n + 2 ≤ R.p) && curveIntK R C && goodTestP R C && sepTestK R (topK C) &&
    sepTestK R (piProdK s) && finRowsP R C s && infRowsP R C s && baseTestP R C xA yA

end Defs

section Sound

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)

include hR in
lemma sepTest_sound (f : Poly K) (h : sepTestK R f = true) : (redPolyσ σ (CPolynomial.toPoly f)).Separable := by
  have hc := copTest_coprime R hR _ _ h
  have hf : polyIntK R f = true := by
    simp only [sepTestK, copTestK, Bool.and_eq_true] at h; exact h.1.2
  rw [CPolynomial.derivative_toPoly, redPoly_derivativeσ (qInt_toPolyσ R hR _ hf)] at hc
  exact hc

lemma redPolyσ_topF (n : ℕ) (F : K[X][X]) : redPolyσ σ (topF n F) = topF n (redBivσ σ F) := by
  ext k
  rw [redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map, coeff_topF_le, coeff_topF_le]
  split_ifs
  · rw [coeff_coeff_redBivσ]
  · rw [map_zero, rd_zero']

include hR in
lemma ne_zero_of_pUnitK (x : K) (h : pUnitK R x = true) : x ≠ 0 := by
  rintro rfl
  have h0 := isInt_zero_res_zeroσ R hR
  simp [pUnitK, h0.2] at h

include hR in
lemma int_csC (C : Curve K) (h : curveIntK R C = true) : ∀ i j, ‖σ (((bivL (csC C)).coeff i).coeff j)‖ ≤ 1 :=
  fun i j => by rw [bivL_csC]; exact (hR.isInt_iff _).1 (bivIntK_of R hR C h i j)

include hR in
lemma int_atInf (C : Curve K) (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (h : curveIntK R C = true) : ∀ i j, ‖σ (((bivL (csC C.atInf)).coeff i).coeff j)‖ ≤ 1 := fun i j => by
  rw [bivL_csC, P6.atInf_toPoly C hC (infExp_eq_one C hC hsq), coeff_Fst]
  split_ifs
  · rw [coeff_reflect]; exact (hR.isInt_iff _).1 (bivIntK_of R hR C h _ _)
  · simp

include hR in
/-- **P7-S4's core: the tests give `RedHypP`, T1's prime hypotheses at `A`, and H6 mod `p`.** -/
theorem primeTests_sound (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (s : WSuppK K W) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (h : primeTestsP R C s xA yA = true) :
    P6.RedHypP R σ C s ∧
    (R.p ≠ 2 ∧ BivIntK R C.toPoly ∧ SmoothProjP C.n (redBivσ σ C.toPoly) ∧ pIntK R xA = true ∧
      pIntK R yA = true ∧ pUnitK R (evalAt (derivative C.toPoly) xA yA) = true ∧
      ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 → ∃ L : List (List K), leftInvPK R L (taylorP C xA yA d) d = true) ∧
    (redPolyσ σ (fibre C xA)).Separable := by
  simp only [primeTestsP, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp2, -⟩, hci⟩, hgd⟩, htop⟩, hpi⟩, hfin⟩, hinf⟩, hbase⟩ := h
  simp only [goodTestP, Bool.and_eq_true] at hgd
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hai⟩, hbi⟩, hci'⟩, hu⟩, hui⟩, hvi⟩, hwi⟩ := hgd
  simp only [baseTestP, Bool.and_eq_true] at hbase
  obtain ⟨⟨⟨⟨hxA, hyA⟩, hfy⟩, hdet⟩, hfib⟩ := hbase
  have hfin' := List.all_eq_true.1 hfin
  have hinf' := List.all_eq_true.1 hinf
  have hpt : ∀ fw ∈ s.fins, polyIntK R fw.π = true ∧
      ∀ w ∈ fw.places, ptTestP R (csC C) w.e w.μ w.α (lget w.ys 0) = true := fun fw hfw => by
    have := hfin' fw hfw
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact this
  have hptI : ∀ w ∈ s.inf.places, w.e = 1 ∧ ptTestP R (csC C.atInf) 1 w.μ w.α (lget w.ys 0) = true :=
    fun w hw => by
      have := hinf' w hw
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this
  have hints : ∀ e μ α y, ptTestP R (csC C) e μ α y = true ∨ ptTestP R (csC C.atInf) e μ α y = true →
      polyIntK R μ = true ∧ polyIntK R α = true ∧ polyIntK R y = true := fun e μ α y hh => by
    rcases hh with hh | hh <;>
    · simp only [ptTestP, Bool.and_eq_true] at hh
      exact ⟨hh.1.1.1.1.1.1, hh.1.1.1.1.1.2, hh.1.1.1.1.2⟩
  have hFy : evalK (csD (csC C)) xA yA = evalAt (derivative C.toPoly) xA yA := by
    rw [evalK_eq, bivL_csD, bivL_csC]
  rw [hFy] at hfy
  have hG := int_csC R hR C hci
  have hT := P6.atInf_toPoly C hC (infExp_eq_one C hC hsq)
  refine ⟨⟨bivIntK_of R hR C hci, smoothProjP_of R hR C hci ha hai hbi hci' hu hui hvi hwi, ?_,
    fun fw hfw w hw => hints _ _ _ _ (Or.inl ((hpt fw hfw).2 w hw)),
    fun w hw => hints _ _ _ _ (Or.inr (hptI w hw).2), fun fw hfw => (hpt fw hfw).1, sepTest_sound R hR _ hpi,
    fun fw hfw w hw t ht => ?_, fun w hw => ⟨(hptI w hw).1, fun t ht => ?_⟩⟩,
    ⟨hp2, bivIntK_of R hR C hci, smoothProjP_of R hR C hci ha hai hbi hci' hu hui hvi hwi, hxA, hyA, hfy, ?_⟩, ?_⟩
  · rw [← redPolyσ_topF, ← toPoly_topK]; exact sepTest_sound R hR _ htop
  · have := ptTest_sound R hR (csC C) hG w.e w.μ w.α (lget w.ys 0) ((hpt fw hfw).2 w hw) t ht
    rwa [bivL_csC] at this
  · have := ptTest_sound R hR (csC C.atInf) (int_atInf R hR C hC hsq hci) 1 w.μ w.α (lget w.ys 0)
      (hptI w hw).2 t ht
    rwa [bivL_csC, hT, redBivσ_Fst' σ] at this
  · have hne := ne_zero_of_pUnitK R hR _ hfy
    rw [taylorPK_eq C xA yA hA hne] at hdet
    exact leftInv_of_det_unit_aux R σ hR C (bivIntK_of R hR C hci) xA yA hA hxA hyA hfy hdet
  · rw [← toPoly_fibK]; exact sepTest_sound R hR _ hfib

end Sound

end Risch.AlgC.M4.P7
