import Risch.GC.C2.FibreC2
import Risch.GC.C2.ThetaSmooth
import Risch.AlgC.M4.P6.SuppFactsP

/-!
# ADR 0065 C2: the fibre producer over a finite `π` and its totality (P3′–P4′ assembled)

* `checkFibre_fibreP_loc`, `fibreP_ys`: M4's fibre producer under local smoothness (its places pass, with at least `N`
  coefficients each).
* **`fibreC2`**: the θ search (`thetaAt`), M4's fibre on the θ-model at precision `NC + 1`, transported (`fibreTr`).
* **`checkFibre_fibreC2`**: it always passes `checkFibreK` on `C` through C1's basis.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial Risch.AlgC.M4.P6
open Risch.AlgC (IrrCertSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

variable {W : Type} [Inhabited W]

/-- M4's `checkFibre_fibreP` under local smoothness. -/
theorem checkFibre_fibreP_loc (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : PQ) (hloc : LocSmooth D π) (hπm : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (N : ℕ) :
    Risch.GC.K.checkFibreK S D (powBK D.n) (fibreP F S D π N) = true := by
  unfold fibreP
  split_ifs with h1
  · exact checkFibre_fibreQP S D hn π hloc hπm hπirr h1 N
  · have h2 : 2 ≤ π.natDegree := by omega
    have hchk : Risch.NumField.checkIrrZ π (Risch.AlgC.zcertOf π) = true := Risch.AlgC.zcertOf_complete π hπm hπirr
    unfold fibreNFP
    rw [dif_pos ⟨h2, hchk⟩]
    haveI := Risch.NumField.fact_irreducible_of_checkIrrZ π h2 (Risch.AlgC.zcertOf π) hchk
    exact checkFibre_NFP_core S D hn π hloc hπm hπirr (Risch.NumField.nfParams_poly π h2 hπm) rfl
      (F (Risch.NumField.nfParams π h2)) N

/-- M4's places carry at least `N` coefficients. -/
theorem fibreP_ys (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (D : Curve ℚ)
    [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : PQ) (hloc : LocSmooth D π) (hπm : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (N : ℕ) : ∀ w ∈ (fibreP F S D π N).places, N ≤ w.ys.length := by
  intro w hw
  unfold fibreP at hw
  split_ifs at hw with h1
  · simp only [fibreQP, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact (checkPlace_placeQP S D hn π hloc hπm hπirr h1 N ge hge).2
  · have h2 : 2 ≤ π.natDegree := by omega
    have hchk : Risch.NumField.checkIrrZ π (Risch.AlgC.zcertOf π) = true := Risch.AlgC.zcertOf_complete π hπm hπirr
    unfold fibreNFP at hw
    rw [dif_pos ⟨h2, hchk⟩] at hw
    haveI := Risch.NumField.fact_irreducible_of_checkIrrZ π h2 (Risch.AlgC.zcertOf π) hchk
    simp only [List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact (checkPlace_placeNFP S D hn π hloc hπm hπirr (Risch.NumField.nfParams_poly π h2 hπm) rfl
      (F (Risch.NumField.nfParams π h2)) N ge hge).2

/-- In a checked fibre every ramification index is at most `n`. -/
lemma e_le_of_checkFibreK {K : Type} [Field K] [DecidableEq K] (S : IrrCertSystem K W) (D : Curve K)
    (B' : OrderBasis K) (fw : Risch.GC.K.FibreWK K W) (h : Risch.GC.K.checkFibreK S D B' fw = true) :
    ∀ w ∈ fw.places, w.e ≤ D.n := by
  intro w hw
  simp only [Risch.GC.K.checkFibreK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hA, hSum⟩, -⟩, -⟩ := h
  obtain ⟨hp, hmod⟩ := hA w hw
  have hpc := hp
  simp only [Risch.GC.K.checkPlaceK, Bool.and_eq_true, beq_iff_eq] at hpc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcπ⟩, hcμ⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hpc
  have hπpos : 0 < fw.π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (S.sound _ _ hcπ).natDegree_pos
  have hμpos : 0 < w.μ.natDegree := by
    rw [CPolynomial.natDegree_toPoly]; exact (S.sound _ _ hcμ).natDegree_pos
  have hq : 1 ≤ w.μ.natDegree / fw.π.natDegree := by
    have hdvd : fw.π.natDegree ∣ w.μ.natDegree := Nat.dvd_of_mod_eq_zero hmod
    exact (Nat.one_le_div_iff hπpos).2 (Nat.le_of_dvd hμpos hdvd)
  have hle : w.e * (w.μ.natDegree / fw.π.natDegree) ≤ D.n := by
    rw [← hSum]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)
  calc w.e = w.e * 1 := (mul_one _).symm
    _ ≤ w.e * (w.μ.natDegree / fw.π.natDegree) := Nat.mul_le_mul_left _ hq
    _ ≤ D.n := hle

/-- **The fibre producer over a finite `π`** (θ search; M4 on the θ-model; transport). -/
def fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (B : OrderBasis ℚ) (mc : MaxCert ℚ)
    (π : PQ) : Risch.GC.K.FibreWK ℚ W :=
  match thetaAt C.n mc π with
  | none => ⟨π, [], []⟩
  | some u =>
    let NC := C.n * ((normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree) + 3
    fibreTr C B mc u (fibreP F S (thetaCurve C.n mc u) π (NC + 1)) NC

/-- **C2 at a finite fibre: the producer's fibre always passes `checkFibreK`.** -/
theorem checkFibre_fibreC2 (F : FactorDeliverable) (S : IrrCertSystem ℚ W) {C : Curve ℚ}
    [Fact (Irreducible C.toPolyK)] {B : OrderBasis ℚ} {mc : MaxCert ℚ} (hB : checkMax C B mc = true)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (π : PQ)
    (hπm : π.leadingCoeff = 1) (hπi : Irreducible (tp π)) :
    Risch.GC.K.checkFibreK S C B (fibreC2 F S C B mc π) = true := by
  have hπm' : (tp π).Monic := Risch.GC.K.monic_of_lc hπm
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (thetaAt_isSome hmax hspan hπm' hπi)
  have hok := thetaOK_of_thetaAt hu
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0; have := (thetaOK_iff hmax hspan hπm' u).1 hok
    rw [← toPoly_thetaDet hmax hspan, h0, CPolynomial.toPoly_zero] at this; exact this (Ideal.zero_mem _)
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  have hn : 2 ≤ (thetaCurve C.n mc u).n := hmax.order.valid.2
  have hloc := thetaCurve_locSmooth hmax hspan hπm' hπi u hok
  set NC := C.n * ((normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree) + 3
  set fw := fibreP F S (thetaCurve C.n mc u) π (NC + 1)
  have hθ := checkFibre_fibreP_loc F S (thetaCurve C.n mc u) hn π hloc hπm hπi (NC + 1)
  have hfπ : fw.π = π := by
    simp only [fw, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl
  unfold fibreC2
  rw [hu]
  refine checkFibreK_fibreTr S hB hmax hspan hπm' hπi u hok fw hfπ hθ NC
    (fun w hw => fibreP_ys F S _ hn π hloc hπm hπi (NC + 1) w hw) (fun w hw => ?_)
  have he := e_le_of_checkFibreK S _ _ fw hθ w hw
  rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]
  have : w.e * ((normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree) ≤
      C.n * ((normFyE C B mc).natDegree + (denExcept B C.n C.n).natDegree) := Nat.mul_le_mul_right _ he
  omega

end Risch.GC.C2
