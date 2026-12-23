import Risch.GK.C2.FibreProd
import Risch.GK.C2.ThetaSmooth
import Risch.GK.M4.P6.FibNFFibreP

/-!
# ADR 0065 GK group 3 (over a constant field `K`): the fibre producer over a finite `π` and its totality

Ported from `Risch/GC/C2/FibreProd.lean` (ADR 0065 §28.49–§28.52, route R), over `K` with `ClassCBase K`:
`checkFibre_fibreP_loc`, `fibreP_ys`, `emaxOf`, `fibreP_e_le`, **`fibreC2`**, `fibreC2F` with its `@[csimp]`
`fibreC2_eq_F` (right after the definitions), and **`checkFibre_fibreC2`** (with `PresComplete K`). M4's fibre
producer is the generic `fibreP F FD S` (`F : FactorSystem K` over a linear `π`, `FD : FactorDeliverable` over the
presentation `K[x]/(π) = NF M` otherwise); `precK` is group 2's generic twin. Same bodies and proofs otherwise. Reused
generic twins: `thetaAt`, `thetaCurve`, `fibreTr`, `checkFibreK_fibreTr`, `e_le_of_checkFibreK`, `le_foldl_max_init`,
`le_foldl_max_of_mem`. The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C2

open Risch.GC Risch.GC.K Risch.GC.C2 CompPoly Polynomial Risch.AlgCK
open Risch.GK.M4.P6 (fibreP fibreQP fibreNFP fibAtQ fibAtNF placeQP placeNFP coordsNF LocSmooth)
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {W : Type} [Inhabited W]

/-- M4's `checkFibre_fibreP` under local smoothness. -/
theorem checkFibre_fibreP_loc [PresComplete K] (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W)
    (D : Curve K) [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : Poly K) (hloc : LocSmooth D π)
    (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (N : ℕ) :
    Risch.GC.K.checkFibreK S D (powBK D.n) (fibreP F FD S D π N) = true := by
  unfold fibreP
  split_ifs with h1
  · exact Risch.GK.M4.P6.checkFibre_fibreQP F S D hn π hloc hπm hπirr h1 N
  · exact Risch.GK.M4.P6.checkFibre_fibreNFP F FD S D hn π hloc hπm hπirr (by omega) N

/-- M4's places carry at least `N` coefficients. -/
theorem fibreP_ys [PresComplete K] (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W)
    (D : Curve K) [Fact (Irreducible D.toPolyK)] (hn : 2 ≤ D.n) (π : Poly K) (hloc : LocSmooth D π)
    (hπm : π.leadingCoeff = 1) (hπirr : Irreducible (tp π)) (N : ℕ) :
    ∀ w ∈ (fibreP F FD S D π N).places, N ≤ w.ys.length := by
  intro w hw
  unfold fibreP at hw
  split_ifs at hw with h1
  · simp only [fibreQP, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact (Risch.GK.M4.P6.checkPlace_placeQP F S D hn π hloc hπm hπirr h1 N ge hge).2
  · exact Risch.GK.M4.P6.fibreNFP_ys F FD S D hn π hloc hπm hπirr (by omega) N w hw

/-- The largest multiplicity among the factors `fibreP` uses for the fibre over `π` (at least 1): `F`'s over a linear
`π`, `FD`'s over the presentation `K[x]/(π)` otherwise (ADR 0065 amendment D, G1). -/
def emaxOf (F : FactorSystem K) (FD : FactorDeliverable) (D : Curve K) (π : Poly K) : ℕ :=
  if π.natDegree ≤ 1 then ((F.factor (fibAtQ D (-π.coeff 0))).map (·.2)).foldl max 1
  else if h : checkPres π (ClassCBase.pres π) = true then
    haveI := (checkPres_sound π _ h).1
    (((FD (presField (ClassCBase.pres π))).factor (fibAtNF (ClassCBase.pres π) D)).map (·.2)).foldl max 1
  else 1

/-- **The fibre producer over a finite `π`** (θ search; M4 on the θ-model; transport), at the precision of the
fibre's largest ramification index (`emaxOf`) and the valuations (`precK`; amendments D, F). -/
def fibreC2 (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K)
    (mc : MaxCert K) (π : Poly K) : Risch.GC.K.FibreWK K W :=
  match thetaAt C.n mc π with
  | none => ⟨π, [], []⟩
  | some u =>
    let NC := emaxOf F FD (thetaCurve C.n mc u) π * precK C B mc π + 3
    fibreTr C B mc u (fibreP F FD S (thetaCurve C.n mc u) π (NC + 1)) NC

/-- `fibreC2` with the fibre's factorization done once (amendment D, G1b). Equal to `fibreC2` (`fibreC2_eq_F`). -/
def fibreC2F (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (C : Curve K) (B : OrderBasis K)
    (mc : MaxCert K) (π : Poly K) : Risch.GC.K.FibreWK K W :=
  match thetaAt C.n mc π with
  | none => ⟨π, [], []⟩
  | some u =>
    let k := precK C B mc π
    if π.natDegree ≤ 1 then
      let gs := F.factor (fibAtQ (thetaCurve C.n mc u) (-π.coeff 0))
      let NC := (gs.map (·.2)).foldl max 1 * k + 3
      fibreTr C B mc u ⟨π, gs.map (placeQP S (thetaCurve C.n mc u) π (NC + 1)),
        Risch.GK.M1.sepsOf (gs.map fun ge => Risch.GK.M1.coordsQ (thetaCurve C.n mc u).n ge.1)⟩ NC
    else if h : checkPres π (ClassCBase.pres π) = true then
      haveI := (checkPres_sound π _ h).1
      let gs := (FD (presField (ClassCBase.pres π))).factor (fibAtNF (ClassCBase.pres π) (thetaCurve C.n mc u))
      let NC := (gs.map (·.2)).foldl max 1 * k + 3
      fibreTr C B mc u ⟨π, gs.map (placeNFP F S (thetaCurve C.n mc u) π (ClassCBase.pres π) (NC + 1)),
        Risch.GK.M1.sepsOf (gs.map fun ge =>
          coordsNF (thetaCurve C.n mc u).n π.natDegree (ClassCBase.pres π) ge.1)⟩ NC
    else fibreTr C B mc u ⟨π, [], []⟩ (1 * k + 3)

/-- **G1b.** Compiled code runs `fibreC2F` for `fibreC2`; proofs keep `fibreC2`. -/
@[csimp] theorem fibreC2_eq_F : @fibreC2 = @fibreC2F := by
  funext K _ _ _ _ W F FD S C B mc π
  unfold fibreC2 fibreC2F
  split
  · rfl
  · simp only [emaxOf, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl

/-- **G1.** Every place of `fibreP` has `e ≤ emaxOf`: both branches build each place with its factor's
multiplicity. -/
lemma fibreP_e_le (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (D : Curve K) (π : Poly K)
    (N : ℕ) : ∀ w ∈ (fibreP F FD S D π N).places, w.e ≤ emaxOf F FD D π := by
  intro w hw
  unfold fibreP at hw
  unfold emaxOf
  split_ifs at hw ⊢ with h1 h2
  · simp only [fibreQP, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    have he : (placeQP S D π N ge).e = ge.2 := by unfold placeQP; split_ifs <;> rfl
    rw [he]
    exact le_foldl_max_of_mem (List.mem_map_of_mem hge) 1
  · simp only [fibreNFP, h2, dite_true, List.mem_map] at hw
    obtain ⟨ge, hge, rfl⟩ := hw
    exact le_foldl_max_of_mem (List.mem_map_of_mem (f := fun x => x.2) hge) 1
  · simp [fibreNFP, h2] at hw

/-- **C2 at a finite fibre: the producer's fibre always passes `checkFibreK`.** -/
theorem checkFibre_fibreC2 [PresComplete K] (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W)
    {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K} (hB : checkMax C B mc = true)
    (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule) (π : Poly K)
    (hπm : π.leadingCoeff = 1) (hπi : Irreducible (tp π)) :
    Risch.GC.K.checkFibreK S C B (fibreC2 F FD S C B mc π) = true := by
  have hπm' : (tp π).Monic := Risch.GC.K.monic_of_lc hπm
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (thetaAt_isSome hmax hspan hπm' hπi)
  have hok := thetaOK_of_thetaAt hu
  have hd : thetaDet C.n mc u ≠ 0 := by
    intro h0; have := (thetaOK_iff hmax hspan hπm' u).1 hok
    rw [← toPoly_thetaDet hmax hspan, h0, CPolynomial.toPoly_zero] at this; exact this (Ideal.zero_mem _)
  have : Fact (Irreducible (thetaCurve C.n mc u).toPolyK) := ⟨thetaCurve_irreducible hmax hspan u hd⟩
  have hn : 2 ≤ (thetaCurve C.n mc u).n := hmax.order.valid.2
  have hloc := thetaCurve_locSmooth hmax hspan hπm' hπi u hok
  set NC := emaxOf F FD (thetaCurve C.n mc u) π * precK C B mc π + 3
  set fw := fibreP F FD S (thetaCurve C.n mc u) π (NC + 1)
  have hθ := checkFibre_fibreP_loc F FD S (thetaCurve C.n mc u) hn π hloc hπm hπi (NC + 1)
  have hfπ : fw.π = π := by
    simp only [fw, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl
  unfold fibreC2
  rw [hu]
  refine checkFibreK_fibreTr S hB hmax hspan hπm' hπi u hok fw hfπ hθ NC
    (fun w hw => fibreP_ys F FD S _ hn π hloc hπm hπi (NC + 1) w hw) (fun w hw => ?_)
  have he := fibreP_e_le F FD S (thetaCurve C.n mc u) π (NC + 1) w hw
  have hk := vpi_le_precK_N C B mc π
  have : w.e * (vpi π (normFyE C B mc) + vpi π (denExcept B C.n C.n)) ≤
      emaxOf F FD (thetaCurve C.n mc u) π * precK C B mc π :=
    Nat.mul_le_mul he hk
  omega

/-- The fibre is over the given `π`. -/
lemma fibreC2_π (F : FactorSystem K) (FD : FactorDeliverable) (S : IrrCertSystem K W) (C : Curve K)
    (B : OrderBasis K) (mc : MaxCert K) (π : Poly K) : (fibreC2 F FD S C B mc π).π = π := by
  unfold fibreC2
  split
  · rfl
  · simp only [fibreTr, fibreP, fibreQP, fibreNFP]
    split_ifs <;> rfl

end Risch.GK.C2
