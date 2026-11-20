import Risch.G5.RiemDA
import Risch.G5.RiemTaylor
import Risch.G5.RiemRank
import Risch.G5.RiemTorsRed
import Risch.G5.CompleteBasic

/-!
# G5c milestone 4: F-S1 `eq_dA_of_linEq` (ADR 0038 amendment F, C4)

At a good prime, at a rational non-branch point `A = (x_A, y_A)` (`x_A` `p`-integral, `y_A` a
`p`-unit) where the reduced Taylor matrix has full rank `d` (`leftInvP`, check (ii)): an effective
divisor on `C̄` linearly equivalent to `dĀ` is `dĀ`.

`eq_dA_generic` on `C̄ : yⁿ = f̄` over `𝓀[𝕂]` at `Ā`: `f̄` is squarefree (the reduced Bézout
identity) of degree `deg f`, `Ā` lies on `C̄` (`redPt_onCurve`), and the rank hypothesis is
`ker_red_of_leftInvP` with the reduced Taylor matrix identified by `taylorRow_red` (C4b).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly Valued

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **F-S1 (C4), `ℓ(dĀ) = 1` at full rank.** At a good prime, at a rational non-branch point
`A = (x_A, y_A)` (`x_A` `p`-integral, `y_A` a `p`-unit) where the reduced Taylor matrix has full
rank `d` (`leftInvP`, check (ii)): an effective divisor on `C̄` linearly equivalent to `dĀ` is
`dĀ`. -/
theorem eq_dA_of_linEq (n : ℕ) (f : PQ) (gw : GoodW) (hp : goodRed5 p n f gw = true)
    (hgcd : Nat.gcd n f.natDegree = 1) (xA yA : ℚ)
    (hA : yA ^ n = (CompPoly.CPolynomial.toPoly f).eval xA) (hx : pInt p xA = true)
    (hy : pUnit p yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List ℚ))
    (hL : leftInvP p L (taylorM n f xA yA d) d = true) (E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : LinEqK n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) E
      ((d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1)) :
    E = (d : ℤ) • Finsupp.single (ptBar (p := p) xA yA) 1 := by
  classical
  obtain ⟨hmod, hfp, hsp, htp, hlc, hgw⟩ := goodRed5_unpack hp
  have hn2 := two_le_of_mod n hmod
  have hnK : (n : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res n hmod
  have hfi := qInt_toPoly (p := p) f hfp
  set F := redPoly (p := p) (CompPoly.CPolynomial.toPoly f) with hFdef
  -- `f̄` separable, of degree `deg f`
  have hsep : F.Separable := by
    have hsi := qInt_toPoly (p := p) gw.s hsp
    have hti := qInt_toPoly (p := p) gw.t htp
    have hB := congrArg (redPoly (p := p)) (bezout_toPoly hgw)
    rw [redPoly_add (qInt_mul hsi hfi) (qInt_mul hti (qInt_derivative hfi)), redPoly_mul hsi hfi,
      redPoly_mul hti (qInt_derivative hfi), redPoly_derivative hfi, redPoly_one] at hB
    exact ⟨_, _, hB⟩
  have hlc' : pUnit p ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F.natDegree = f.natDegree := by
    rw [hFdef, natDegree_redPoly_eq _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : F ≠ 0 := by
    intro h0
    have := hsep
    rw [h0] at this
    exact not_separable_zero this
  -- `Ā` on `C̄`, `ȳ_A ≠ 0`
  have hxK : ‖algebraMap ℚ 𝕂 xA‖ ≤ 1 := norm_alg_le_of_pInt _ hx
  have hyA1 : ‖((yA : ℚ) : ℚ_[p])‖ = 1 := by
    rw [← norm_algebraMap_rat (p := p)]; exact norm_eq_one_of_pUnit _ hy
  have hη : Risch.JacK.rd (algebraMap ℚ 𝕂 yA) ≠ 0 := by
    rw [Ne, Risch.JacK.rd_eq_zero_iff (by rw [norm_algebraMap_rat]; exact le_of_eq hyA1),
      norm_algebraMap_rat, hyA1]
    exact lt_irrefl 1
  have hon : onCurveK n F (ptBar (p := p) xA yA) := by
    rw [← redPt_ptBar xA yA hxK]
    refine redPt_onCurve n (by omega) _ hfi _ ?_
    show (algebraMap ℚ 𝕂 yA) ^ n = (toKK (p := p) (CPolynomial.toPoly f)).eval (algebraMap ℚ 𝕂 xA)
    rw [toKK, eval_map, ← map_pow, hA, eval₂_at_apply]
  have hP : (Risch.JacK.rd (algebraMap ℚ 𝕂 yA)) ^ n = F.eval (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) := hon
  -- the rank hypothesis
  have hrank : ∀ v : Fin d → 𝓀[𝕂], (∀ ij ∈ holoIdx n F.natDegree, ∑ l : Fin d,
      PowerSeries.coeff (l : ℕ) (shiftK ((X : (𝓀[𝕂])[X]) ^ ij.1) (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) *
        (brK n F (Risch.JacK.rd (algebraMap ℚ 𝕂 xA)) (Risch.JacK.rd (algebraMap ℚ 𝕂 yA)))⁻¹ ^ ij.2) *
        v l = 0) → v = 0 := by
    intro v hv
    refine ker_red_of_leftInvP L _ d hL v fun j => ?_
    have hj : (taylorM n f xA yA d)[j] =
        taylorRow n f xA yA d ((holoIdx n f.natDegree)[(j : ℕ)]'(by
          have := j.2; simp only [taylorM, List.length_map] at this; exact this)) := by
      show ((holoIdx n f.natDegree).map (taylorRow n f xA yA d))[(j : ℕ)] = _
      rw [List.getElem_map]
    rw [hj]
    have hmem : (holoIdx n f.natDegree)[(j : ℕ)]'(by
        have := j.2; simp only [taylorM, List.length_map] at this; exact this) ∈
        holoIdx n F.natDegree := by rw [hdF]; exact List.getElem_mem _
    have := hv _ hmem
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact taylorRow_red n f gw hp xA yA hA hx hy d _ _ l l.2
  have hsq : Squarefree F := hsep.squarefree
  exact eq_dA_generic n hnK hn2 F hF0 hsq (by rw [hdF]; exact hgcd) _ _ hη hP d hd hrank E hE0 hlin

end Reduction

end Risch.G5
