import Risch.G5.K.RiemTaylor
import Risch.G5.K.RiemRank
import Risch.G5.K.RiemTorsRed
import Risch.G5.K.CompleteBasic
import Risch.G5.RiemDA

/-!
# ADR 0058 part A S2: `ℓ(dĀ) = 1` at full rank, through `σ₀` (G5 `RiemDAp` over `K`)

`main`'s `eq_dA_of_linEq` (F-S1, C4) with the readings through `σ₀ : K →+* ℚ_[R.p]` at a good service prime
`R` (`R.Realizes σ₀`): at a non-branch `K`-point `A` where the reduced Taylor matrix has full rank (`leftInvPK`),
an effective divisor on `C̄` linearly equivalent to `dĀ` is `dĀ`. `main`'s `eq_dA_generic` (over any field)
is reused from `Risch.G5.RiemDA`. **Deviation, flagged:** that module reaches `ℚ` modules whose proofs are
wrappers (through `RiemDAAux`, `S1Prep`); this leaf of the `K` chain imports it (no cycle: nothing in
`Risch.K0.G5Compat`'s closure imports this module). Moving `eq_dA_generic`'s closure to `Risch.G5.Base` would
remove the import.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Polynomial Risch.GC Risch.GC.K CompPoly Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
include hR

local notation "𝕂" => PadicAlgCl R.p

/-- **F-S1 (C4) over `K`, `ℓ(dĀ) = 1` at full rank.** -/
theorem eq_dA_of_linEqσ (n : ℕ) (f : Poly K) (gw : GoodWK K) (hp : goodRed5K R n f gw = true)
    (hgcd : Nat.gcd n f.natDegree = 1) (xA yA : K)
    (hA : yA ^ n = (CompPoly.CPolynomial.toPoly f).eval xA) (hx : pIntK R xA = true)
    (hy : pUnitK R yA = true) (d : ℕ) (hd : 1 ≤ d) (L : List (List K))
    (hL : leftInvPK R L (taylorMK n f xA yA d) d = true) (E : PtK 𝓀[𝕂] →₀ ℤ) (hE0 : 0 ≤ E)
    (hlin : LinEqK n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) E
      ((d : ℤ) • Finsupp.single (ptBarσ σ₀ xA yA) 1)) :
    E = (d : ℤ) • Finsupp.single (ptBarσ σ₀ xA yA) 1 := by
  classical
  obtain ⟨hmod, hfp, hsp, htp, hlc, hgw⟩ := goodRed5_unpackK R hp
  have hn2 := G5.two_le_of_mod n hmod
  have hnK : (n : 𝓀[𝕂]) ≠ 0 := G5.natCast_ne_zero_res n hmod
  have hfi := qInt_toPolyσ R hR f hfp
  set F := redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f) with hFdef
  -- `f̄` separable, of degree `deg f`
  have hsep : F.Separable := by
    have hsi := qInt_toPolyσ R hR gw.s hsp
    have hti := qInt_toPolyσ R hR gw.t htp
    have hB := congrArg (redPolyσ σ₀) (bezout_toPolyK hgw)
    rw [redPoly_addσ (qInt_mulσ hsi hfi) (qInt_mulσ hti (qInt_derivativeσ hfi)), redPoly_mulσ hsi hfi,
      redPoly_mulσ hti (qInt_derivativeσ hfi), redPoly_derivativeσ hfi, redPoly_oneσ] at hB
    exact ⟨_, _, hB⟩
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hdF : F.natDegree = f.natDegree := by
    rw [hFdef, natDegree_redPoly_eqσ R hR _ hlc', CPolynomial.natDegree_toPoly]
  have hF0 : F ≠ 0 := by
    intro h0
    have := hsep
    rw [h0] at this
    exact not_separable_zero this
  -- `Ā` on `C̄`, `ȳ_A ≠ 0`
  have hxK : ‖embσ σ₀ xA‖ ≤ 1 := norm_le_one_of_pIntσ R hR _ hx
  have hyA1 : ‖embσ σ₀ yA‖ = 1 := norm_eq_one_of_pUnitσ R hR _ hy
  have hη : Risch.JacK.rd (embσ σ₀ yA) ≠ 0 := by
    rw [Ne, Risch.JacK.rd_eq_zero_iff (le_of_eq hyA1), hyA1]
    exact lt_irrefl 1
  have hon : onCurveK n F (ptBarσ σ₀ xA yA) := by
    rw [← redPt_ptBarσ σ₀ xA yA hxK]
    refine redPt_onCurveσ σ₀ n (by omega) _ hfi _ ?_
    show (embσ σ₀ yA) ^ n = (toKKσ (embσ σ₀) (CPolynomial.toPoly f)).eval (embσ σ₀ xA)
    rw [toKKσ, eval_map, ← map_pow, hA, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
  have hP : (Risch.JacK.rd (embσ σ₀ yA)) ^ n = F.eval (Risch.JacK.rd (embσ σ₀ xA)) := hon
  -- the rank hypothesis
  have hrank : ∀ v : Fin d → 𝓀[𝕂], (∀ ij ∈ holoIdx n F.natDegree, ∑ l : Fin d,
      PowerSeries.coeff (l : ℕ) (shiftK ((X : (𝓀[𝕂])[X]) ^ ij.1) (Risch.JacK.rd (embσ σ₀ xA)) *
        (brK n F (Risch.JacK.rd (embσ σ₀ xA)) (Risch.JacK.rd (embσ σ₀ yA)))⁻¹ ^ ij.2) *
        v l = 0) → v = 0 := by
    intro v hv
    refine ker_red_of_leftInvPσ R hR L _ d hL v fun j => ?_
    have hj : (taylorMK n f xA yA d)[j] =
        taylorRowK n f xA yA d ((holoIdx n f.natDegree)[(j : ℕ)]'(by
          have := j.2; simp only [taylorMK, List.length_map] at this; exact this)) := by
      show ((G5.holoIdx n f.natDegree).map (taylorRowK n f xA yA d))[(j : ℕ)] = _
      rw [List.getElem_map]
    rw [hj]
    have hmem : (holoIdx n f.natDegree)[(j : ℕ)]'(by
        have := j.2; simp only [taylorMK, List.length_map] at this; exact this) ∈
        holoIdx n F.natDegree := by rw [hdF]; exact List.getElem_mem _
    have := hv _ hmem
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact taylorRow_redσ R hR n f gw hp xA yA hA hx hy d _ _ l l.2
  have hsq : Squarefree F := hsep.squarefree
  exact G5.eq_dA_generic n hnK hn2 F hF0 hsq (by rw [hdF]; exact hgcd) _ _ hη hP d hd hrank E hE0 hlin

end Risch.G5.K
