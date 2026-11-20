import Risch.G5.Unram
import Risch.G5.DiscRoots
import Risch.G5.OCEquiv

/-!
# ADR 0038 amendment G (W2–W3): a checked witness over a `π` coprime to `f` is unramified

Adopted from the review of amendment G (`a/RevE.lean`, review L-2; the name without the `rev_`
prefix): `e_one_of_coprime`. So G-S2's conclusion `w.e = 1` is implied (mutant P4 is equivalent).
-/

namespace Risch.G5
open Risch.GC Polynomial CompPoly

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

theorem e_one_of_coprime (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : checkMaxAt C B mc = true)
    {π : PQ} {w : PlaceW} (h : checkPlace C B π w = true)
    (hπf : IsCoprime (CPolynomial.toPoly π) (CPolynomial.toPoly f)) : w.e = 1 := by
  have pc := placeCheck_of h
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have : CharZero (Kμ w.μ) := algebraRat.charZero _
  obtain ⟨ε, hε⟩ := exists_expansion C B π w h
  have hys : 0 < w.ys.length := by have := pc.unif.1; omega
  refine e_eq_one hε f hf gw hgw hmax pc hys (RingHom.id _) ?_
  intro h0
  simp only [RingHom.id_apply] at h0
  have hmaxl := placeW_isMaximal hε pc
  have hy : yOC C ∈ placeW hε := by rw [← ker_resW, RingHom.mem_ker, resW_yOC hε hys, h0]
  have hyn : yOC C ^ C.n = algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) := by
    have := yOC_root C
    rw [toPoly_of_superF C hf, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
    exact this
  have hn : C.n ≠ 0 := by have := two_le_n_of_superF hf; omega
  have hfm : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly f) ∈ placeW hε :=
    hyn ▸ Ideal.pow_mem_of_mem _ hy _ (Nat.pos_of_ne_zero hn)
  have hπm : algebraMap ℚ[X] (OC C) (CPolynomial.toPoly π) ∈ placeW hε := by
    rw [mem_placeIdeal_iff, sigma_algebraMap, constantCoeff_rhoW pc.e_pos,
      ev2_pi (monic_of_checkIrrQZ pc.μIrr) pc.α_root]
  obtain ⟨a, b, hab⟩ := hπf
  apply hmaxl.ne_top
  rw [Ideal.eq_top_iff_one]
  have := congrArg (algebraMap ℚ[X] (OC C)) hab
  rw [map_add, map_mul, map_mul, map_one] at this
  rw [← this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hπm) (Ideal.mul_mem_left _ _ hfm)

end Risch.G5
