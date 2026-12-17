import Risch.GC.C6.C5b.BZ2
import Risch.GC.C6.C5b.BJ3
import Risch.GC.C6.C5b.Step4

/-!
# ADR 0065 C5b-2: C5b-I2 (steps 2–4 of Theorem CK′) by amendment B

`ψ̂ = ψ̂ε₀ + ψ̂(1 − ε₀)` in `Ô`. A's tube: `ψ̂ε₀ = ι₀(ψ̂)ε₀`, and `t^{Nd}` divides the reduction of `ι₀(ψ̂)` (B3.7). The other
tubes: `t^{Nd}` divides every coordinate of `ψ̂(1 − ε₀)` (B2.4). So every reduced coordinate `b̄ᵢ(x̄_A + t)` of `ψ̂` is
divisible by `t^{Nd}` (3C), and step 4 (`step4_main`) gives I2's conclusion (4C).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK)

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

/-- **C5b-I2 (steps 2–4), by amendment B.** -/
theorem step234_main (C : Curve K) [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true) (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (d : ℕ)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (hix : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E (Risch.AlgC.M4.xOC C)) xA d)
    (hiθ : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E θO) (thetaAK C.n xA θ a) d)
    (N : ℕ) (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : K) (b : Fin C.n → Polynomial K) (hc₀ : c₀ ≠ 0)
    (hb : InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b)
    (hdeg : ∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ))
    (hbint : ∀ i k, R.isInt ((b i).coeff k) = true) (hb1 : ∃ i k, R.res ((b i).coeff k) ≠ 0) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ i : Fin C.n,
      Risch.AlgC.M4.resPoly R (b i) =
        if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0 := by
  have hxAn : ‖σ xA‖ ≤ 1 := (hR.isInt_iff _).1 hxA
  have han : ∀ i, ‖σ (a.getD i 0)‖ ≤ 1 := fun i => (hR.isInt_iff _).1 (ha i)
  have hbn : ∀ i j, ‖σ ((b i).coeff j)‖ ≤ 1 := fun i j => (hR.isInt_iff _).1 (hbint i j)
  obtain ⟨ε₀, ι₀, -, hidem, hred, -, -, hι, -⟩ := tubeA_C R σ hR hA hgood xA hxAn a han ε θ η hε hsep
  -- `ψ` as an element of `O_(p)`
  set z : Risch.GC.K.OC C := ∑ i, algebraMap (Polynomial K) (Risch.GC.K.OC C) (b i) * wO hA i
  have hzFF : (z : FF C) = (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ) := by
    rw [hb, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hzB : InBK C B (z : FF C) b := by rw [hzFF]; exact hb
  have hzS : z ∈ zpO R σ hR hA hgood := fun m => by
    rw [coordO_eq hA hzB, TabAlg.coord_ofCoord]; exact hbn m
  set ψ : zpO R σ hR hA hgood := ⟨z, hzS⟩
  have hhat : hatS R σ hR hA hgood xA hxAn ψ = psiHat hA hgood σ hR xA hxAn b := by
    rw [hatS_eq_psiHat]
    congr 1
    funext m
    show TabAlg.coord (coordO hA z) m = b m
    rw [coordO_eq hA hzB, TabAlg.coord_ofCoord]
  -- A's tube (B3.7) and the others (B2.4)
  have h0 := dvd_red_iota_psi R σ hR hA hgood xA hxAn hxA a han ε θ η hsep θO hθO ε₀ hidem hred ι₀ hι E hE0 d
    hix hiθ N ψ (fun v => psi_mem_vpow xA vA hvA.1 E hE0 d N φ hφ c₀ hc₀ z hzFF v)
  rw [hhat] at h0
  have h1 := DvT_psi_sub_eps R σ hR hA hgood xA hxAn a hPA han vA hvA hD ε hε ε₀ hidem hred (N * d) z
    (psi_mem_Jpow xA vA E hE0 d N φ hφ c₀ hc₀ z hzFF) b hzB hbn
  -- (3C), then step 4
  refine step4_main hA R σ hR xA (N * d) b hdeg hb1 fun i => ?_
  refine dvd_resPoly_of_red R σ hR xA hxAn (b i) (hbn i) (N * d) ?_
  set ψh := psiHat hA hgood σ hR xA hxAn b
  have hsplit : shiftZp σ xA (b i) = ι₀ ψh * TabAlg.coord ε₀ i + TabAlg.coord (ψh * (1 - ε₀)) i := by
    have h := congrArg (fun u => TabAlg.coord u i) (show ψh = ψh * ε₀ + ψh * (1 - ε₀) by ring)
    rw [hι, TabAlg.coord_add, TabAlg.coord_smul] at h
    exact h
  rw [hsplit, map_add, map_mul]
  refine dvd_add (Dvd.dvd.mul_right h0 _) ?_
  have := map_dvd (PowerSeries.map PadicInt.toZMod) (h1 i)
  rwa [map_pow, PowerSeries.map_X] at this

end Risch.GC.C5b.OverK
