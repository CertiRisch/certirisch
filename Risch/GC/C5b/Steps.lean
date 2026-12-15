import Risch.GC.C5b.Step1
import Risch.GC.C5b.I2

/-!
# ADR 0065 C5b: the internal step statements C5b-I1–I3 (§18.3), under T1's hypotheses

The texts are the signed-off draft's (D-C5b-1: internal; T1's proof composes them). C5b-1 proves I1 from
`step1_main`; C5b-2 proves I2 from `step234_main` (amendment B); I3 is added by C5b-3.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK leftInvPK)
open Risch.AlgC.M4 (CheckI normCoord xOC resPoly)

namespace Risch.GC.C5b

local notation "tp" => CPolynomial.toPoly

section Steps

variable (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
  {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
  (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
  (hgood : Risch.GC.C5.goodRedC R.p C B mc Bi mci δ = true)
  (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : pIntK R xA = true)
  (ha : ∀ i, pIntK R (a.getD i 0) = true) (hD : (discB C.n mc).eval xA ≠ 0)
  (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
  (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
  (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
  (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
  (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
  (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
  (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaA C.n xA θ a) d)
  (L : List (List ℚ)) (hL : leftInvPK R L (taylorC C.n mc xA a δ d) d = true)
  (N : ℕ) (hN : 1 ≤ N)

include hn hl hA hR hp2 hgood hPA hxA ha hD hvA hε hE0 hEaff hd hθO hsep hix hiθ hL hN

/-- **C5b-I1 (step 1; Lemmas C1, C2).** If `N·X_E = (φ)`, then `ψ = (x − x_A)^{Nd}·c₀φ` is `Σᵢ bᵢ(x)wᵢ` with
`deg bᵢ + δᵢ ≤ Nd` (1C), every coefficient `p`-integral, and some coefficient a `p`-unit. -/
theorem ck_step1 (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InB C B ((xF C - algebraMap ℚ (FF C) xA) ^ (N * d) * (algebraMap ℚ (FF C) c₀ * φ)) b ∧
      (∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ)) ∧
      (∀ i k, R.isInt ((b i).coeff k) = true) ∧ ∃ i k, R.res ((b i).coeff k) ≠ 0 :=
  step1_main C hA R σ hR xA vA hvA.1 E hE0 hEaff d N φ hφ

/-- **C5b-I2 (steps 2–4; amendment B).** Mod `p`, `ψ ≡ c·(x − x_A)^{Nd}·w₀` (4C): `b₀` reduces to
`c̄·(T − x̄_A)^{Nd}` with `c̄ ≠ 0`, and every other `bᵢ` to `0`. -/
theorem ck_step234 (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : ℚ) (b : Fin C.n → Polynomial ℚ) (hc₀ : c₀ ≠ 0)
    (hb : InB C B ((xF C - algebraMap ℚ (FF C) xA) ^ (N * d) * (algebraMap ℚ (FF C) c₀ * φ)) b)
    (hdeg : ∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ))
    (hbint : ∀ i k, R.isInt ((b i).coeff k) = true) (hb1 : ∃ i k, R.res ((b i).coeff k) ≠ 0) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ i : Fin C.n,
      resPoly R (b i) = if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0 :=
  step234_main C hA R σ hR hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 d θ θO hθO η hsep hix hiθ N φ hφ c₀ b hc₀ hb
    hdeg hbint hb1

end Steps

end Risch.GC.C5b
