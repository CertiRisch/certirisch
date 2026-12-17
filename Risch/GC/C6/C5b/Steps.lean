import Risch.GC.C6.C5b.Step1
import Risch.GC.C6.C5b.I2
import Risch.GC.C6.C5b.I3

/-!
# ADR 0065 C5b: the internal step statements C5b-I1–I3 (§18.3), under T1's hypotheses

The texts are the signed-off draft's (D-C5b-1: internal; T1's proof composes them). C5b-1 proves I1 from
`step1_main`; C5b-2 proves I2 from `step234_main` (amendment B); C5b-3 proves I3 from `step56_main` (amendment B with
B.4a) and T1 (`ckPrime_K`) from the three, as in the draft.
-/

set_option linter.unusedSectionVars false

open CompPoly Risch Risch.GC Polynomial IsDedekindDomain
open Risch.GC.K (DegOnePrime pIntK leftInvPK)
open Risch.AlgC.M4 (CheckI normCoord xOC resPoly)

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

section Steps

variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
  {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
  (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
  (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
  (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
  (ha : ∀ i, pIntK R (a.getD i 0) = true) (hD : (discBK C.n mc).eval xA ≠ 0)
  (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
  (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
  (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
  (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
  (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
  (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
  (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)
  (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
  (N : ℕ) (hN : 1 ≤ N)

include hn hl hA hR hp2 hgood hPA hxA ha hD hvA hε hE0 hEaff hd hθO hsep hix hiθ hL hN

/-- **C5b-I1 (step 1; Lemmas C1, C2).** If `N·X_E = (φ)`, then `ψ = (x − x_A)^{Nd}·c₀φ` is `Σᵢ bᵢ(x)wᵢ` with
`deg bᵢ + δᵢ ≤ Nd` (1C), every coefficient `p`-integral, and some coefficient a `p`-unit. -/
theorem ck_step1 (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ) :
    ∃ (c₀ : K) (b : Fin C.n → Polynomial K), c₀ ≠ 0 ∧
      InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b ∧
      (∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ)) ∧
      (∀ i k, R.isInt ((b i).coeff k) = true) ∧ ∃ i k, R.res ((b i).coeff k) ≠ 0 :=
  step1_main C hA R σ hR xA vA hvA.1 E hE0 hEaff d N φ hφ

/-- **C5b-I2 (steps 2–4; amendment B).** Mod `p`, `ψ ≡ c·(x − x_A)^{Nd}·w₀` (4C): `b₀` reduces to
`c̄·(T − x̄_A)^{Nd}` with `c̄ ≠ 0`, and every other `bᵢ` to `0`. -/
theorem ck_step234 (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : K) (b : Fin C.n → Polynomial K) (hc₀ : c₀ ≠ 0)
    (hb : InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b)
    (hdeg : ∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ))
    (hbint : ∀ i k, R.isInt ((b i).coeff k) = true) (hb1 : ∃ i k, R.res ((b i).coeff k) ≠ 0) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ i : Fin C.n,
      resPoly R (b i) = if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0 :=
  step234_main C hA R σ hR hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 d θ θO hθO η hsep hix hiθ N φ hφ c₀ b hc₀ hb
    hdeg hbint hb1


/-- **C5b-I3 (steps 5–6; Lemmas C3, C4, C9).** From (4C): `g` discs for tiny Abel (one per `ω_{i,a}`), with zeros
`Wᴺ` and poles `(sᵈ)ᴺ`, the vanishing residues (step 6, by the dual basis), the rank condition (HC9), and
`W = sᵈ ⇒ E = d·A`. -/
theorem ck_step56 (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ)
    (c₀ : K) (b : Fin C.n → Polynomial K) (hc₀ : c₀ ≠ 0)
    (hb : InBK C B ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) b)
    (hdeg : ∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (N * d : ℕ))
    (hbint : ∀ i k, R.isInt ((b i).coeff k) = true) (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hred : ∀ i : Fin C.n,
      resPoly R (b i) = if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (W : ℤ_[R.p][X]) (Δ : Fin (holoIdxC C.n δ).length → Risch.Jac.Padic.Disc R.p),
      Risch.Jac.Padic.Dist W ∧ W.natDegree = d ∧ (∀ j, (Δ j).Hyp) ∧
      (∀ j, (Δ j).F = Risch.Jac.Padic.integ (Δ j).ω) ∧ (∀ j, (Δ j).Z = W ^ N) ∧ (∀ j, (Δ j).D = (X ^ d) ^ N) ∧
      (∀ j k, 1 ≤ k → Risch.Jac.Padic.res ((Δ j).D ^ k) ((Δ j).ω * (Δ j).B ^ k) = 0) ∧
      (∀ x : Fin d → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
        ∃ j, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (Δ j).ω * x k‖ = 1) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) :=
  step56_main C hA R σ hR hgood xA a hPA hxA ha hD vA hvA ε hε E hE0 hEaff d hd θ θO hθO η hsep hix hiθ L hL N hN φ hφ
    c₀ b hc₀ hb hbint cbar hcbar hred

end Steps

/-! ## C5b-T1: Theorem CK′ over `K` -/

/-- **C5b-T1 (Theorem CK′; §10.2).** Under HC1–HC10 at the degree-one prime `R`, no positive multiple of
`X_E = E − d·A` is principal. -/
theorem ckPrime_K (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R C B mc Bi mci δ = true)
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List K)) (hL : leftInvPK R L (taylorCK C.n mc xA a δ d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨c₀, b, hc₀, hb, hdeg, hbint, hb1⟩ := ck_step1 C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε
    E hE0 hEaff d hd θ θO hθO η hsep hix hiθ L hL N hN φ hφ
  obtain ⟨cbar, hcbar, hred⟩ := ck_step234 C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε
    E hE0 hEaff d hd θ θO hθO η hsep hix hiθ L hL N hN φ hφ c₀ b hc₀ hb hdeg hbint hb1
  obtain ⟨W, Δ, hW, hWd, hΔ, hF, hZ, hDD, hres, hrank, hEA⟩ := ck_step56 C hn hl hA R σ hR hp2 hgood xA a hPA hxA
    ha hD vA hvA ε hε E hE0 hEaff d hd θ θO hθO η hsep hix hiθ L hL N hN φ hφ c₀ b hc₀ hb hdeg hbint cbar hcbar hred
  exact hDA (hEA (Risch.G5.disc_kernel5 hp2 Δ hΔ hF hW hWd hN hZ hDD hres hrank))

end Risch.GC.C5b.OverK
