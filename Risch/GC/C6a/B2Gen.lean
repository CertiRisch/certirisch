import Risch.GC.C6a.BCDefs
import Risch.GK.BC.RatC6a

/-!
# ADR 0065 C6a-3 (c): P8's `b2` lemmas with the local facts as hypotheses (signed, §27.9; draft `4f4df082…`)

Copies of P8's `b2_local_P`, `b2_local_w_P`, `b2_fibre_ok_P` (`B2P`) and `sepFK_fibre_ok_P` (`SepP`), with the calls
to class P's `place_complete_P` / `place_distinct_P` replaced by the hypotheses `CompleteBC` / `DistinctBC`
(D-C6a34-1). Smoothness is not used.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open scoped Risch.GK.BC.RatInst
open IsDedekindDomain Risch.NumField

namespace Risch.GC.C6a

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-! ## (c) P8's `b2` lemmas with the local facts as hypotheses (D-C6a34-1) -/

theorem b2_local_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    (hcop : ∀ a ∈ μs, ∀ b ∈ μs, a ≠ b → IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    (πj : Poly K → Poly K)
    (hμk : ∀ μk ∈ μs, μk.leadingCoeff = 1) (hμkirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly μk))
    (hπj : ∀ μk ∈ μs, (πj μk).leadingCoeff = 1)
    (hπjirr : ∀ μk ∈ μs, Irreducible (CPolynomial.toPoly (πj μk)))
    (hroot : ∀ μk ∈ μs, nred μk (sevalQ μk 1 (πj μk) [mapP w.α]).head! = 0) :
    (∀ μk ∈ μs, ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' ↔ Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ μs, Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q'.asIdeal) ∧
    (∀ μk ∈ μs, ∀ μk' ∈ μs, ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (πj μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (πj μk')) Q' → μk = μk') :=
  Risch.GK.BC.b2_local_gen (Rat.castHom K) (Risch.GK.BC.RatC6a.isAlgebraic_rat hK) S₀ S C B mc hmax hmaxK ((Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).1 hc) hd hspK π w hw P hP μs hprod hcop πj hμk hμkirr hπj hπjirr hroot

theorem b2_local_w_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (π : PQ) (w : Risch.GC.K.PlaceWK ℚ W₀) (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    (P : HeightOneSpectrum (Risch.GC.OC C)) (hP : Risch.GC.K.PlaceIs C w P.asIdeal) :
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)),
        LiesOver C K (.inl Qh) (.inl P) 1 ∧
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
          Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' ↔
            Q' = Qh.asIdeal) ∧
    (∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
        LiesOver C K (.inl Q') (.inl P) e →
        ∃ μk ∈ b2_facs Fs (mapP w.μ), Risch.GC.K.PlaceIs (C.baseChange K)
          (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q'.asIdeal) ∧
    (∀ μk ∈ b2_facs Fs (mapP w.μ), ∀ μk' ∈ b2_facs Fs (mapP w.μ),
        ∀ Q' : Ideal (Risch.GC.K.OC (C.baseChange K)),
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk (b2_piOf Fs π w.α μk)) Q' →
        Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w μk' (b2_piOf Fs π w.α μk')) Q' →
          μk = μk') :=
  Risch.GK.BC.b2_local_w_gen (Rat.castHom K) (Risch.GK.BC.RatC6a.isAlgebraic_rat hK) S₀ S Fs C B mc hmax hmaxK ((Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).1 hc) hd hspK π w hw P hP

theorem b2_fibre_ok_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (fw : Risch.GC.K.FibreWK ℚ W₀) (ms : List ℤ) (hlen : ms.length = fw.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B fw = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP fw.π)) :
    ∃ sep, Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sep⟩ = true :=
  Risch.GK.BC.b2_fibre_ok_gen (Rat.castHom K) (Risch.GK.BC.RatC6a.isAlgebraic_rat hK) S₀ S Fs C hn B mc hB0 hBK ((Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).1 hc) hd hspK fw ms hlen hfw πj hπj

open Risch.G5 Risch.GCInt Risch.AlgC.M1 in
theorem sepFK_fibre_ok_gen (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hc : CompleteBC S₀ S C B) (hd : DistinctBC S₀ S C B)
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π)) :
    Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc mc) z πj⟩ = true :=
  Risch.GK.BC.sepFK_fibre_ok_gen (Rat.castHom K) (Risch.GK.BC.RatC6a.isAlgebraic_rat hK) S₀ S Fs C hn B mc hB0 hBK ((Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).1 hc) hd hspK z hlen hfw πj hπj

end Risch.GC.C6a
