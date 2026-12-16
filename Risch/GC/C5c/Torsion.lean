import Risch.GC.C5c.RedL4C3

/-!
# ADR 0065 C5c-4: the torsion theorem for class C (`torsion_iff_red_C`)

The headline pinned at C5c-1 (§19.18; text identical to the frozen copy, sha256 `77974a1d…`), proved by L7's assembly
`torsion_of_L4` with L4 on the reduced curve, `eq_dA_red`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open Risch CompPoly Risch.GC Risch.GC.C5 Risch.GC.C5b Risch.GC.C5c IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **C5c-T1 (`torsion_iff_red_C`).** The torsion theorem for class C (§19.7 L7): `torsion_of_L4` with L4 on `C̄`
(`eq_dA_red`). -/
theorem torsion_iff_red_C (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime ℚ) [Fact R.p.Prime] (σ : ℚ →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : goodRedC R.p C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurve R.p C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurve R.p C))]
    (xA : ℚ) (a : List ℚ) (hPA : checkPtA C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discB C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceA C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTube R C.n mc xA a ε = true)
    (θ : List (Poly ℚ)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial ℚ) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSep R C.n mc xA a ε θ η = true)
    (Lg : List (List ℚ)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurve R.p C),
      Risch.GC.K.PrincipalRel (redCurve R.p C) (N • redDiv R.p C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact torsion_of_L4 C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep Lg hLg D hdeg N hN
    hred fun wA hwA d L hL E hE0 φ hφ =>
      eq_dA_red C hA R σ hR hgood xA a hPA hxA ha hD vA hvA ε hε θ η hsep wA hwA d L hL E hE0 φ hφ

end Risch.GC.C5c
