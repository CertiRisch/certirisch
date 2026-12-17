import Risch.GC.C5c.Torsion
import Risch.GC.C6.C5c.SDVR
import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5c.RedL4C3

/-!
# ADR 0065 C5c-4: the torsion theorem for class C (`torsion_iff_red_C`)

The headline pinned at C5c-1 (§19.18; text identical to the frozen copy, sha256 `77974a1d…`), proved by L7's assembly
`torsion_of_L4` with L4 on the reduced curve, `eq_dA_red`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

open Risch.GC.C6 Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch CompPoly Risch.GC Risch.GC.C5c IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- **C6-7c-T1 (`torsion_iff_red_C_K`).** `torsion_iff_red_C` over `K` (§24.3). C5c-T1: The torsion theorem for class C (§19.7 L7): `torsion_of_L4` with L4 on `C̄`
(`eq_dA_red`). -/
theorem torsion_iff_red_C_K (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : goodRedCK R C B mc Bi mci δ = true)
    [Fact (Irreducible (redCurveK R C).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R C))]
    (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) (hxA : Risch.GC.K.pIntK R xA = true)
    (ha : ∀ i, Risch.GC.K.pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n mc).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (hvA : IsPlaceAK C B vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n mc xA a ε = true)
    (θ : List (Poly K)) (θO : Risch.GC.K.OC C)
    (hθO : (θO : FF C) = ∑ i : Fin C.n, algebraMap (Polynomial K) (FF C) (tp (lget θ i)) * B.elemR C i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n mc xA a ε θ η = true)
    (Lg : List (List K)) (hLg : Risch.GC.K.leftInvPK R Lg (taylorCK C.n mc xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (hdeg : Divisor.deg C D = 0) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R C),
      Risch.GC.K.PrincipalRel (redCurveK R C) (N • redDivK R C B Bi D) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  exact torsion_of_L4 C hn hl hA R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO hθO η hsep Lg hLg D hdeg N hN
    hred fun wA hwA d L hL E hE0 φ hφ =>
      eq_dA_red C hA R σ hR hgood xA a hPA hxA ha hD vA hvA ε hε θ η hsep wA hwA d L hL E hE0 φ hφ

end Risch.GC.C5c.OverK
