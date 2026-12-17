import Risch.GC.C6.C5c.OfQ
import Risch.GC.C6.Descent

/-!
# ADR 0065 C6-7de-T1: the torsion transfer from `K′` to `K` (§25.2; signed draft `a64cde01…`)

`torsion_iff_red_C_ext`: the torsion question for `D` over `K`, answered by `torsion_iff_red_C_K` at a base point over
`K′ ⊇ K` on `C′ = mapC ι C`. `⇐`: `k·D` principal over `K` stays principal over `K′` (`principal_divBCK`), so
`deg D′ = 0` (`deg_divOf`); C6-7c's theorem at `K′` gives `N·D′` principal, and `descent_nsmul` brings it down.
-/

namespace Risch.GC.C5c.OverK

open CompPoly Risch Risch.GC Risch.GC.K Risch.GC.C5c Risch.GC.C5b.OverK IsDedekindDomain Polynomial
open Risch.GC.K (DegOnePrime DegOnePrimeSystem pIntK leftInvPK)
open Risch.AlgC.M2 (divBCK)

local notation "tp" => CPolynomial.toPoly

/-- **C6-7de-T1 (`torsion_iff_red_C_ext`).** The torsion question for `D` over `K`, from `torsion_iff_red_C_K` at a
base point over `K′ ⊇ K` on the base-changed curve `C′ = mapC ι C` with the mapped certificate. -/
theorem torsion_iff_red_C_ext {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K')
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    [Fact (Irreducible (CM.mapC ι C).toPolyK)]
    (R : DegOnePrime K') [Fact R.p.Prime] (σ : K' →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (hgood : Risch.GC.C6.goodRedCK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
      = true)
    [Fact (Irreducible (redCurveK R (CM.mapC ι C)).toPolyK)]
    [Algebra.IsSeparable (RatFunc (Kbar R.p)) (FF (redCurveK R (CM.mapC ι C)))]
    (xA : K') (a : List K') (hPA : checkPtAK C.n (CM.mapMC ι mc) xA a = true) (hxA : pIntK R xA = true)
    (ha : ∀ i, pIntK R (a.getD i 0) = true)
    (hD : (discBK C.n (CM.mapMC ι mc)).eval xA ≠ 0)
    (vA : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC ι C))) (hvA : IsPlaceAK (CM.mapC ι C) (CM.mapB ι B) vA xA a)
    (ε : List (ZMod R.p)) (hε : checkTubeK R C.n (CM.mapMC ι mc) xA a ε = true)
    (θ : List (Poly K')) (θO : Risch.GC.K.OC (CM.mapC ι C))
    (hθO : (θO : FF (CM.mapC ι C)) = ∑ i : Fin (CM.mapC ι C).n,
      algebraMap (Polynomial K') (FF (CM.mapC ι C)) (tp (lget θ i)) * (CM.mapB ι B).elemR (CM.mapC ι C) i)
    (η : List (ZMod R.p)) (hsep : checkSepK R C.n (CM.mapMC ι mc) xA a ε θ η = true)
    (Lg : List (List K'))
    (hLg : leftInvPK R Lg (taylorCK C.n (CM.mapMC ι mc) xA a δ (genusC δ)) (genusC δ) = true)
    (D : Risch.GC.K.Divisor C) (N : ℕ) (hN : 1 ≤ N)
    (hred : ∃ φ : FF (redCurveK R (CM.mapC ι C)),
      Risch.GC.K.PrincipalRel (redCurveK R (CM.mapC ι C))
        (N • redDivK R (CM.mapC ι C) (CM.mapB ι B) (CM.mapB ι Bi) (divBCK ι C (CM.mapC ι C) D)) 0 φ) :
    (∃ φ : FF C, Risch.GC.K.PrincipalRel C (N • D) 0 φ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : FF C, Risch.GC.K.PrincipalRel C (k • D) 0 φ := by
  classical
  have hC : (CM.mapC ι C).n = C.n ∧ (CM.mapC ι C).low = C.low.map (CPolynomial.mapRingHom ι) := ⟨rfl, rfl⟩
  have hA' : Risch.GC.AC.checkAccept (CM.mapC ι C) (CM.mapB ι B) (CM.mapMC ι mc) (CM.mapB ι Bi) (CM.mapMC ι mci) δ
      = true := by rw [Risch.GC.AC.checkAccept_map]; exact hA
  have hl' : (CM.mapC ι C).low.length = (CM.mapC ι C).n := by
    simp only [CM.mapC, CM.LM, List.length_map]; exact hl
  constructor
  · rintro ⟨φ, hφ⟩; exact ⟨N, hN, φ, hφ⟩
  rintro ⟨k, hk, φ, hφ⟩
  have hK' : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
  obtain ⟨ιF, hx, hy, hc⟩ := Risch.AlgC.M2.exists_bcMapK ι C (CM.mapC ι C) hC
  have hF : Risch.AlgC.M2.RelMapK ι C (CM.mapC ι C) ιF := ⟨hx, hy, hc⟩
  have hcov := fun Q' => Risch.AlgC.M2.exists_place_overK hK' ι C (CM.mapC ι C) hC ιF hx hy hc Q'
  -- `k·D` principal over `K` stays principal over `K′`
  have hk' := Risch.AlgC.M2.principal_divBCK ι C (CM.mapC ι C) ιF hF hcov (k • D) φ hφ
  rw [Risch.AlgC.M2.divBCK_nsmul ι C (CM.mapC ι C) ιF hF hcov] at hk'
  -- so `D′` has degree 0 (principal divisors do)
  have hdeg' : Divisor.deg (CM.mapC ι C) (divBCK ι C (CM.mapC ι C) D) = 0 := by
    have h1 := deg_divOf hA' hk'.1
    rw [divOf_of_principalRel hk', sub_zero, deg_nsmul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (by exact_mod_cast h) (by omega : k ≠ 0)
    · exact h
  -- the torsion theorem at `K′`, then the descent
  have hN' := (torsion_iff_red_C_K (CM.mapC ι C) hn hl' hA' R σ hR hp2 hgood xA a hPA hxA ha hD vA hvA ε hε θ θO
    hθO η hsep Lg hLg (divBCK ι C (CM.mapC ι C) D) hdeg' N hN hred).2 ⟨k, hk, _, hk'⟩
  exact Risch.GC.C6.descent_nsmul hK ι C (CM.mapC ι C) hC D N hN'

end Risch.GC.C5c.OverK
