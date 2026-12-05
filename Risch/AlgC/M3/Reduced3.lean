import Risch.AlgC.M3.ReducedK3
import Risch.K0.DivToK

/-!
# ADR 0060 stage S4: reduced representatives on K1 (`exists_reducedK3`, `exists_reduced3`), verbatim

`exists_reducedK3` is `exists_reducedK3_core` (`ReducedK3.lean`); `exists_reduced3` is its `K = ℚ` case
through K0's bridges (`IsReducedAlong_iff`, `PrincipalRel_iff`), as milestone 2's `exists_reduced`.
-/

section
namespace Risch.G5.K
open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-exists_reducedK (`exists_reducedK`; source: K0-E2 [E-S2 over 'K'; A.7's preview restated]).** Generated K1 text (ADR 0060 part 2). -/
theorem exists_reducedK3 (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : Risch.GC.K.superF C = some f)
    (s t : Poly K) (hgw : s * f + t * CPolynomial.derivative f = 1)
    (A : Risch.GC.K.Place C) (Dv : Risch.GC.K.Divisor C) :
    ∃ (E : Risch.GC.K.Divisor C) (r : ℤ) (a : FF C),
      Risch.GC.K.IsReducedAlong C A E ∧
        Risch.GC.K.PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  exact Risch.AlgC.M3.exists_reducedK3_core hK C f hf s t hgw A Dv
end Risch.G5.K
end

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-exists_reduced (`exists_reduced`; source: E-S2 [C1d], reduced representatives exist over 'ℚ').** Generated K1 text (ADR 0060 part 2). -/
theorem exists_reduced3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (A : Place C) (D : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C),
      IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by
  obtain ⟨E, r, a, hE, hP⟩ := Risch.G5.K.exists_reducedK3 inferInstance C f hf gw.s gw.t hgw A D
  exact ⟨E, r, a, (Risch.K0.Wrap.IsReducedAlong_iff C A E).1 hE,
    (Risch.K0.Wrap.PrincipalRel_iff C D _ a).1 hP⟩
end Risch.G5
end
