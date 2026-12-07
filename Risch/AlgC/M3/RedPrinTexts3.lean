import Risch.AlgC.M3.RedPrinK3
import Risch.AlgC.M3.RedDegQ3
import Risch.K0.G5Compat

/-!
# ADR 0060 stage S4: D-S3e on the K1 model, the signed texts (verbatim)

`red_principalσ3` and `linEqK_redDivσ3` are their cores (`RedPrinK3.lean`); `red_principal3` and
`linEqK_redDiv3` are the `K = ℚ` cases at `R = Rp p`, `σ₀ = algebraMap ℚ ℚ_[p]` (K0's `goodRed5K_eq`,
`redPolyσ_eq`, `PrincipalRel_iff`; `redFnσ_eq`, `redDivσ3_eq`).
-/

namespace Risch.AlgC.M3

variable {p : ℕ} [Fact p.Prime]

/-- `primBσ` at `ℚ → ℚ_[p]` is `primB`. -/
lemma primBσ_eq {n : ℕ} (b : Fin n → Polynomial ℚ) :
    Risch.G5.K.primBσ (algebraMap ℚ ℚ_[p]) b = Risch.G5.primB p b := by
  funext k
  rw [Risch.G5.K.primBσ, Risch.G5.primB, Risch.K0.G5C.pContσ_eq]

/-- `redFnσ` at `ℚ → ℚ_[p]` is `redFn`. -/
lemma redFnσ_eq {n : ℕ} (b : Fin n → Polynomial ℚ) (q : Polynomial ℚ) :
    Risch.G5.K.redFnσ (algebraMap ℚ ℚ_[p]) b q = Risch.G5.redFn (p := p) b q := by
  simp only [Risch.G5.K.redFnσ, Risch.G5.redFn, primBσ_eq, Risch.K0.G5C.redPolyσ_eq]

end Risch.AlgC.M3

section
namespace Risch.G5.K
open Polynomial Risch.GC Risch.GC.K CompPoly Valued
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl R.p
/-- **M3-K1-red_principalσ (`red_principalσ`; source: D-S3e over 'K' [C2's divisor form, 'red[div a] = div[ā]']).** Generated K1 text (ADR 0060 part 2). -/
theorem red_principalσ3 (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hdeg : 1 ≤ f.natDegree)
    (gw : GoodWK K) (hp : goodRed5K R C.n f gw = true) (D E : Risch.GC.K.Divisor C) (a : FF C) (hDE : Risch.GC.K.PrincipalRel C D E a)
    (b : Fin C.n → Polynomial K) (q : Polynomial K) (hq : q ≠ 0)
    (hz : InRK C (a * algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) q)) b)
    (Pb : Risch.AlgC.M3.PtK3 𝓀[𝕂]) (hPb : Risch.AlgC.M3.onCurveK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) Pb) :
    Risch.AlgC.M3.ordK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) (redFnσ σ₀ b q).1 Pb =
      Risch.AlgC.M3.ordK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f))
          (fun k => if (k : ℕ) = 0 then (redFnσ σ₀ b q).2 else 0) Pb +
        ((Risch.AlgC.M3.redDivσ3 σ₀ C f D Pb - Risch.AlgC.M3.redDivσ3 σ₀ C f E Pb : ℤ) : WithTop ℤ) := by
  exact red_principalσ3_core R hR C f hf hdeg gw hp D E a hDE b q hq hz Pb hPb
end Risch.G5.K
end

section
namespace Risch.G5.K
open Polynomial Risch.GC Risch.GC.K CompPoly IsDedekindDomain Valued
open Risch.AlgC (IrrCertSystem)
open Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (R : DegOnePrime K) [hpR : Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
/-- **M3-K1-linEqK_redDivσ (`linEqK_redDivσ`; source: D-S3e as linear equivalence).** Generated K1 text (ADR 0060 part 2). -/
theorem linEqK_redDivσ3 (hR : R.Realizes σ₀) (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (hdeg : 1 ≤ f.natDegree) (gw : GoodWK K)
    (hp5 : goodRed5K R C.n f gw = true) (D E : Risch.GC.K.Divisor C) (a : FF C) (hDE : Risch.GC.K.PrincipalRel C D E a) :
    Risch.AlgC.M3.LinEqK3 C.n (redPolyσ σ₀ (CompPoly.CPolynomial.toPoly f)) (Risch.AlgC.M3.redDivσ3 σ₀ C f D)
      (Risch.AlgC.M3.redDivσ3 σ₀ C f E) := by
  exact linEqK_redDivσ3_core R hR C f hf hdeg gw hp5 D E a hDE
end Risch.G5.K
end

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-red_principal (`red_principal`; source: D-S3e [C2's divisor form, 'red[div a] = div[ā]']).** Generated K1 text (ADR 0060 part 2). -/
theorem red_principal3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f) (hdeg : 1 ≤ f.natDegree)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (D E : Divisor C) (a : FF C) (hDE : PrincipalRel C D E a)
    (b : Fin C.n → Polynomial ℚ) (q : Polynomial ℚ) (hq : q ≠ 0)
    (hz : InR C (a * algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) b)
    (Pb : Risch.AlgC.M3.PtK3 𝓀[𝕂]) (hPb : Risch.AlgC.M3.onCurveK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    Risch.AlgC.M3.ordK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (redFn (p := p) b q).1 Pb =
      Risch.AlgC.M3.ordK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
          (fun k => if (k : ℕ) = 0 then (redFn (p := p) b q).2 else 0) Pb +
        ((Risch.AlgC.M3.redDiv3 (p := p) C f D Pb - Risch.AlgC.M3.redDiv3 (p := p) C f E Pb : ℤ) : WithTop ℤ) := by
  have h := Risch.G5.K.red_principalσ3_core (Risch.K0.G5C.Rp p) Risch.K0.G5C.realizes_alg C f hf hdeg
    ⟨gw.s, gw.t⟩ (by rw [Risch.K0.G5C.goodRed5K_eq]; exact hp) D E a
    ((Risch.K0.Wrap.PrincipalRel_iff C D E a).2 hDE) b q hq hz Pb
    (by erw [Risch.K0.G5C.redPolyσ_eq (p := p)]; exact hPb)
  erw [Risch.K0.G5C.redPolyσ_eq (p := p), Risch.AlgC.M3.redFnσ_eq (p := p), Risch.AlgC.M3.redDivσ3_eq (p := p),
    Risch.AlgC.M3.redDivσ3_eq (p := p)] at h
  exact h
end Risch.G5
end

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
variable (C : Curve) [Fact (Irreducible C.toPolyK)]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-linEqK_redDiv (`linEqK_redDiv`; source: D-S3e as linear equivalence).** Generated K1 text (ADR 0060 part 2). -/
theorem linEqK_redDiv3 (f : PQ) (hf : superF C = some f) (hdeg : 1 ≤ f.natDegree) (gw : GoodW)
    (hp5 : goodRed5 p C.n f gw = true) (D E : Divisor C) (a : FF C) (hDE : PrincipalRel C D E a) :
    Risch.AlgC.M3.LinEqK3 C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (Risch.AlgC.M3.redDiv3 (p := p) C f D)
      (Risch.AlgC.M3.redDiv3 (p := p) C f E) := by
  have h := Risch.G5.K.linEqK_redDivσ3_core (Risch.K0.G5C.Rp p) Risch.K0.G5C.realizes_alg C f hf hdeg
    ⟨gw.s, gw.t⟩ (by rw [Risch.K0.G5C.goodRed5K_eq]; exact hp5) D E a
    ((Risch.K0.Wrap.PrincipalRel_iff C D E a).2 hDE)
  erw [Risch.K0.G5C.redPolyσ_eq (p := p), Risch.AlgC.M3.redDivσ3_eq (p := p),
    Risch.AlgC.M3.redDivσ3_eq (p := p)] at h
  exact h
end Risch.G5
end
