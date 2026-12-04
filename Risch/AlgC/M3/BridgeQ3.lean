import Risch.AlgC.M3.BridgeTexts3
import Risch.K0.G5Compat

/-!
# ADR 0060 stage S4: the K1 texts of the bridge over `ℚ`

`overPlσ3_iff`: the model's `OverPlσ3` at `K = ℚ` (through `embσ (algebraMap ℚ ℚ_[p])`) is `OverPl3`.
The texts `ordK_bridge3`, `overPl_unique3` follow from their `σ` forms, as D-S2's do.
-/

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.G5 Risch.GC

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `aeval` over `ℚ` does not depend on the `ℚ`-algebra structure. -/
lemma aeval_inst (A : Type) [Ring A] (i₁ i₂ : Algebra ℚ A) (z : A) (P : ℚ[X]) :
    @Polynomial.aeval ℚ A _ _ i₁ z P = @Polynomial.aeval ℚ A _ _ i₂ z P := by
  show @Polynomial.eval₂ ℚ A _ _ (@algebraMap ℚ A _ _ i₁) z P = @Polynomial.eval₂ ℚ A _ _ (@algebraMap ℚ A _ _ i₂) z P
  congr 1
  exact Subsingleton.elim _ _

theorem overPlσ3_iff (C : Risch.GC.Curve) [Fact (Irreducible C.toPolyK)] (f : Risch.GC.PQ)
    (v : Risch.GC.Place C) (P : PtK3 𝕂) :
    OverPlσ3 (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) C f v P ↔ OverPl3 (p := p) C f v P := by
  rcases v with v | w <;> rcases P with ⟨ξ, η⟩ | u
  · exact Risch.K0.G5C.overPlσ_iff C f (.inl v) (some (ξ, η))
  · exact Iff.rfl
  · exact Iff.rfl
  · rw [Risch.K0.G5C.embσ_alg]
    have hR : ((infDatumK1 C.n (CPolynomial.toPoly f)).R.map (algebraMap ℚ 𝕂)) =
        (infDatumK1 C.n (toKK (p := p) (CPolynomial.toPoly f))).R := by
      show _ = X ^ Nat.gcd C.n (toKK (p := p) (CPolynomial.toPoly f)).natDegree -
        Polynomial.C (toKK (p := p) (CPolynomial.toPoly f)).leadingCoeff
      rw [show (infDatumK1 C.n (CPolynomial.toPoly f)).R =
        X ^ Nat.gcd C.n (CPolynomial.toPoly f).natDegree - Polynomial.C (CPolynomial.toPoly f).leadingCoeff from rfl,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, toKK,
        natDegree_map_eq_of_injective (algebraMap ℚ 𝕂).injective,
        leadingCoeff_map_of_injective (algebraMap ℚ 𝕂).injective]
    simp only [OverPlσ3, OverPl3, onCurveK3, hR, Polynomial.eval_map, Risch.K0.Wrap.placeVal_eq]
    exact and_congr Iff.rfl (forall_congr' fun P =>
      ⟨fun h h1 => h ((congrArg _ (aeval_inst _ _ _ _ _)).trans_lt h1),
       fun h h1 => h ((congrArg _ (aeval_inst _ _ _ _ _)).trans_lt h1)⟩)

end Risch.AlgC.M3

section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-ordK_bridge (`ordK_bridge`; source: D-S2 [the bridge; v2, review H-1, option [b]]).** Generated K1 text (ADR 0060 part 2). -/
theorem ordK_bridge3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (v : Place C) (P : Risch.AlgC.M3.PtK3 𝕂) (hP : Risch.AlgC.M3.OverPl3 (p := p) C f v P)
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hz0 : z ≠ 0) :
    Risch.AlgC.M3.ordK3 C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      ((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ) := by
  have := Risch.G5.K.ordK_bridgeσ3 C (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) f hf ⟨gw.s, gw.t⟩ hgw v P
    ((Risch.AlgC.M3.overPlσ3_iff C f v P).2 hP) z b hz hz0
  simpa only [Risch.K0.G5C.toKKσ_eq, Risch.K0.Wrap.placeVal_eq] using this
end Risch.G5
end


section
namespace Risch.G5
open Polynomial Risch.GC CompPoly IsDedekindDomain Valued
open Risch.AlgC.M3
variable {p : ℕ} [hp : Fact p.Prime]
set_option quotPrecheck false in
local notation "𝕂" => PadicAlgCl p
/-- **M3-K1-overPl_unique (`overPl_unique`; source: D-S2 [v2, review H-1]).** Generated K1 text (ADR 0060 part 2). -/
theorem overPl_unique3 (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (P : Risch.AlgC.M3.PtK3 𝕂) (hP : Risch.AlgC.M3.onCurveK3 C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P)
    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0)
    (h0 : Risch.AlgC.M3.ordK3 C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P ≠ 0) :
    ∃! v : Place C, Risch.AlgC.M3.OverPl3 (p := p) C f v P := by
  obtain ⟨v, hv, hu⟩ := Risch.G5.K.overPl_uniqueσ3 C (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) f hf
    ⟨gw.s, gw.t⟩ hgw P (by rwa [Risch.K0.G5C.toKKσ_eq]) b hb (by simpa only [Risch.K0.G5C.toKKσ_eq] using h0)
  exact ⟨v, (Risch.AlgC.M3.overPlσ3_iff C f v P).1 hv,
    fun w hw => hu w ((Risch.AlgC.M3.overPlσ3_iff C f w P).2 hw)⟩
end Risch.G5
end

