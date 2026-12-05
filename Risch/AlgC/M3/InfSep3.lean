import Risch.G5.K.RiemTorsRed
import Risch.G5.K.RedGood2

/-!
# ADR 0060 stage S5a: `Ȳᵍ − lc f̄` is separable at a good prime (the lead's request, §11r)

At a good service prime (`goodRed5K`: `p ≡ 1 mod n`, `lc f` a unit) the reduced infinity polynomial
`Ȳᵍ − lc f̄` (`g = gcd(n, deg f)`) is separable over `𝓀[𝕂]`: `p ∤ g` (as `g ∣ n`) and `lc f̄ ≠ 0`. So its `g`
roots are distinct, and distinct places at infinity (whose points are disjoint sets of roots of `Yᵍ − lc f`)
reduce to distinct points. The prime search guarantees it through `goodRed5K`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

section

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)

local notation "𝕂" => PadicAlgCl R.p

include hR

/-- The reduced leading coefficient of `f` is nonzero at a good prime. -/
lemma redPoly_leadingCoeff_ne_zero {n : ℕ} {f : Poly K} {gw : GoodWK K} (hp5 : goodRed5K R n f gw = true) :
    (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff ≠ 0 := by
  obtain ⟨-, -, -, -, hlc, -⟩ := goodRed5_unpackK R hp5
  have hlc' : pUnitK R ((CPolynomial.toPoly f).coeff (CPolynomial.toPoly f).natDegree) = true := by
    rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  rw [leadingCoeff, natDegree_redPoly_eqσ R hR _ hlc', redPolyσ, Risch.JacK.coeff_redP, toKKσ, coeff_map]
  intro h0
  have h1 := norm_eq_one_of_pUnitσ R hR _ hlc'
  rw [Risch.JacK.rd_eq_zero_iff h1.le, h1] at h0
  exact lt_irrefl _ h0

/-- **`Ȳᵍ − lc f̄` is separable at a good prime** (`g = gcd(n, deg f)`). -/
theorem infR_red_separable {n : ℕ} {f : Poly K} {gw : GoodWK K} (hp5 : goodRed5K R n f gw = true) :
    (X ^ Nat.gcd n f.natDegree - C (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff : 𝓀[𝕂][X]).Separable := by
  obtain ⟨hmod, -, -, -, -, -⟩ := goodRed5_unpackK R hp5
  have hn : ((n : ℕ) : 𝓀[𝕂]) ≠ 0 := natCast_ne_zero_res n hmod
  have hg : ((Nat.gcd n f.natDegree : ℕ) : 𝓀[𝕂]) ≠ 0 := by
    intro h0
    apply hn
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n f.natDegree
    rw [hk, Nat.cast_mul, h0, zero_mul]
  exact separable_X_pow_sub_C _ hg (redPoly_leadingCoeff_ne_zero R hR hp5)

/-- **Distinct roots reduce to distinct points**: roots of `Ȳᵍ − lc f̄` are simple, so two roots of
`Yᵍ − lc f` (through `σ₀`) with the same reduction coincide once their reductions are roots of a separable
polynomial whose roots are the reductions (the injectivity used for `redDivσ3` at `.inr ū`). -/
theorem infR_red_nodup {n : ℕ} {f : Poly K} {gw : GoodWK K} (hp5 : goodRed5K R n f gw = true) :
    (X ^ Nat.gcd n f.natDegree - C (redPolyσ σ₀ (CPolynomial.toPoly f)).leadingCoeff : 𝓀[𝕂][X]).roots.Nodup :=
  nodup_roots (infR_red_separable R hR hp5)

end

end Risch.AlgC.M3
