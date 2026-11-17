import Risch.NumField.Field
import Risch.NumField.Embed

/-!
# ADR 0033, N2: the number-field type `NF P` (Appendix B's `TestsN2.lean` and `TestsNV.lean`)

ADR 0033 (signed off 2026-11-15). The sanity tests (`z² = 2`, inverses, a reducible modulus), the
review's leak tests and `inv_eq_NFinv` (L-3), the gcd-free rational cast (M-3), S2b without `Fact`
(L-1), the non-vacuity examples (S2e; an explicit embedding `z ↦ (1 + i)/√2`, L-4; a differential
field with `X′ = 1`), and the T5 smoke test (`LvlK (NF P)`).
-/


/-! ## N2: sanity tests for the field type (CLAUDE.md "Definitions need human sign-off") -/

namespace Risch.NumField.T33N2
open Risch.GC Risch.NumField CompPoly

def m2 : PQ := ofList [-2, 0, 1]
def m8 : PQ := ofList [1, 0, 0, 0, 1]
def m1 : PQ := ofList [-1, 0, 1]          -- reducible: (z − 1)(z + 1)
def mn : PQ := ofList [4, 0, 32, 0, 4, 0, 0, 0, 1]  -- √(1 + √2) + i, degree 8
abbrev P2 := nfParams m2 (by decide +kernel)
abbrev P8 := nfParams m8 (by decide +kernel)
abbrev P1 := nfParams m1 (by decide +kernel)
abbrev Pn := nfParams mn (by decide +kernel)

-- `z² = 2`, and `z` is neither 0, 1 nor rational
#guard (NF.gen : NF P2) * NF.gen == 2
#guard (NF.gen : NF P2) != 0 && (NF.gen : NF P2) != 1
#guard (List.range 5).all fun k => (NF.gen : NF P2) != (k : NF P2)
#guard (NF.gen : NF P2).coord ⟨1, by decide +kernel⟩ == 1 && (NF.gen : NF P2).coord ⟨0, by decide +kernel⟩ == 0
-- the computed inverse: (1 + √2)⁻¹ = √2 − 1, and 0⁻¹ = 0
#guard NF.inv (1 + NF.gen : NF P2) == NF.gen - 1
#guard NF.inv (0 : NF P2) == 0
-- ζ₈: ζ⁴ = −1, ζ⁻¹ = −ζ³, (ζ + ζ⁷)² = 2
#guard (NF.gen : NF P8) ^ 4 == -1
#guard NF.inv (NF.gen : NF P8) == -(NF.gen ^ 3)
#guard ((NF.gen : NF P8) + NF.gen ^ 7) ^ 2 == 2
#guard checkInv (NF.gen : NF P8) (-(NF.gen ^ 3)) && !checkInv (NF.gen : NF P8) NF.gen
-- honest: 1⁻¹ = 1 and (−1)⁻¹ = −1; forged: an additive "inverse" (x + y = 1) and y = x
#guard checkInv (1 : NF P8) 1 && checkInv (-1 : NF P8) (-1)
#guard !checkInv (NF.gen : NF P8) (1 - NF.gen) && !checkInv (NF.gen : NF P8) 0
-- degree 8: a non-trivial element and its inverse
#guard let a : NF Pn := NF.gen ^ 3 + 2 * NF.gen - 1; a * NF.inv a == 1
#guard let a : NF Pn := NF.gen ^ 7 - 3 * NF.gen ^ 2 + 5; a * NF.inv a == 1
-- reducible modulus: a zero divisor has no inverse (inv returns 0), so `Field` needs the `Fact`
#guard ((NF.gen : NF P1) - 1) * (NF.gen + 1) == 0
#guard NF.inv ((NF.gen : NF P1) - 1) == 0
#guard NF.inv ((NF.gen : NF P1) + 2) * (NF.gen + 2) == 1

-- the `Field` instance from a certificate (S2a), and its `⁻¹` = `NF.inv`
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
#guard checkIrrZ m8 c8
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)
#guard (NF.gen : NF P8)⁻¹ == -(NF.gen ^ 3)
#guard ((NF.gen : NF P8) + 1) / (NF.gen + 1) == 1
#guard ConstCoords.dim (NF P8) == 4
#guard ConstCoords.coords (NF.gen : NF P8) ⟨1, by decide +kernel⟩ == 1

end Risch.NumField.T33N2

/-! ## v2 (review L-3, M-3, L-1): leak tests, the gcd-free rational cast, S2b without `Fact` -/

namespace Risch.NumField.T33N2v2
open Risch.GC Risch.NumField CompPoly CompPoly.Extension

def m8 : PQ := ofList [1, 0, 0, 0, 1]
def m2 : PQ := ofList [-2, 0, 1]
def m1 : PQ := ofList [-1, 0, 1]
def mn : PQ := ofList [4, 0, 32, 0, 4, 0, 0, 0, 1]
abbrev P8 := nfParams m8 (by decide +kernel)
abbrev P2 := nfParams m2 (by decide +kernel)
abbrev P1 := nfParams m1 (by decide +kernel)
abbrev Pn := nfParams mn (by decide +kernel)
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
def c2 : ZCert := ⟨1, [⟨3, [[1, 0, 1]], [[([0, 2], [1])]]⟩], 0, []⟩
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 _ c2 (by decide +kernel)

-- the leak's demonstration on `Ext` itself (q = 0: Fermat gives x⁻¹ = x⁰ = 1)
#guard ((Ext.gen : Ext P8)⁻¹ == 1) && ((2 : Ext P2)⁻¹ == 1)
example : ((Ext.gen : Ext P8) * (Ext.gen : Ext P8)⁻¹ == 1) = false := by decide +kernel
-- every `⁻¹` and `/` on `NF` is `NF.inv` (L-3), through the field's paths too
example (x : NF P8) : x⁻¹ = NF.inv x := inv_eq_NFinv x
example (x : NF P8) : (Field.toDivisionRing (K := NF P8)).toInv.inv x = NF.inv x := rfl
example (x y : NF P8) : x / y = x * NF.inv y := rfl
-- leak tests (each fails under `Ext`'s inverse)
#guard (NF.gen : NF P8) * (NF.gen : NF P8)⁻¹ == 1 && (NF.gen : NF P8)⁻¹ != 1
#guard (2 : NF P2) * (2 : NF P2)⁻¹ == 1 && (2 : NF P2)⁻¹ != 1
#guard ((1 + NF.gen : NF P2))⁻¹ * (1 + NF.gen) == 1
#guard ((3 : NF P2) - NF.gen)⁻¹ * (3 - NF.gen) == 1
#guard (NF.gen : NF P2) ^ (-1 : ℤ) * NF.gen == 1
#guard ((1 : NF P2) / 2) * 2 == 1
example : ((2 : NF P2) * (2 : NF P2)⁻¹ == 1) = true := by decide +kernel
example : ((NF.gen : NF P8) * (NF.gen : NF P8)⁻¹ == 1) = true := by decide +kernel
-- the rational cast and action are coordinatewise (M-3): no `NF.inv` in their unfolding
example (q : ℚ) : (q : NF P8) = NF.ofRat q := rfl
example (q : ℚ) (x : NF P8) : q • x = NF.qsmul q x := rfl
#guard (((1/3 : ℚ) : NF P2)) * 3 == 1
#guard ((2/3 : ℚ) • (NF.gen : NF P2)) * 3 == 2 * NF.gen
example : ((((1/3 : ℚ) : NF P8)) * 3 == 1) = true := by decide +kernel
-- S2b without `Fact` (L-1): on the reducible z² − 1, `z + 2` is a unit and its checked inverse is `⁻¹`
#guard checkInv ((NF.gen : NF P1) + 2) (NF.inv ((NF.gen : NF P1) + 2))
example : NF.inv ((NF.gen : NF P1) + 2) = ((NF.gen : NF P1) + 2)⁻¹ :=
  eq_inv_of_checkInv (by decide +kernel)

end Risch.NumField.T33N2v2


/-! ## Non-vacuity of the meanings that quantify over realizations (lead, 2026-11-15)

* S2c ("every embedding `σ : NF P →+* ℂ` sends `z` to a root") and S2d quantify over embeddings:
  S2e says there are exactly `d ≥ 2` of them, so neither is vacuous. Instance: `ℚ(ζ₈)`, 4 embeddings.
* S2f ("in every differential field `L` of characteristic 0, `φ(a)′ = 0`") quantifies over `L`
  and `φ`: below, `L = (NF P8)(X)` with `X′ = 1` (the project's scoped `RatFunc` derivation over
  the zero derivation on `NF P8`, a test-local instance), where the derivation is not zero.
* N3's new acceptance is non-vacuous: `TestsN3.lean`'s path test (a fibre `main` refuses). -/

namespace Risch.NumField.TNV
open Risch.GC Risch.NumField CompPoly
open scoped Differential Risch

def m8 : PQ := ofList [1, 0, 0, 0, 1]
abbrev P8 := nfParams m8 (by decide +kernel)
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)

/-- S2c/S2d are not vacuous: `NF P8` has 4 embeddings into `ℂ`. -/
example : Nat.card (NF P8 →+* ℂ) = 4 := by
  rw [card_emb]; decide +kernel
example : Nonempty (NF P8 →+* ℂ) := by
  have h : Nat.card (NF P8 →+* ℂ) = 4 := by rw [card_emb]; decide +kernel
  exact Nat.card_pos_iff.mp (by omega) |>.1

/-! v2 (review L-4): one explicit embedding `z ↦ (1 + i)/√2`, independent of S2e. -/

section emb
open Polynomial CompPoly.Extension

lemma d8 : P8.d = 4 := by decide +kernel
lemma lc8 : P8.lowerCoeffNat 0 = 1 ∧ P8.lowerCoeffNat 1 = 0 ∧ P8.lowerCoeffNat 2 = 0 ∧
    P8.lowerCoeffNat 3 = 0 := by decide +kernel
lemma poly8 : P8.poly = X ^ 4 + 1 := by
  rw [ExtensionParams.poly]
  have h : ∀ i : Fin P8.d, P8.lowerCoeff i = P8.lowerCoeffNat i := fun i => by
    simp [ExtensionParams.lowerCoeffNat, ExtensionParams.lowerCoeff, i.2]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P8.lowerCoeffNat i) * X ^ i), d8]
  simp [Finset.sum_range_succ, lc8.1, lc8.2.1, lc8.2.2.1, lc8.2.2.2]
noncomputable def ζ8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
lemma ζ8_sq : ζ8 ^ 2 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  rw [ζ8, div_pow, h2]; ring_nf; rw [Complex.I_sq]; ring
lemma ζ8_root : (P8.poly).eval₂ (algebraMap ℚ ℂ) ζ8 = 0 := by
  rw [poly8]; simp [eval₂_add, eval₂_X_pow]
  rw [show ζ8 ^ 4 = (ζ8 ^ 2) ^ 2 by ring, ζ8_sq, Complex.I_sq]; ring
/-- An explicit embedding `NF P8 →+* ℂ`, `z ↦ (1 + i)/√2` (independent of S2e). -/
noncomputable def σ8 : NF P8 →+* ℂ :=
  (AdjoinRoot.lift (algebraMap ℚ ℂ) ζ8 ζ8_root).comp (NF.equivAdjoinRoot P8).toRingHom
/-- v2 (review L-4): an embedding constructed directly, not derived from S2e. -/
example : Nonempty (NF P8 →+* ℂ) := ⟨σ8⟩

end emb

/-- S2f is not vacuous: a differential field over `NF P8` whose derivation is not zero. -/
local instance : Differential (NF P8) := ⟨0⟩
local instance : Fact (∀ c : NF P8, c′ = 0) := ⟨fun _ => rfl⟩

example : (RatFunc.X : RatFunc (NF P8))′ = 1 := Risch.deriv_X
example : (RatFunc.X : RatFunc (NF P8))′ ≠ 0 := by rw [Risch.deriv_X]; exact one_ne_zero
example : (algebraMap (NF P8) (RatFunc (NF P8)) NF.gen)′ = 0 :=
  deriv_algebraMap_eq_zero (algebraMap (NF P8) (RatFunc (NF P8))) NF.gen

end Risch.NumField.TNV

/-! ## T5 (stop trigger): `NF P` as `LvlK`'s constant field — a smoke test

`LvlK (NF P8)` elaborates with `NF P8`'s `Field`, `DecidableEq` and `CharZero`, and the base tower's
derivation behaves as ADR 0012's tests require over `ℚ(i)`: `x′ = 1`, constants have derivative 0,
`(x·ζ)′ = ζ`, and `x′ ≠ 0` (non-vacuity of the derivation). -/

namespace Risch.NumField.T5
open Risch.GC Risch.NumField CompPoly

def m8 : PQ := ofList [1, 0, 0, 0, 1]
abbrev P8 := nfParams m8 (by decide +kernel)
def c8 : ZCert := ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩
instance : Fact (Irreducible P8.poly) := fact_irreducible_of_checkIrrZ m8 _ c8 (by decide +kernel)

def ζ : NF P8 := NF.gen
#guard (TowerK.base : TowerK (NF P8) 0).D (LvlK.x 0) == 1
#guard (TowerK.base : TowerK (NF P8) 0).D (LvlK.const ζ) == 0
#guard (TowerK.base : TowerK (NF P8) 0).D (LvlK.x 0 * LvlK.const ζ) == LvlK.const ζ
#guard (TowerK.base : TowerK (NF P8) 0).D (LvlK.x 0) != 0
#guard (LvlK.const ζ : LvlK (NF P8) 0) ^ 4 == -1

end Risch.NumField.T5
