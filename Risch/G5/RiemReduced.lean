import Risch.G5.RiemPlace
import Risch.G5.RiemTors
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Risch.G5.Base.RiemReduced
import Risch.K0.G5Compat


/-!
# G5c milestone 3 (C1d): E-S2, reduced representatives over `ℚ`

ADR 0038 amendment E, E-S2 `exists_reduced` (signed off 2026-11-19). Hess's construction
(review answer 2): take the largest `r` with `L(D − r·A) ≠ 0` and `z ≠ 0` in it; then
`E = D − r·A + (z)` is maximally reduced along `A`, and `D = E + r·A + (z⁻¹)`.

* `L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0` (`degK_liftDiv_nonneg`): write `z = (Σ bₖ yᵏ)/q`
  (`exists_coords_mul`); on `𝕂`-points `div b − div q` has degree `0` (`sum_ordZ_zero`), and at a
  point over `v` it is `ord_v z ≥ −X(v)` (D-S2 `ordK_bridge`); points over no place contribute `0`
  (`overPl_unique`).
* `q₀·L(X_𝕂) → L(X)` (`exists_mem_LSpace`): `z = (Σ bₖ yᵏ)/q₀`, checked at a point over each place
  (`exists_overPl`, `ordK_bridge`).
* `L(D − r·A) ≠ 0` for `r ≪ 0`: E-S1 over `ℚ ⊆ 𝕂` on the pullback (`liftDiv`), whose degree grows
  with `−r` (`one_le_degK_ptsK`).

Debt 21 S5: `exists_coords_mul`, `ne_zero_of_inR`, `Place.val_div'`, `degK_liftDiv_nonneg` and
`exists_reduced` (E-S2) are proved from their generic versions (`Risch.G5.K`; `exists_reducedK` at
`K = ℚ`, algebraic over `ℚ`). `exists_mem_LSpace` keeps its ℚ proof: its generic version is stated
over `σ.fieldRange[X]`, not `ℚ[X]`.
-/
namespace Risch.G5

open Polynomial Risch.GC CompPoly IsDedekindDomain

section SumZero

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

end SumZero

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

section Coords

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)

include hf gw hgw in
/-- **Every element of `FF C` is `(Σ bₖ yᵏ)/q`.** -/
lemma exists_coords_mul (z : FF C) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∃ b : Fin C.n → ℚ[X], InR C (algebraMap ℚ[X] (FF C) q * z) b :=
  Risch.G5.K.exists_coords_mulK C hf ⟨gw.s, gw.t⟩ hgw z

include hf in
lemma ne_zero_of_inR {z : FF C} {b : Fin C.n → ℚ[X]} (hz : InR C z b) (hb : b ≠ 0) : z ≠ 0 :=
  Risch.G5.K.ne_zero_of_inRK C hf hz hb

lemma Place.val_div' (v : Place C) (x : FF C) {y : FF C} (hy : y ≠ 0) :
    Place.val C v (x / y) = Place.val C v x * (Place.val C v y)⁻¹ := by
  simpa only [Risch.K0.Wrap.placeVal_eq] using Risch.G5.K.Place.val_div'K C v x hy

end Coords

section Bound

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {f : PQ} (hf : superF C = some f)
  (gw : GoodW) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
  (hgcd : Nat.gcd C.n f.natDegree = 1)

include hf gw hgw hgcd in
/-- **`L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0`.** -/
theorem degK_liftDiv_nonneg (X : Divisor C) (z : FF C) (hz : z ∈ LSpace C X) (hz0 : z ≠ 0) :
    0 ≤ degK (liftDiv (p := p) C f X) := by
  rw [← liftDivK_eq]
  exact Risch.G5.K.degK_liftDiv_nonnegσ C hf ⟨gw.s, gw.t⟩ hgw hgcd _ X z
    ((Risch.K0.Wrap.LSpace_eq C X).symm ▸ hz) hz0

include hf gw hgw hgcd in
/-- **`q₀·L(X_𝕂)` gives elements of `L(X)`.** -/
theorem exists_mem_LSpace (X : Divisor C) (q₀ : ℚ[X]) (hq₀ : q₀ ≠ 0) (b : Fin C.n → ℚ[X]) (hb0 : b ≠ 0)
    (hL : b ∈ LKq (K := 𝕂) ℚ C.n (CPolynomial.toPoly f) q₀ (liftDiv (p := p) C f X)) :
    ∃ z : FF C, z ≠ 0 ∧ z ∈ LSpace C X := by
  set w : FF C := ∑ k, algebraMap (RatFunc ℚ) (FF C) (algebraMap ℚ[X] (RatFunc ℚ) (b k)) *
    yF C ^ (k : ℕ)
  have hw : InR C w b := rfl
  have hw0 : w ≠ 0 := ne_zero_of_inR C hf hw hb0
  have hqF0 : algebraMap ℚ[X] (FF C) q₀ ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (FF C)]
    exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).2 hq₀)
  refine ⟨w / algebraMap ℚ[X] (FF C) q₀, div_ne_zero hw0 hqF0, fun v => ?_⟩
  obtain ⟨P, hP⟩ := exists_overPl (p := p) C hf gw hgw v
  have hon := overPl_onCurve C v P hP
  have hLP := hL P hon
  rw [liftDiv_over C hf gw hgw hgcd X v P hP] at hLP
  have e1 := ordK_bridge C f hf gw hgw hgcd v P hP w b hw hw0
  have e2 := ordK_bridge C f hf gw hgw hgcd v P hP _ (polyB C.n q₀) (inR_polyB C q₀) hqF0
  have hc : cstK C.n (q₀.map (algebraMap ℚ 𝕂)) = fun k => toKK (p := p) (polyB C.n q₀ k) := by
    rw [toKK_polyB]; rfl
  have hb' : (fun i => (b i).map (algebraMap ℚ 𝕂)) = fun k => toKK (p := p) (b k) := rfl
  rw [hc, hb', show (CPolynomial.toPoly f).map (algebraMap ℚ 𝕂) = toKK (p := p) (CPolynomial.toPoly f)
    from rfl, e1, e2, ← WithTop.coe_add] at hLP
  have hle := WithTop.coe_le_coe.1 hLP
  have hvw := Place.val_ne_zero' C v hw0
  have hvq := Place.val_ne_zero' C v hqF0
  rw [Place.val_div' C v w hqF0, ← WithZero.log_le_iff_le_exp (mul_ne_zero hvw (inv_ne_zero hvq)),
    WithZero.log_mul hvw (inv_ne_zero hvq), WithZero.log_inv]
  linarith

end Bound

/-- **E-S2 (C1d), reduced representatives exist over `ℚ`.** (Signed off, ADR 0038 amendment E.) -/
theorem exists_reduced (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Place C) (D : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C),
      IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by
  obtain ⟨E, r, a, hE, hP⟩ := Risch.G5.K.exists_reducedK inferInstance C f hf gw.s gw.t hgw hgcd A D
  exact ⟨E, r, a, (Risch.K0.Wrap.IsReducedAlong_iff C A E).1 hE,
    (Risch.K0.Wrap.PrincipalRel_iff C D _ a).1 hP⟩

end Risch.G5
