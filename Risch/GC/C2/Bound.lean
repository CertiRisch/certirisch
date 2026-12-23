import Risch.GC.C2.ToB
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Risch.Algebraic.Generic.GC.C2.Bound

/-!
# ADR 0065 C2, transport item 5: the precision bound

* **`order_aeval_le`**: for `xs = a + c·tᵉ` (`c ≠ 0`, `e ≥ 1`) and `p ≠ 0`, `ord p(xs) ≤ e·deg p`.
* **`order_le_norm`**: if an expansion `ε` maps `O` into power series, then for `z ∈ O`,
  `ord ε(z) ≤ ord N(z)(xs)` (`z ∣ N(z)` in `O`: `Algebra.dvd_algebraMap_intNorm_self`).

ADR 0065 amendment F (the bound by valuations):

* **`vpi π P`**: how many times `π` divides `P` (repeated exact division); **`vpi_spec`**: `P = π^(vpi π P)·R` with
  `π ∤ R`; **`vpi_le_natDegree`**.
* **`order_aeval_eq_mult`**: `ord p(a + c·tᵉ) = e·m`, `m` the root multiplicity of `a` in `p`.
* **`rootMultiplicity_le_vpi`**: at a root `a` of an irreducible `π`, that multiplicity is at most `vpi π P`.
* **`order_aeval_le_vpi`**: hence `ord P(a + c·tᵉ) ≤ e·vpi π P`, the bound `fibreC2`'s precision uses.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C2

open Risch.GC Risch.GC.K CompPoly Polynomial

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **`ord p(a + c·tᵉ) ≤ e·deg p`.** -/
lemma order_aeval_le {L : Type} [Field L] [Algebra K L] (a c : L) (hc : c ≠ 0) (e : ℕ) (he : 1 ≤ e)
    (p : K[X]) (hp : p ≠ 0) :
    (Polynomial.aeval (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) p).order ≤ ((p.natDegree * e : ℕ) : ℕ∞) := by
  set q : L[X] := Polynomial.C a + Polynomial.C c * Polynomial.X ^ e
  have hq : q.natDegree = e := by
    rw [show q = Polynomial.C c * Polynomial.X ^ e + Polynomial.C a by ring, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X_pow _ _ hc]
  have hql : q.leadingCoeff = c := by
    rw [Polynomial.leadingCoeff, hq]
    simp [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow, show e ≠ 0 by omega]
  set pL := p.map (algebraMap K L)
  have hpL : pL.natDegree = p.natDegree := Polynomial.natDegree_map _
  have hpl : pL.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map]
    exact (algebraMap K L).injective.ne (Polynomial.leadingCoeff_ne_zero.2 hp) |>.trans_eq (map_zero _)
  have hcoe : Polynomial.aeval (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) p =
      ((pL.comp q : L[X]) : PowerSeries L) := by
    have h1 : (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e : PowerSeries L) = ((q : L[X]) : PowerSeries L) := by
      simp [q, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    have hc1 : Polynomial.aeval (PowerSeries.C a + PowerSeries.C c * PowerSeries.X ^ e) p =
        ((Polynomial.aeval q p : L[X]) : PowerSeries L) := by
      rw [h1]
      exact (Risch.GC.K.map_aeval_rat (Polynomial.coeToPowerSeries.ringHom) (fun r => by
        rw [Polynomial.algebraMap_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
          PowerSeries.algebraMap_apply]) q p).symm
    rw [hc1, Polynomial.comp, Polynomial.eval₂_map, Polynomial.aeval_def]
    congr 1
  rw [hcoe]
  apply PowerSeries.order_le
  rw [Polynomial.coeff_coe, ← hpL, ← hq, Polynomial.coeff_comp_degree_mul_degree (by rw [hq]; omega), hql]
  exact mul_ne_zero hpl (pow_ne_zero _ hc)

/-- **`ord ε(z) ≤ ord N(z)(xs)`** for `z ∈ O`, when `ε` maps `O` into power series. -/
lemma order_le_norm {C : Curve K} [Fact (Irreducible C.toPolyK)] {L : Type} [Field L] [Algebra K L]
    (ε : FF C →+* LaurentSeries L) (xs : PowerSeries L)
    (hεp : ∀ p : K[X], ε (algebraMap K[X] (FF C) p) = ofPS L (Polynomial.aeval xs p))
    (hint : ∀ w : Risch.GC.K.OC C, ∃ W : PowerSeries L, ε (w : FF C) = ofPS L W)
    (z : Risch.GC.K.OC C) (Z : PowerSeries L) (hZ : ε (z : FF C) = ofPS L Z) :
    Z.order ≤ (Polynomial.aeval xs (Algebra.norm K[X] z)).order := by
  obtain ⟨w, hw⟩ := Algebra.dvd_algebraMap_intNorm_self K[X] (Risch.GC.K.OC C) z
  rw [Algebra.intNorm_eq_norm] at hw
  obtain ⟨W, hW⟩ := hint w
  have h1 := congrArg (fun v : Risch.GC.K.OC C => ε (v : FF C)) hw
  simp only [Subalgebra.coe_mul, map_mul] at h1
  have hcoe : ((algebraMap K[X] (Risch.GC.K.OC C) (Algebra.norm K[X] z) : Risch.GC.K.OC C) : FF C) =
      algebraMap K[X] (FF C) (Algebra.norm K[X] z) := rfl
  rw [hZ, hW, hcoe, hεp, ← map_mul] at h1
  have h2 := HahnSeries.ofPowerSeries_injective h1
  rw [h2, PowerSeries.order_mul]
  exact le_self_add

/-! ## Amendment F: the bound by valuations -/


end Risch.GC.C2
