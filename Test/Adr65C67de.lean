import Risch.GC.C6.C5c.OfQ
import Risch.NumField.ServiceNF
import Risch.GC.R2Decide

/-!
# ADR 0065 C6-7de: probes (checklist items 2–3; signed off with the draft, `672c73f6…`, §25.9)

`Cq : x² + y² + 1 = 0` has **no rational point** (no real point). Over `ℚ(i) = NF (X² + 1)` the point `(0, i)` passes
`checkPtAK` with `Cq`'s ℚ certificate mapped by `ι : ℚ → ℚ(i)` (C6-7de-E2's shape, `K = ℚ`, `K′ = ℚ(i)`), and the
discriminant is nonzero there (E1's first conclusion). Negative controls: a perturbed point, an empty `a`, and a
point off the fibre. `ι = id` maps the curve to itself (T1's `K′ = K` case).
-/

open CompPoly Polynomial Risch.GC Risch.GC.K Risch.GC.C5b.OverK Risch.NumField Risch.GC.R2

namespace C67deProbes

def Pi : CompPoly.Extension.ExtensionParams ℚ := ⟨2, le_rfl, #v[1, 0], 0⟩

lemma poly_Pi : Pi.poly = X ^ 2 - Polynomial.C (-1) := by
  simp only [CompPoly.Extension.ExtensionParams.poly, CompPoly.Extension.ExtensionParams.lowerCoeff, Pi]
  erw [Fin.sum_univ_two]
  simp

instance factPi : Fact (Irreducible Pi.poly) := ⟨by
  rw [poly_Pi]
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  have : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
  rw [hb] at this; norm_num at this⟩

abbrev Ki := NF Pi

/-- `x² + y² + 1 = 0` over ℚ: no rational (indeed no real) point. -/
def Cq : Curve ℚ := ⟨2, [CPolynomial.C 1 + CPolynomial.X ^ 2, 0]⟩

noncomputable def ι : ℚ →+* Ki := Rat.castHom Ki

/-- `checkPtAK` at `x_A = 0`, `a = [1, yA]`, on `Cq`'s certificate mapped to `ℚ(i)`. -/
def ptCq (yA : Ki) : Bool := match absIrrDecide Cq with
  | .accept _ mc _ _ _ => checkPtAK Cq.n (CM.mapMC (Rat.castHom Ki) mc) 0 [1, yA]
  | _ => false

def ptCqList (a : List Ki) : Bool := match absIrrDecide Cq with
  | .accept _ mc _ _ _ => checkPtAK Cq.n (CM.mapMC (Rat.castHom Ki) mc) 0 a
  | _ => false

def discCq (x : Ki) : Bool := match absIrrDecide Cq with
  | .accept _ mc _ _ _ => (discBK Cq.n (CM.mapMC (Rat.castHom Ki) mc)).eval x != 0
  | _ => false

-- probe 1 (honest input): `Cq` is accepted over ℚ
#guard match absIrrDecide Cq with | .accept .. => true | _ => false
-- probe 2 (honest input, E2's shape): the base point `(0, i)` over `ℚ(i)` passes `checkPtAK`
#guard ptCq (NF.gen : Ki)
-- probe 3 (E1's first conclusion at this point): the mapped discriminant is nonzero at `x_A = 0`
#guard discCq 0
-- probe 4 (negative control): a perturbed point `(0, i + 1)` fails
#guard !(ptCq ((NF.gen : Ki) + 1))
-- probe 5 (standing probe, degenerate size): an empty `a` fails
#guard !(ptCqList [])
-- probe 6 (negative control): `(0, 1)`, not on the curve, fails
#guard !(ptCq 1)

/-- probe 7 (T1's `K′ = K` case): the identity embedding maps a curve to itself. -/
example (K : Type) [Field K] [DecidableEq K] (C : Curve K) : CM.mapC (RingHom.id K) C = C := by
  cases C
  simp only [CM.mapC, CM.LM, Curve.mk.injEq, true_and]
  refine List.map_id'' (fun p => ?_) _
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.toPoly_mapRingHom, Polynomial.map_id]

/-- probe 8 (the lead's E2 check): `x·y − 1` is **not** a `Curve`. Every `Curve`'s polynomial is monic in `y`
(`Curve.toPoly = Y^n + Σ lowᵢ(x)·Yⁱ`, `toPoly_monic`), so its `y`-leading coefficient never vanishes at any `x₀`,
whereas `x·y − 1` has `y`-leading coefficient `x`, which vanishes at `x₀ = 0`. So E2 needs no hypothesis on `x₀`. -/
example (C : Curve ℚ) : C.toPoly ≠ Polynomial.C (Polynomial.X : ℚ[X]) * Polynomial.X - 1 := by
  intro h
  have hm := Risch.GC.K.toPoly_monic C
  rw [h, show (1 : ℚ[X][X]) = Polynomial.C 1 from rfl] at hm
  have hd : (Polynomial.C (Polynomial.X : ℚ[X]) * Polynomial.X - Polynomial.C 1 : ℚ[X][X]).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ Polynomial.X_ne_zero]
  have hlc := hm.coeff_natDegree
  rw [hd] at hlc
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, ite_true, Polynomial.coeff_C, one_ne_zero, ite_false,
    sub_zero] at hlc
  have := congrArg Polynomial.natDegree hlc
  rw [Polynomial.natDegree_X, Polynomial.natDegree_one] at this
  exact one_ne_zero this

end C67deProbes
