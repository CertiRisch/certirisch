import Risch.Monomial.HermiteReduce
import Risch.Monomial.LogPart
import Risch.Rational.RothsteinTrager

/-!
# The residue criterion and Rothstein–Trager in `k(t)` (ADR 0005, P5)

For a differential field `k` and the monomial derivation `Dt = η` of `k(t)`:

* **S24** (signed off 2026-11-01): `monoRTResultant η a d = res_t(d, a − z·Dd) ∈ k[z]`
  (Bronstein Thm 5.6.1, p.149) and `MonicConstCoeffs r` (the monic part of `r` has
  constant coefficients; Bronstein's `rₙ ∈ k`, pp.149, 151).
* `monoRTResultant_ne_zero`: `r ≠ 0` when `a` and `d` are coprime (so `MonicConstCoeffs r`
  is never the trivial `MonicConstCoeffs 0`).
-/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- The polynomial `a − z·Dd` in `k[z][t]` (the inner `k[X]` is `k[z]`). -/
noncomputable def rtPoly (η a d : k[X]) : k[X][X] := a.map C - C X * ((𝒟 η) d).map C

/-- **S24.** `r(z) = res_t(d, a − z·Dd)` in `k[z]`, with `D` the monomial derivation
`Dt = η` (Bronstein Thm 5.6.1, p.149). Sizes: `deg d` and the `t`-degree of `a − z·Dd`. -/
noncomputable def monoRTResultant (η a d : k[X]) : k[X] :=
  resultant (d.map C) (a.map C - C X * ((𝒟 η) d).map C) d.natDegree
    (a.map C - C X * ((𝒟 η) d).map C).natDegree

/-- **S24.** `r` has a monic multiple with constant coefficients. -/
def MonicConstCoeffs (r : k[X]) : Prop := ∀ i, (r.coeff i / r.leadingCoeff)′ = 0

/-- `MonicConstCoeffs 0` holds trivially; `monoRTResultant_ne_zero` excludes this case. -/
theorem monicConstCoeffs_zero : MonicConstCoeffs (0 : k[X]) := fun i => by simp

/-- Evaluating `r` at `z₀` gives `res_t(d, a − z₀·Dd)` (at the same sizes). -/
theorem eval_monoRTResultant (η a d : k[X]) (z₀ : k) :
    (monoRTResultant η a d).eval z₀ =
      resultant d (a - C z₀ * (𝒟 η) d) d.natDegree (rtPoly η a d).natDegree := by
  have hid : (evalRingHom z₀).comp (C : k →+* k[X]) = RingHom.id k := by
    ext; simp
  rw [monoRTResultant, ← coe_evalRingHom, ← resultant_map_map, Polynomial.map_map, hid,
    Polynomial.map_id, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, hid,
    Polynomial.map_id, Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_C,
    coe_evalRingHom, eval_X, rtPoly]

/-- The `t`-degree of `a − z·Dd` is at least that of `a`. -/
theorem natDegree_le_natDegree_rtPoly (η a d : k[X]) : a.natDegree ≤ (rtPoly η a d).natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  refine le_natDegree_of_ne_zero fun h0 => ?_
  have := congrArg (eval 0) h0
  simp only [rtPoly, coeff_sub, coeff_map, coeff_C_mul, eval_sub, eval_C, eval_mul, eval_X,
    zero_mul, sub_zero, eval_zero] at this
  exact ha (leadingCoeff_eq_zero.mp this)

/-- **`r ≠ 0`** when `a` and `d` are coprime (ADR 0005, P5 sign-off condition): at `z = 0`,
`r(0) = res(d, a)` up to a power of `lc d`. -/
theorem monoRTResultant_ne_zero (η : k[X]) {a d : k[X]} (hcop : IsCoprime a d) :
    monoRTResultant η a d ≠ 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    have ha : IsUnit a := isCoprime_zero_right.mp hcop
    have hna : a.natDegree = 0 := natDegree_eq_zero_of_isUnit ha
    have hnm : (a.map (C : k →+* k[X])).natDegree = 0 := by rw [natDegree_map]; exact hna
    simp [monoRTResultant, hnm]
  intro h0
  have h := congrArg (eval 0) h0
  rw [eval_monoRTResultant, eval_zero, C_0, zero_mul, sub_zero] at h
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_le_natDegree_rtPoly η a d)
  rw [hj, resultant_add_right_deg (f := d) (g := a) (m := d.natDegree) (n := a.natDegree) j
    (le_refl _), coeff_natDegree] at h
  rcases mul_eq_zero.mp h with h | h
  · exact leadingCoeff_ne_zero.mpr hd0 (pow_eq_zero_iff'.mp h).1
  · exact resultant_ne_zero d a hcop.symm h

/-! ## The product formula over a splitting field of `d` -/

section Product

variable {K' : Type*} [Field K'] [Algebra k K']

/-- **Product formula.** If `d` splits over `K'`, then over `K'[z]`
`r = lc(d)ᴺ · ∏_{d(β) = 0} (a(β) − z·Dd(β))`, `N` the `t`-size of `a − z·Dd`. -/
theorem map_monoRTResultant (η a d : k[X]) (hs : (d.map (algebraMap k K')).Splits) :
    (monoRTResultant η a d).map (algebraMap k K') =
      C (algebraMap k K' d.leadingCoeff ^ (rtPoly η a d).natDegree) *
        ((d.map (algebraMap k K')).roots.map fun β =>
          C (aeval β a) - X * C (aeval β ((𝒟 η) d))).prod := by
  set φ : k[X] →+* K'[X] := mapRingHom (algebraMap k K')
  set dK := d.map (algebraMap k K')
  have hinj : Function.Injective (algebraMap k K') := (algebraMap k K').injective
  have hf : (d.map C).map φ = dK.map (C : K' →+* K'[X]) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext c : 1
    simp [φ]
  have hdeg : (d.map (C : k →+* k[X])).natDegree = d.natDegree := natDegree_map _
  have hdegK : (dK.map (C : K' →+* K'[X])).natDegree = d.natDegree := by
    rw [natDegree_map, natDegree_map_eq_of_injective hinj]
  have hsplit : (dK.map (C : K' →+* K'[X])).Splits := hs.map _
  have hres := resultant_eq_prod_eval (dK.map (C : K' →+* K'[X])) ((rtPoly η a d).map φ)
    (rtPoly η a d).natDegree (natDegree_map_le) hsplit
  rw [hdegK] at hres
  have hlc : (dK.map (C : K' →+* K'[X])).leadingCoeff = C (algebraMap k K' d.leadingCoeff) := by
    rw [leadingCoeff_map_of_injective (C_injective), leadingCoeff_map_of_injective hinj]
  have hroots : (dK.map (C : K' →+* K'[X])).roots = dK.roots.map C := hs.roots_map _
  change φ (resultant (d.map C) (rtPoly η a d) d.natDegree (rtPoly η a d).natDegree) = _
  rw [← resultant_map_map, hf, hres, hlc, hroots, Multiset.map_map, ← C_pow]
  congr 2
  refine Multiset.map_congr rfl fun β _ => ?_
  simp only [Function.comp_apply, rtPoly, φ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_map, eval_sub, eval_mul, eval_map, coe_mapRingHom, map_C, map_X]
  have hc : (mapRingHom (algebraMap k K')).comp (C : k →+* k[X]) =
      (C : K' →+* K'[X]).comp (algebraMap k K') := by
    ext c : 1; simp
  rw [hc, ← hom_eval₂, ← hom_eval₂, eval_C, ← aeval_def, ← aeval_def]

end Product

end Risch
