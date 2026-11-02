import Risch.Rde.NormalDenom

/-!
# The special part, primitive case (Bronstein §6.2)

ADR 0005, P8; signed off 2026-11-02 (review 2 of P8, L-1). When every special polynomial is a
constant (`t` primitive with no new constants), `k⟨t⟩ = k[t]`:

* `special_prim`: for `b, c` with reduced denominator `1`, `a·Dq + b·q = c` has a solution in
  `k⟨t⟩` iff it has one in `k[t]`. The polynomial `b, c` are the numerators, computed by exact
  division by a constant (rule 9c; the executable twin rejects any other denominator).
* `normalDenom_next_prim_denom`: in that case the normal-denominator stage's `b, c` do have
  denominator `1`, so the `reject` is unreachable for honest inputs.
-/

namespace Risch.Rde

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

omit [CharZero k] [Differential k] in
theorem eq_algebraMap_num_of_denom_eq_one {x : RatFunc k} (hx : x.denom = 1) : x = φ x.num := by
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [hx, map_one, div_one]

omit [CharZero k] [Differential k] in
theorem denom_algebraMap_eq_one (P : k[X]) : (φ P).denom = 1 := RatFunc.denom_algebraMap P

omit [CharZero k] in
/-- With only constant special polynomials, a special denominator is `1`. -/
theorem denom_eq_one_of_special {η : k[X]} (hsp : ∀ p : k[X], IsSpecialPoly η p → p ≠ 0 →
    p.natDegree = 0) {q : RatFunc k} (hq : HasSpecialDenom η q) : q.denom = 1 :=
  eq_one_of_monic_natDegree_zero (RatFunc.monic_denom q) (hsp _ hq (RatFunc.denom_ne_zero q))

omit [CharZero k] in
/-- **The special part, primitive case**: `k⟨t⟩ = k[t]`, with the polynomial `b, c` computed as
numerators of denominator-`1` fractions. -/
theorem special_prim (η a : k[X]) (b c : RatFunc k) (hsp : ∀ p : k[X], IsSpecialPoly η p →
    p ≠ 0 → p.natDegree = 0) (hb : b.denom = 1) (hc : c.denom = 1) :
    RdeSolvableSpecial η a b c ↔ ∃ n : ℤ, PolyRdeSolvable η a b.num c.num n := by
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have hb' := eq_algebraMap_num_of_denom_eq_one hb
  have hc' := eq_algebraMap_num_of_denom_eq_one hc
  constructor
  · rintro ⟨q, hq, hqe⟩
    have hq' := eq_algebraMap_num_of_denom_eq_one (denom_eq_one_of_special hsp hq)
    refine ⟨q.num.natDegree, q.num, Or.inr le_rfl, inj ?_⟩
    rw [hq', hb', hc', monomialDerivation_algebraMap_eq_implicitDeriv] at hqe
    simpa only [map_add, map_mul] using hqe
  · rintro ⟨n, q, -, hqe⟩
    refine ⟨φ q, by rw [HasSpecialDenom, denom_algebraMap_eq_one]; exact one_dvd _, ?_⟩
    rw [hb', hc', monomialDerivation_algebraMap_eq_implicitDeriv, ← hqe]
    simp only [map_add, map_mul]

omit [CharZero k] in
/-- **The glue (review 2, L-1)**: in the primitive case the normal-denominator stage's `b, c`
have denominator `1`. -/
theorem normalDenom_next_prim_denom (η : k[X]) (f g : RatFunc k)
    (hsp : ∀ p : k[X], IsSpecialPoly η p → p ≠ 0 → p.natDegree = 0)
    (e : NormalDenomEv k) (he : e.Check η f g) (hdiv : e.se.dn ∣ e.sd.dn * e.h ^ 2) :
    (φ (e.sd.dn * e.h) * f - φ (e.sd.dn * (𝒟 η) e.h)).denom = 1 ∧
      (φ (e.sd.dn * e.h ^ 2) * g).denom = 1 := by
  obtain ⟨hsd, hse, -, -, -, -⟩ := he
  have hfd0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd0 : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  -- the special parts are nonzero constants
  have hconst : ∀ {sp : SplitEv k} {d : k[X]}, sp.Check η d → d ≠ 0 →
      ∃ u : k, u ≠ 0 ∧ sp.ds = C u := by
    intro sp d hsp' hd0
    have hds0 : sp.ds ≠ 0 := by rintro h0; rw [hsp'.1, h0, zero_mul] at hd0; exact hd0 rfl
    have h0 := hsp _ (SplitEv.sound hsp').2 hds0
    refine ⟨sp.ds.coeff 0, ?_, eq_C_of_natDegree_eq_zero h0⟩
    intro hz; apply hds0; rw [eq_C_of_natDegree_eq_zero h0, hz, C_0]
  obtain ⟨u, hu, hus⟩ := hconst hsd hfd0
  obtain ⟨u', hu', hus'⟩ := hconst hse hgd0
  have hdn0 : e.sd.dn ≠ 0 := by rintro h0; rw [hsd.1, h0, mul_zero] at hfd0; exact hfd0 rfl
  have hen0 : e.se.dn ≠ 0 := by rintro h0; rw [hse.1, h0, mul_zero] at hgd0; exact hgd0 rfl
  have hdn' : φ e.sd.dn ≠ 0 := RatFunc.algebraMap_ne_zero hdn0
  have hen' : φ e.se.dn ≠ 0 := RatFunc.algebraMap_ne_zero hen0
  have hCu : φ (C u) ≠ 0 := RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hu)
  have hCu' : φ (C u') ≠ 0 := RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hu')
  have hf : f = φ f.num / (φ (C u) * φ e.sd.dn) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [hsd.1, hus, map_mul]
  have hg : g = φ g.num / (φ (C u') * φ e.se.dn) := by
    conv_lhs => rw [← RatFunc.num_div_denom g]
    rw [hse.1, hus', map_mul]
  obtain ⟨w, hw⟩ := hdiv
  constructor
  · have : φ (e.sd.dn * e.h) * f - φ (e.sd.dn * (𝒟 η) e.h) =
        φ (C u⁻¹ * e.h * f.num - e.sd.dn * (𝒟 η) e.h) := by
      conv_lhs => rw [hf]
      simp only [map_mul, map_sub]
      rw [show φ (C u⁻¹) = (φ (C u))⁻¹ by rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_inv₀]]
      field_simp
    rw [this, denom_algebraMap_eq_one]
  · have : φ (e.sd.dn * e.h ^ 2) * g = φ (C u'⁻¹ * w * g.num) := by
      conv_lhs => rw [hw, hg]
      simp only [map_mul]
      rw [show φ (C u'⁻¹) = (φ (C u'))⁻¹ by rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_inv₀]]
      field_simp
    rw [this, denom_algebraMap_eq_one]

end Risch.Rde
