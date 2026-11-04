import Risch.Monomial.ResidueCriterion

/-!
# Rothstein–Trager over a supplied index set (ADR 0005 P10c, M-3 (a))

`rothsteinTrager_sum`: the polynomiality half of `rothsteinTrager_monomial`, for any finite index
set covering the poles' residues (the same valuation proof). Used to show that the run's remainder
is a polynomial in the model, with the index set the roots of the run's `Rq`.
-/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [DecidableEq k] [Differential k] [CharZero k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)

open IsDedekindDomain WithZero

/-- **Rothstein–Trager over any covering index set** (a variant of `rothsteinTrager_monomial` with
the same proof): if every irreducible factor `q` of `d` divides `a − c·Dd` for some `c ∈ S`, then
`a/d − Σ_{c ∈ S} c·DU_c/U_c ∈ k[t]` with `U_c = gcd(d, a − c·Dd)`. No constant field hypothesis:
the index set is supplied (P10c, M-3 (a)). -/
theorem rothsteinTrager_sum (η : k[X]) {a d : k[X]}
    (hd : IsNormalPoly η d) (S : Finset k)
    (hS : ∀ q : k[X], Irreducible q → q ∣ d → ∃ c ∈ S, q ∣ a - C c * (𝒟 η) d) :
    ι a / ι d - ∑ c ∈ S, RatFunc.C c *
        (monomialDerivation (ι η) (ι (EuclideanDomain.gcd d (a - C c * (𝒟 η) d))) /
          ι (EuclideanDomain.gcd d (a - C c * (𝒟 η) d))) ∈
      (algebraMap k[X] (RatFunc k)).range := by
  classical
  have hd0 : d ≠ 0 := hd.ne_zero
  have hsq := squarefree_of_isNormalPoly hd
  let U : k → k[X] := fun c => EuclideanDomain.gcd d (a - C c * (𝒟 η) d)
  have hU0 : ∀ c, U c ≠ 0 := fun c h0 => hd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hUd : ∀ c, U c ∣ d := fun c => EuclideanDomain.gcd_dvd_left _ _
  show ι a / ι d - ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (U c)) / ι (U c)) ∈
    (algebraMap k[X] (RatFunc k)).range
  set x := ι a / ι d - ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (U c)) / ι (U c))
  refine ⟨x.num, (eq_algebraMap_num_of_valuation_le_one fun q hq => ?_).symm⟩
  have hCle : ∀ c : k, valuationAt hq (RatFunc.C c) ≤ 1 := fun c => by
    rw [← RatFunc.algebraMap_eq_C]; exact valuation_algebraMap_const_le_one hq c
  by_cases hqd : q ∣ d
  · -- a pole of `a/d`: cancelled by the term of the residue `c_q`
    obtain ⟨cq, hcqS, hdvd⟩ := hS q hq hqd
    obtain ⟨w, hw⟩ := hqd
    have hqw : ¬ q ∣ w := fun ⟨y, hy⟩ => hq.not_isUnit (hsq q ⟨y, by rw [hw, hy, mul_assoc]⟩)
    have hqn : ¬ q ∣ (𝒟 η) q :=
      not_dvd_implicitDeriv_of_isNormalPoly hq (hd.of_dvd ⟨w, hw⟩)
    -- `q ∣ U c` exactly when `c = c_q`
    have hqU : ∀ c, q ∣ U c → c = cq := fun c h => by
      by_contra hne
      have h1 : q ∣ a - C c * (𝒟 η) d := h.trans (EuclideanDomain.gcd_dvd_right _ _)
      have h2 : q ∣ C (cq - c) * (𝒟 η) d := by
        have := dvd_sub h1 hdvd
        rw [show a - C c * (𝒟 η) d - (a - C cq * (𝒟 η) d) =
          C (cq - c) * (𝒟 η) d by rw [C_sub]; ring] at this
        exact this
      have hu : IsUnit (C (cq - c)) := isUnit_C.mpr (IsUnit.mk0 _ (sub_ne_zero.mpr (Ne.symm hne)))
      have h3 : q ∣ (𝒟 η) d := (hu.dvd_mul_left).mp h2
      exact hq.not_isUnit (hd.isUnit_of_dvd' ⟨w, hw⟩ h3)
    have hUq : q ∣ U cq := EuclideanDomain.dvd_gcd ⟨w, hw⟩ hdvd
    -- `U c_q = q·w'` with `q ∤ w'`
    obtain ⟨w', hw'⟩ := hUq
    have hqw' : ¬ q ∣ w' := fun ⟨y, hy⟩ => hq.not_isUnit (hsq.squarefree_of_dvd (hUd cq) q
      ⟨y, by rw [hw', hy, mul_assoc]⟩)
    have hνU : valuationAt hq (ι (U cq)) = WithZero.exp (-(1 : ℤ)) := by
      rw [hw', map_mul, map_mul, valuation_algebraMap_self hq,
        (valuation_algebraMap_eq_one_iff hq w').mpr hqw', mul_one]
    have hlog := valuation_logDeriv_sub_le_one hq η (map_ne_zero_iff _
      (IsFractionRing.injective k[X] (RatFunc k)) |>.mpr (hU0 cq)) hνU
    rw [Int.cast_one, one_mul] at hlog
    have hpole := (valuation_sub_logDeriv_le_one_iff hq η a d w hw hqw cq).mpr hdvd
    have hx : x = (ι a / ι d - algebraMap k (RatFunc k) cq *
          (monomialDerivation (ι η) (ι q) / ι q)) -
        RatFunc.C cq * (monomialDerivation (ι η) (ι (U cq)) / ι (U cq) -
          monomialDerivation (ι η) (ι q) / ι q) -
        ∑ c ∈ S.erase cq, RatFunc.C c * (monomialDerivation (ι η) (ι (U c)) / ι (U c)) := by
      simp only [x, ← Finset.add_sum_erase S _ hcqS, RatFunc.algebraMap_eq_C]
      ring
    rw [hx]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le hpole
      ?_)) (Valuation.map_sum_le _ fun c hc => ?_))
    · rw [map_mul]; exact mul_le_one' (hCle _) hlog
    · rw [map_mul]
      refine mul_le_one' (hCle _) (valuation_logDeriv_le_one_of_not_dvd η hq fun h => ?_)
      exact (Finset.mem_erase.mp hc).1 (hqU c h)
  · -- no pole of `a/d`, and no pole of the logarithmic derivatives
    have had : valuationAt hq (ι a / ι d) ≤ 1 := by
      rw [map_div₀, (valuation_algebraMap_eq_one_iff hq d).mpr hqd, div_one]
      exact valuation_algebraMap_le_one hq a
    refine (Valuation.map_sub _ _ _).trans (max_le had (Valuation.map_sum_le _ fun c _ => ?_))
    rw [map_mul]
    exact mul_le_one' (hCle _) (valuation_logDeriv_le_one_of_not_dvd η hq fun h =>
      hqd (h.trans (hUd c)))


/-- **The same with monic gcds**: normalizing each gcd changes its log-derivative by `μ′/μ` with
`μ ∈ k`, a polynomial. -/
theorem rothsteinTrager_sum_normalize (η : k[X]) {a d : k[X]}
    (hd : IsNormalPoly η d) (S : Finset k)
    (hS : ∀ q : k[X], Irreducible q → q ∣ d → ∃ c ∈ S, q ∣ a - C c * (𝒟 η) d) :
    ι a / ι d - ∑ c ∈ S, RatFunc.C c *
        (monomialDerivation (ι η) (ι (normalize (EuclideanDomain.gcd d (a - C c * (𝒟 η) d)))) /
          ι (normalize (EuclideanDomain.gcd d (a - C c * (𝒟 η) d)))) ∈
      (algebraMap k[X] (RatFunc k)).range := by
  have h := rothsteinTrager_sum η hd S hS
  have hd0 : d ≠ 0 := hd.ne_zero
  set U : k → k[X] := fun c => EuclideanDomain.gcd d (a - C c * (𝒟 η) d) with hU
  have hU0 : ∀ c, U c ≠ 0 := fun c h0 => hd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  -- each normalized term differs by a constant of `k`
  have key : ∀ c, monomialDerivation (ι η) (ι (normalize (U c))) / ι (normalize (U c)) =
      monomialDerivation (ι η) (ι (U c)) / ι (U c) +
        algebraMap k (RatFunc k) ((↑(normUnit (U c).leadingCoeff) : k)′ /
          (↑(normUnit (U c).leadingCoeff) : k)) := by
    intro c
    set μ : k := ↑(normUnit (U c).leadingCoeff)
    have hμ : μ ≠ 0 := Units.ne_zero _
    have hn : normalize (U c) = U c * C μ := by rw [normalize_apply, coe_normUnit]
    have hx : ι (U c) ≠ 0 := RatFunc.algebraMap_ne_zero (hU0 c)
    have hy : algebraMap k (RatFunc k) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rw [hn, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, monomialDerivation_algebraMap, map_div₀]
    field_simp
    ring
  have hsum : ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (normalize (U c))) /
      ι (normalize (U c))) = ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (U c)) / ι (U c)) +
      ∑ c ∈ S, ι (C (c * ((↑(normUnit (U c).leadingCoeff) : k)′ /
        (↑(normUnit (U c).leadingCoeff) : k)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [key, mul_add, RatFunc.algebraMap_C, map_mul, ← RatFunc.algebraMap_eq_C]
  show ι a / ι d - ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (normalize (U c))) /
    ι (normalize (U c))) ∈ (algebraMap k[X] (RatFunc k)).range
  rw [hsum, ← sub_sub]
  exact Subring.sub_mem _ h (Subring.sum_mem _ fun c _ => ⟨_, rfl⟩)

end Risch
