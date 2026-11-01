import Risch.Monomial.HermiteReduce
import Risch.Monomial.LogPart
import Risch.Rational.RothsteinTrager
import Risch.Monomial.AnyConstants
import Risch.Monomial.Liouville
import Risch.DifferentialAlgebra.MonomialExt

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

/-- For `d = t` and `Dt = c ∈ k`: `r = a₀ − c·z`. -/
theorem monoRTResultant_C_X (a0 c : k) :
    monoRTResultant (C c) (C a0) X = C a0 - C c * X := by
  have e : ((C a0 : k[X]).map C - C X * ((𝒟 (C c)) X).map C : k[X][X]) =
      C (C a0 - C c * X) := by
    rw [Differential.implicitDeriv_X, Polynomial.map_C, Polynomial.map_C, ← C_mul, ← C_sub,
      mul_comm]
  rw [monoRTResultant, e, natDegree_C, resultant_zero_right_deg, natDegree_X, coeff_C_zero, pow_one]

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

/-- A root of `d` is not a root of `Dd` when `d` is normal. -/
theorem aeval_deriv_ne_zero_of_root {η d : k[X]} (hd : IsNormalPoly η d) {β : K'}
    (hβ : β ∈ (d.map (algebraMap k K')).roots) : aeval β ((𝒟 η) d) ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hd
  have hroot : aeval β d = 0 := by
    have := (mem_roots'.mp hβ).2
    rwa [IsRoot, eval_map, ← aeval_def] at this
  intro h0
  have := congrArg (aeval β) huv
  rw [map_add, map_mul, map_mul, hroot, h0, mul_zero, mul_zero, add_zero, map_one] at this
  exact zero_ne_one this

/-- **Constant residues give `MonicConstCoeffs`.** If `d` is normal and splits over `K'`, and
at every root `β` of `d`, `a(β) = c·Dd(β)` for a constant `c ∈ k`, then the monic part of
`r` has constant coefficients (Bronstein p.151: `r` is `∏ (z − cᵦ)` up to a factor in `k`). -/
theorem monicConstCoeffs_of_roots {η a d : k[X]} (hd : IsNormalPoly η d)
    (hs : (d.map (algebraMap k K')).Splits)
    (hc : ∀ β ∈ (d.map (algebraMap k K')).roots, ∃ c : k, c′ = 0 ∧
      aeval β a = algebraMap k K' c * aeval β ((𝒟 η) d)) :
    MonicConstCoeffs (monoRTResultant η a d) := by
  classical
  set roots := (d.map (algebraMap k K')).roots
  have hinj : Function.Injective (algebraMap k K') := (algebraMap k K').injective
  -- choose the constants
  let cf : K' → Constants k := fun β =>
    if h : β ∈ roots then ⟨Classical.choose (hc β h), (Classical.choose_spec (hc β h)).1⟩ else 0
  have hcf : ∀ β ∈ roots, aeval β a = algebraMap k K' (cf β : k) * aeval β ((𝒟 η) d) :=
    fun β hβ => by simp only [cf, hβ, ↓reduceDIte]; exact (Classical.choose_spec (hc β hβ)).2
  -- `Q = ∏ (z − cᵦ)` over the constants
  let QC : (Constants k)[X] := (roots.map fun β => X - C (cf β)).prod
  let Q : k[X] := QC.map (Constants k).subtype
  have hQmon : QC.Monic := monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  have hQ : Q.map (algebraMap k K') = (roots.map fun β => X - C (algebraMap k K' (cf β : k))).prod := by
    simp only [Q, QC, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp
  -- the product formula, rearranged
  set μ : K' := algebraMap k K' d.leadingCoeff ^ (rtPoly η a d).natDegree *
    (roots.map fun β => -aeval β ((𝒟 η) d)).prod
  have hμ : μ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · rw [map_ne_zero_iff _ hinj, leadingCoeff_ne_zero]
      exact hd.ne_zero
    · refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨β, hβ, h⟩ := Multiset.mem_map.mp h0
      exact aeval_deriv_ne_zero_of_root hd hβ (neg_eq_zero.mp h)
  have hmap : (monoRTResultant η a d).map (algebraMap k K') = C μ * Q.map (algebraMap k K') := by
    have hfac : (roots.map fun β => C (aeval β a) - X * C (aeval β ((𝒟 η) d))) =
        roots.map fun β => C (-aeval β ((𝒟 η) d)) * (X - C (algebraMap k K' (cf β : k))) :=
      Multiset.map_congr rfl fun β hβ => by
        rw [hcf β hβ, C_mul, C_neg]; ring
    have hC : (roots.map fun β => (C (-aeval β ((𝒟 η) d)) : K'[X])).prod =
        C ((roots.map fun β => -aeval β ((𝒟 η) d)).prod) := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    rw [map_monoRTResultant η a d hs, hQ, hfac, Multiset.prod_map_mul, hC, ← mul_assoc, ← C_mul]
  have hQmon' : (Q.map (algebraMap k K')).Monic := (hQmon.map _).map _
  have hlc : algebraMap k K' (monoRTResultant η a d).leadingCoeff = μ := by
    rw [← leadingCoeff_map_of_injective hinj, hmap, leadingCoeff_mul, leadingCoeff_C,
      hQmon'.leadingCoeff, mul_one]
  intro i
  have hcoeff : (monoRTResultant η a d).coeff i / (monoRTResultant η a d).leadingCoeff =
      (QC.coeff i : k) := by
    apply hinj
    rw [map_div₀, hlc, ← coeff_map, hmap, coeff_C_mul, mul_div_cancel_left₀ _ hμ, coeff_map]
    simp [Q]
  rw [hcoeff]
  exact (QC.coeff i).2

end Product

/-! ## Constant residues at a normal irreducible, by valuations -/

section Residue

open IsDedekindDomain WithZero

local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

theorem squarefree_of_isNormalPoly {η d : k[X]} (hd : IsNormalPoly η d) : Squarefree d := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  apply hd.isUnit_of_dvd' (dvd_mul_of_dvd_left (dvd_mul_right x x) y)
  rw [implicitDeriv_mul, implicitDeriv_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right x x) _)
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right x _) (dvd_mul_right x _)) _)

variable {p : k[X]} (hp : Irreducible p)

local notation "ν" => valuationAt hp

include hp

/-- **Pole test** (the residue of `a/d` at `p` is `c`): for `d = p·w` with `p ∤ w`,
`a/d − c·Dp/p` has no pole at `p` iff `p ∣ a − c·Dd`. -/
theorem valuation_sub_logDeriv_le_one_iff (η a d w : k[X]) (hdw : d = p * w) (hw : ¬ p ∣ w)
    (c : k) :
    ν (ι a / ι d - algebraMap k (RatFunc k) c * ((Δ η) (ι p) / ι p)) ≤ 1 ↔
      p ∣ a - C c * (𝒟 η) d := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hw0 : w ≠ 0 := fun h => hw (h ▸ dvd_zero p)
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have hP : ι p ≠ 0 := (map_ne_zero_iff _ inj).mpr hp0
  have hW : ι w ≠ 0 := (map_ne_zero_iff _ inj).mpr hw0
  set N := a - C c * (w * (𝒟 η) p)
  have hx : ι a / ι d - algebraMap k (RatFunc k) c * ((Δ η) (ι p) / ι p) = ι N / (ι p * ι w) := by
    rw [hdw, monomialDerivation_ι, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
    simp only [N, map_sub, map_mul]
    field_simp
  have hND : p ∣ a - C c * (𝒟 η) d ↔ p ∣ N := by
    have : a - C c * (𝒟 η) d = N - p * (C c * (𝒟 η) w) := by
      rw [hdw, implicitDeriv_mul]; ring
    rw [this, dvd_sub_left (dvd_mul_right _ _)]
  rw [hx, hND]
  constructor
  · intro h
    by_contra hN
    rw [map_div₀, map_mul, (valuation_algebraMap_eq_one_iff hp N).mpr hN,
      (valuation_algebraMap_eq_one_iff hp w).mpr hw, valuation_algebraMap_self hp, mul_one,
      one_div, ← exp_neg, neg_neg] at h
    exact absurd (exp_le_exp.mp (h.trans (exp_zero (M := ℤ)).ge)) (by norm_num)
  · rintro ⟨M, hM⟩
    rw [hM, map_mul, mul_div_mul_left _ _ hP, map_div₀, (valuation_algebraMap_eq_one_iff hp w).mpr hw,
      div_one]
    exact valuation_algebraMap_le_one hp M

omit [Differential k] in
theorem valuation_algebraMap_const_le_one (c : k) : ν (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
  exact valuation_algebraMap_le_one hp _

/-- **A constant residue from a Liouville form** (Bronstein Lemmas 5.6.1–5.6.2, pp.147–148,
by valuations, with the constants in `k`): if `p₀ + a/d + h = Σ cᵢ·Δuᵢ/uᵢ + Δv` with
constants `cᵢ ∈ k`, `p` normal irreducible dividing the squarefree `d`, and `h` without pole
at `p`, then `p ∣ a − c·Dd` for the constant `c = Σ cᵢ·ν_p(uᵢ)`. -/
theorem exists_const_residue [CharZero k] (η a d p₀ : k[X]) (h v : RatFunc k) {ι' : Type*}
    [Fintype ι'] (c : ι' → k) (hc : ∀ i, (c i)′ = 0) (u : ι' → RatFunc k)
    (hf : ι p₀ + ι a / ι d + h =
      ∑ i, algebraMap k (RatFunc k) (c i) * ((Δ η) (u i) / u i) + (Δ η) v)
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : ν h ≤ 1) :
    ∃ c₀ : k, c₀′ = 0 ∧ p ∣ a - C c₀ * (𝒟 η) d := by
  classical
  obtain ⟨w, hw⟩ := hpd
  have hpw : ¬ p ∣ w := fun ⟨y, hy⟩ =>
    hp.not_isUnit (hsq p ⟨y, by rw [hw, hy, mul_assoc]⟩)
  have hw0 : w ≠ 0 := fun h0 => hpw (h0 ▸ dvd_zero p)
  have e1 : (exp (1 : ℤ) : ℤᵐ⁰) = (exp (-1 : ℤ))⁻¹ := by rw [← exp_neg, neg_neg]
  have h1 : (1 : ℤᵐ⁰) ≤ exp 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by norm_num)
  -- `a/d` has at most a simple pole
  have had : ν (ι a / ι d) ≤ exp 1 := by
    rw [map_div₀, hw, map_mul, map_mul, valuation_algebraMap_self hp,
      (valuation_algebraMap_eq_one_iff hp w).mpr hpw, mul_one, e1, div_eq_mul_inv]
    calc ν (ι a) * (exp (-1 : ℤ))⁻¹ ≤ 1 * (exp (-1 : ℤ))⁻¹ := by
          gcongr; exact valuation_algebraMap_le_one hp a
      _ = _ := one_mul _
  -- the logarithmic sum has at most a simple pole
  have hS : ν (∑ i, algebraMap k (RatFunc k) (c i) * ((Δ η) (u i) / u i)) ≤ exp 1 :=
    Valuation.map_sum_le _ fun i _ => by
      rw [map_mul]
      calc ν (algebraMap k (RatFunc k) (c i)) * ν ((Δ η) (u i) / u i) ≤ 1 * exp 1 := by
            gcongr
            · exact valuation_algebraMap_const_le_one hp _
            · exact valuation_logDeriv_le η hp hn _
        _ = exp 1 := one_mul _
  -- so `v` has no pole at `p`
  have hDv : ν ((Δ η) v) ≤ exp 1 := by
    have : (Δ η) v = ι p₀ + ι a / ι d + h -
        ∑ i, algebraMap k (RatFunc k) (c i) * ((Δ η) (u i) / u i) := by rw [hf]; ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_add _ _ _).trans (max_le ((valuation_algebraMap_le_one hp _).trans h1) had))
      (hh.trans h1))) hS)
  have hv1 : ν ((Δ η) v) ≤ 1 :=
    valuation_deriv_le_one hp η (valuation_le_one_of_deriv_le η hp hn hDv)
  -- the orders of the `uᵢ`
  let e : ι' → ℤ := fun i => if hu : u i = 0 then 0 else (exists_valuation_eq_exp hp hu).choose
  have hterm : ∀ i, ν (algebraMap k (RatFunc k) (c i) *
      ((Δ η) (u i) / u i - (e i : RatFunc k) * ((Δ η) (ι p) / ι p))) ≤ 1 := fun i => by
    rw [map_mul]
    refine mul_le_one' (valuation_algebraMap_const_le_one hp _) ?_
    by_cases hu : u i = 0
    · simp only [e, hu, ↓reduceDIte, Int.cast_zero, zero_mul, sub_zero, div_zero]
      simp
    · simp only [e, hu, ↓reduceDIte]
      exact valuation_logDeriv_sub_le_one hp η hu (exists_valuation_eq_exp hp hu).choose_spec
  refine ⟨∑ i, c i * (e i : k), ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [Derivation.leibniz, hc i, deriv_intCast]; simp
  · rw [← valuation_sub_logDeriv_le_one_iff hp η a d w hw hpw]
    have hid : ι a / ι d - algebraMap k (RatFunc k) (∑ i, c i * (e i : k)) *
        ((Δ η) (ι p) / ι p) =
        (∑ i, algebraMap k (RatFunc k) (c i) *
          ((Δ η) (u i) / u i - (e i : RatFunc k) * ((Δ η) (ι p) / ι p))) + (Δ η) v - ι p₀ - h := by
      rw [map_sum]
      simp only [map_mul, map_intCast, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [show ∑ i, algebraMap k (RatFunc k) (c i) * ((Δ η) (u i) / u i) =
        ι p₀ + ι a / ι d + h - (Δ η) v by rw [hf]; ring]
      simp only [mul_assoc]
      ring
    rw [hid]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le
      ((Valuation.map_add _ _ _).trans (max_le (Valuation.map_sum_le _ fun i _ => hterm i) hv1))
      (valuation_algebraMap_le_one hp _))) hh)

end Residue

/-! ## The residue criterion with algebraically closed constants -/

section Criterion

variable [CharZero k]

/-- With no new constants, the constants of `k(t)` are those of `k`; so they are algebraically
closed when those of `k` are. -/
theorem constantsAlgClosed_monomialExt (η : k[X]) (hnc : ModelNoNewConstants η)
    (hC : ConstantsAlgClosed k) : ConstantsAlgClosed (MonomialExt k η) := by
  have hmem : ∀ c : Constants k, algebraMap k (MonomialExt k η) (c : k) ∈ Constants (MonomialExt k η) :=
    fun c => by
      rw [mem_constants_iff, deriv_algebraMap, show (c : k)′ = 0 from c.2, map_zero]
  let φ : Constants k →+* Constants (MonomialExt k η) :=
    { toFun := fun c => ⟨_, hmem c⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy => Subtype.ext ((algebraMap k (MonomialExt k η)).injective
      (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨c, hc⟩ := hnc y.1 y.2
    refine ⟨⟨c, ?_⟩, Subtype.ext (show algebraMap k (MonomialExt k η) c = y.1 from hc)⟩
    have h2 : (algebraMap k (MonomialExt k η) c)′ = 0 := by
      have e : algebraMap k (MonomialExt k η) c = y.1 := hc
      rw [e]; exact y.2
    rw [deriv_algebraMap] at h2
    exact (algebraMap k (MonomialExt k η)).injective (h2.trans (map_zero _).symm)
  have : IsAlgClosed (Constants k) := hC
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective φ hbij)

/-- A normal irreducible `p` dividing a nonzero polynomial with a special... is impossible:
the denominator of a reduced element has no normal irreducible factor. -/
theorem not_dvd_denom_of_isReducedElt {η p : k[X]} (hp : Irreducible p) (hn : IsNormalPoly η p)
    {h : RatFunc k} (hh : IsReducedElt η h) : ¬ p ∣ h.denom := fun hdvd =>
  hp.not_isUnit (hn.isUnit_of_dvd' dvd_rfl (hh.of_dvd (RatFunc.denom_ne_zero h) hdvd))

omit [CharZero k] in
/-- A normal irreducible is not special. -/
theorem not_dvd_implicitDeriv_of_isNormalPoly {η p : k[X]} (hp : Irreducible p)
    (hn : IsNormalPoly η p) : ¬ p ∣ (𝒟 η) p := fun hdvd =>
  hp.not_isUnit (hn.isUnit_of_dvd' dvd_rfl hdvd)

/-- **P5-ii, as amended** (ADR 0005, "P5 status": the lead's decision A, 2026-11-01). The residue
criterion, Bronstein Thm 5.6.1(ii), p.149, negative direction, with **algebraically closed
constants**: if `p + a/d + h` (`a/d` proper with normal `d`, `h` reduced) has an elementary
integral over `k(t)` (any constants), the monic part of `r = res_t(d, a − z·Dd)` has constant
coefficients. Bronstein's general form (no `hC`) needs the constant-extension step of p.146;
it is an optional later task. `hcop` and `hdeg` are part of the statement; the proof does
not need them. -/
theorem residue_criterion (η : k[X]) (hnc : ModelNoNewConstants η)
    (hC : ConstantsAlgClosed k) {a d p : k[X]}
    (hd : IsNormalPoly η d) (_hcop : IsCoprime a d) (_hdeg : a.degree < d.degree)
    {h : RatFunc k} (hh : IsReducedElt η h)
    (hint : HasElementaryIntegralAnyConstants (MonomialExt k η)
      (ι p + ι a / ι d + h : RatFunc k)) :
    MonicConstCoeffs (monoRTResultant η a d) := by
  classical
  obtain ⟨ι', _, c, hc, u, v, hf⟩ :=
    liouville_anyConstants (constantsAlgClosed_monomialExt η hnc hC) hint
  -- the constants are in `k`
  have hck : ∀ i, ∃ c' : k, c'′ = 0 ∧ algebraMap k (RatFunc k) c' = (c i : RatFunc k) := fun i => by
    obtain ⟨c', hc'⟩ := hnc (c i) (hc i)
    refine ⟨c', ?_, hc'⟩
    have h2 : (algebraMap k (MonomialExt k η) c')′ = 0 := by
      have e : algebraMap k (MonomialExt k η) c' = c i := hc'
      rw [e]; exact hc i
    rw [deriv_algebraMap] at h2
    exact (algebraMap k (MonomialExt k η)).injective (h2.trans (map_zero _).symm)
  choose c' hc'0 hc'e using hck
  let u' : ι' → RatFunc k := u
  let v' : RatFunc k := v
  have hf' : ι p + ι a / ι d + h = ∑ i, algebraMap k (RatFunc k) (c' i) *
      (monomialDerivation (ι η) (u' i) / u' i) + monomialDerivation (ι η) v' := by
    have e : ∀ i, c i = algebraMap k (MonomialExt k η) (c' i) := fun i => (hc'e i).symm
    have := hf
    simp only [e, Differential.logDeriv] at this
    exact this
  have hsq := squarefree_of_isNormalPoly hd
  refine monicConstCoeffs_of_roots hd (SplittingField.splits d) fun β hβ => ?_
  have hd0 : d ≠ 0 := hd.ne_zero
  have hroot : aeval β d = 0 := by
    have := (mem_roots'.mp hβ).2
    rwa [IsRoot, eval_map, ← aeval_def] at this
  have hint' : IsIntegral k β := ⟨d * C d.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hd0,
    by rw [← aeval_def, map_mul, hroot, zero_mul]⟩
  set q := minpoly k β
  have hq : Irreducible q := minpoly.irreducible hint'
  have hqd : q ∣ d := minpoly.dvd k β hroot
  have hqn : IsNormalPoly η q := hd.of_dvd hqd
  obtain ⟨c₀, hc₀, hdvd⟩ := exists_const_residue hq η a d p h v' c' hc'0 u' hf'
    (not_dvd_implicitDeriv_of_isNormalPoly hq hqn) hqd hsq
    ((valuation_le_one_iff hq h).mpr (not_dvd_denom_of_isReducedElt hq hqn hh))
  refine ⟨c₀, hc₀, ?_⟩
  have := minpoly.aeval k β
  obtain ⟨w, hw⟩ := hdvd
  have h0 := congrArg (aeval β) hw
  rw [map_mul, this, zero_mul, map_sub, map_mul, aeval_C, sub_eq_zero] at h0
  exact h0

end Criterion

/-! ## Rothstein–Trager in `k(t)` -/

section RT

variable [CharZero k]

omit [CharZero k] in
/-- The monic part of `r`, lifted to the constants. -/
theorem exists_monic_lift {r : k[X]} (hr : MonicConstCoeffs r) (hr0 : r ≠ 0) :
    ∃ QC : (Constants k)[X], QC.Monic ∧ C r.leadingCoeff⁻¹ * r = QC.map (Constants k).subtype := by
  have hl : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr0
  have hmon : (C r.leadingCoeff⁻¹ * r).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl]
  have hlift : C r.leadingCoeff⁻¹ * r ∈ lifts (Constants k).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨_, hr n⟩, ?_⟩
    simp [coeff_C_mul, div_eq_inv_mul]
  obtain ⟨QC, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hlift hmon
  exact ⟨QC, hQm, hQ.symm⟩

variable (hC : ConstantsAlgClosed k)
include hC

omit [CharZero k] in
/-- At a root `β` of a normal `d`, the residue `a(β)/Dd(β)` is a root of the monic part of `r`,
hence a constant of `k` (when `MonicConstCoeffs r` and the constants are algebraically
closed). -/
theorem exists_root_residue {η a d : k[X]} (hd : IsNormalPoly η d) (hr0 : monoRTResultant η a d ≠ 0)
    {QC : (Constants k)[X]} (hQC : C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      QC.map (Constants k).subtype)
    {K' : Type*} [Field K'] [Algebra k K'] (hs : (d.map (algebraMap k K')).Splits) {β : K'}
    (hβ : β ∈ (d.map (algebraMap k K')).roots) :
    ∃ c ∈ QC.roots, aeval β a = algebraMap k K' (c : k) * aeval β ((𝒟 η) d) := by
  have : IsAlgClosed (Constants k) := hC
  set r := monoRTResultant η a d
  have hD := aeval_deriv_ne_zero_of_root hd hβ
  set γ := aeval β a / aeval β ((𝒟 η) d)
  -- `r(γ) = 0` by the product formula
  have hrγ : (r.map (algebraMap k K')).eval γ = 0 := by
    rw [map_monoRTResultant η a d hs, eval_mul, eval_multiset_prod]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.mpr
      ⟨_, Multiset.mem_map_of_mem _ hβ, ?_⟩))
    simp only [γ, eval_sub, eval_C, eval_mul, eval_X]
    rw [div_mul_cancel₀ _ hD, sub_self]
  have hinj : Function.Injective (algebraMap k K') := (algebraMap k K').injective
  -- so `γ` is a root of the lifted monic part
  set ψ : Constants k →+* K' := (algebraMap k K').comp (Constants k).subtype
  have hQ0 : QC ≠ 0 := by
    intro h0
    have := hQC
    rw [h0, Polynomial.map_zero, mul_eq_zero, C_eq_zero, inv_eq_zero, leadingCoeff_eq_zero] at this
    exact hr0 (this.resolve_left (by simp [hr0]))
  have hγ : γ ∈ (QC.map ψ).roots := by
    have hψ : Function.Injective ψ := hinj.comp (Constants k).subtype_injective
    rw [mem_roots_map_of_injective hψ hQ0, ← eval_map]
    have : QC.map ψ = (C (algebraMap k K' r.leadingCoeff⁻¹)) * r.map (algebraMap k K') := by
      rw [show QC.map ψ = (QC.map (Constants k).subtype).map (algebraMap k K') by
        rw [Polynomial.map_map], ← hQC, Polynomial.map_mul, map_C]
    rw [this, eval_mul, hrγ, mul_zero]
  rw [(IsAlgClosed.splits QC).roots_map ψ] at hγ
  obtain ⟨c, hc, hcγ⟩ := Multiset.mem_map.mp hγ
  refine ⟨c, hc, ?_⟩
  change algebraMap k K' (c : k) = γ at hcγ
  rw [hcγ, div_mul_cancel₀ _ hD]

omit [CharZero k] in
/-- Every irreducible factor `q` of a normal `d` has a constant residue `c`, a root of the monic
part of `r`: `q ∣ a − c·Dd`. -/
theorem exists_root_dvd {η a d q : k[X]} (hd : IsNormalPoly η d)
    (hr0 : monoRTResultant η a d ≠ 0) {QC : (Constants k)[X]}
    (hQC : C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      QC.map (Constants k).subtype) (hq : Irreducible q) (hqd : q ∣ d) :
    ∃ c ∈ QC.roots, q ∣ a - C (c : k) * (𝒟 η) d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  set K' := d.SplittingField
  have hs : (d.map (algebraMap k K')).Splits := SplittingField.splits d
  have hqs : (q.map (algebraMap k K')).Splits :=
    hs.of_dvd ((Polynomial.map_ne_zero_iff (algebraMap k K').injective).mpr hd0)
      (Polynomial.map_dvd _ hqd)
  -- a root of `q`
  have hdeg : (q.map (algebraMap k K')).roots ≠ 0 := by
    intro h0
    have := hqs.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, natDegree_map] at this
    exact hq.not_isUnit (isUnit_iff_degree_eq_zero.mpr (degree_eq_natDegree hq.ne_zero ▸ by
      rw [this]; rfl))
  obtain ⟨β, hβq⟩ := Multiset.exists_mem_of_ne_zero hdeg
  have hβd : β ∈ (d.map (algebraMap k K')).roots := by
    rw [mem_roots_map_of_injective (algebraMap k K').injective hd0]
    obtain ⟨w, rfl⟩ := hqd
    rw [mem_roots_map_of_injective (algebraMap k K').injective hq.ne_zero] at hβq
    rw [eval₂_mul, hβq, zero_mul]
  obtain ⟨c, hc, hcβ⟩ := exists_root_residue hC hd hr0 hQC hs hβd
  refine ⟨c, hc, ?_⟩
  have hroot : aeval β q = 0 := by
    rw [mem_roots_map_of_injective (algebraMap k K').injective hq.ne_zero] at hβq
    rwa [aeval_def]
  have hmin := minpoly.eq_of_irreducible hq hroot
  have hdvd : minpoly k β ∣ a - C (c : k) * (𝒟 η) d := minpoly.dvd k β (by
    rw [map_sub, map_mul, aeval_C, hcβ, sub_self])
  rw [← hmin] at hdvd
  exact (dvd_mul_right q _).trans hdvd

omit [CharZero k] hC in
/-- `ν_q(Δu/u) ≤ 1` when `q ∤ u` (a polynomial `u`). -/
theorem valuation_logDeriv_le_one_of_not_dvd (η : k[X]) {q u : k[X]} (hq : Irreducible q)
    (hqu : ¬ q ∣ u) :
    valuationAt hq (monomialDerivation (ι η) (ι u) / ι u) ≤ 1 := by
  rw [map_div₀, (valuation_algebraMap_eq_one_iff hq u).mpr hqu, div_one]
  exact valuation_deriv_le_one hq η (valuation_algebraMap_le_one hq u)

omit hC in
/-- **P5-RT, as signed off** (ADR 0005, "P5 design"; Bronstein Thm 5.6.1(i)–(ii) with
formula (5.8), pp.149–150), with algebraically closed constants: if the monic part of
`r = res_t(d, a − z·Dd)` has constant coefficients, then `a/d − Σ c·Du/u ∈ k[t]`, the sum
over the (constant) roots `c` of `r`, with `u = gcd(d, a − c·Dd)`. (`hdeg` is part of the
signed-off statement; the proof does not need it.) -/
theorem rothsteinTrager_monomial (η : k[X]) (hC : ConstantsAlgClosed k) {a d : k[X]}
    (hd : IsNormalPoly η d) (hcop : IsCoprime a d) (_hdeg : a.degree < d.degree)
    (hr : MonicConstCoeffs (monoRTResultant η a d)) :
    ∃ cs : List (k × k[X]), (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧
        cu.2 ∣ d ∧ cu.2 ∣ a - C cu.1 * (𝒟 η) d ∧
        ∀ w, w ∣ d → w ∣ a - C cu.1 * (𝒟 η) d → w ∣ cu.2) ∧
      ι a / ι d - (cs.map fun cu => RatFunc.C cu.1 *
        (monomialDerivation (ι η) (ι cu.2) / ι cu.2)).sum ∈ (algebraMap k[X] (RatFunc k)).range := by
  classical
  have hr0 := monoRTResultant_ne_zero η hcop
  obtain ⟨QC, -, hQC⟩ := exists_monic_lift hr hr0
  have hd0 : d ≠ 0 := hd.ne_zero
  have hsq := squarefree_of_isNormalPoly hd
  set S : Finset k := (QC.roots.map Subtype.val).toFinset
  let U : k → k[X] := fun c => EuclideanDomain.gcd d (a - C c * (𝒟 η) d)
  have hU0 : ∀ c, U c ≠ 0 := fun c h0 => hd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hUd : ∀ c, U c ∣ d := fun c => EuclideanDomain.gcd_dvd_left _ _
  refine ⟨S.toList.map fun c => (c, U c), ?_, ?_⟩
  · intro cu hcu
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcu
    have hcS : c ∈ S := Finset.mem_toList.mp hc
    obtain ⟨c', -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hcS)
    exact ⟨c'.2, hU0 _, hUd _, EuclideanDomain.gcd_dvd_right _ _,
      fun w h1 h2 => EuclideanDomain.dvd_gcd h1 h2⟩
  · rw [List.map_map]
    have hsum : ((S.toList.map ((fun cu : k × k[X] => RatFunc.C cu.1 *
        (monomialDerivation (ι η) (ι cu.2) / ι cu.2)) ∘ fun c => (c, U c))).sum) =
        ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (U c)) / ι (U c)) := by
      exact Finset.sum_map_toList S _
    rw [hsum]
    set x := ι a / ι d - ∑ c ∈ S, RatFunc.C c * (monomialDerivation (ι η) (ι (U c)) / ι (U c))
    refine ⟨x.num, (eq_algebraMap_num_of_valuation_le_one fun q hq => ?_).symm⟩
    have hCle : ∀ c : k, valuationAt hq (RatFunc.C c) ≤ 1 := fun c => by
      rw [← RatFunc.algebraMap_eq_C]; exact valuation_algebraMap_const_le_one hq c
    by_cases hqd : q ∣ d
    · -- a pole of `a/d`: cancelled by the term of the residue `c_q`
      obtain ⟨cq, hcq, hdvd⟩ := exists_root_dvd hC hd hr0 hQC hq hqd
      have hcqS : (cq : k) ∈ S := Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hcq)
      obtain ⟨w, hw⟩ := hqd
      have hqw : ¬ q ∣ w := fun ⟨y, hy⟩ => hq.not_isUnit (hsq q ⟨y, by rw [hw, hy, mul_assoc]⟩)
      have hqn : ¬ q ∣ (𝒟 η) q :=
        not_dvd_implicitDeriv_of_isNormalPoly hq (hd.of_dvd ⟨w, hw⟩)
      -- `q ∣ U c` exactly when `c = c_q`
      have hqU : ∀ c, q ∣ U c → c = cq := fun c h => by
        by_contra hne
        have h1 : q ∣ a - C c * (𝒟 η) d := h.trans (EuclideanDomain.gcd_dvd_right _ _)
        have h2 : q ∣ C ((cq : k) - c) * (𝒟 η) d := by
          have := dvd_sub h1 hdvd
          rw [show a - C c * (𝒟 η) d - (a - C (cq : k) * (𝒟 η) d) =
            C ((cq : k) - c) * (𝒟 η) d by rw [C_sub]; ring] at this
          exact this
        have hu : IsUnit (C ((cq : k) - c)) := isUnit_C.mpr (IsUnit.mk0 _ (sub_ne_zero.mpr (Ne.symm hne)))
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
          RatFunc.C (cq : k) * (monomialDerivation (ι η) (ι (U cq)) / ι (U cq) -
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

end RT

/-! ## Integration of reduced elements (Bronstein Thm 5.7.1) -/

section Reduced

variable [CharZero k]

omit [CharZero k] in
/-- An irreducible polynomial that is not normal is special (Bronstein p.92). -/
theorem isSpecialPoly_of_irreducible_of_not_normal {η π : k[X]} (hπ : Irreducible π)
    (hn : ¬ IsNormalPoly η π) : IsSpecialPoly η π := by
  by_contra hs
  exact hn ((hπ.coprime_iff_not_dvd).mpr hs)

omit [CharZero k] in
/-- A nonzero polynomial whose irreducible factors are all special is special. -/
theorem isSpecialPoly_of_irreducible_factors {η x : k[X]}
    (h : ∀ π, Irreducible π → π ∣ x → IsSpecialPoly η π) : IsSpecialPoly η x := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [IsSpecialPoly]
  | h₂ y hy => exact IsSpecialPoly.of_isUnit hy
  | h₃ a π _ hπ ih =>
    exact (h π hπ.irreducible (dvd_mul_right π a)).mul
      (ih fun ρ hρ hdvd => h ρ hρ (hdvd.trans (dvd_mul_left a π)))

/-- **P5-7.1, as signed off** (ADR 0005, "P5 design"; Bronstein Thm 5.7.1, p.155), with
algebraically closed constants and no new constants: a reduced `f` with an elementary integral
over `k(t)` is `Δv + Σ cᵢ·Δuᵢ/uᵢ` with `v` reduced, `cᵢ` constants and `uᵢ` special. -/
theorem reduced_integral_form (η : k[X]) (hnc : ModelNoNewConstants η) (hC : ConstantsAlgClosed k)
    {f : RatFunc k} (hf : IsReducedElt η f)
    (hint : HasElementaryIntegralAnyConstants (MonomialExt k η) (f : RatFunc k)) :
    ∃ (v : RatFunc k) (cs : List (k × k[X])), IsReducedElt η v ∧
      (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧ IsSpecialPoly η cu.2) ∧
      f = monomialDerivation (ι η) v +
        (cs.map fun cu => RatFunc.C cu.1 * (monomialDerivation (ι η) (ι cu.2) / ι cu.2)).sum := by
  classical
  obtain ⟨ι', _, c, hc, u, v, hfL⟩ :=
    liouville_anyConstants (constantsAlgClosed_monomialExt η hnc hC) hint
  -- the constants are in `k`
  have hck : ∀ i, ∃ c' : k, c'′ = 0 ∧ algebraMap k (RatFunc k) c' = (c i : RatFunc k) := fun i => by
    obtain ⟨c', hc'⟩ := hnc (c i) (hc i)
    refine ⟨c', ?_, hc'⟩
    have h2 : (algebraMap k (MonomialExt k η) c')′ = 0 := by
      have e : algebraMap k (MonomialExt k η) c' = c i := hc'
      rw [e]; exact hc i
    rw [deriv_algebraMap] at h2
    exact (algebraMap k (MonomialExt k η)).injective (h2.trans (map_zero _).symm)
  choose c' hc'0 hc'e using hck
  let u' : ι' → RatFunc k := u
  let v' : RatFunc k := v
  have hf' : f = ∑ i, algebraMap k (RatFunc k) (c' i) *
      (monomialDerivation (ι η) (u' i) / u' i) + monomialDerivation (ι η) v' := by
    have e : ∀ i, c i = algebraMap k (MonomialExt k η) (c' i) := fun i => (hc'e i).symm
    have := hfL
    simp only [e, Differential.logDeriv] at this
    exact this
  -- `v` has no pole at a normal irreducible
  have hvq : ∀ q (hq : Irreducible q), IsNormalPoly η q → valuationAt hq v' ≤ 1 := fun q hq hqn => by
    have hn := not_dvd_implicitDeriv_of_isNormalPoly hq hqn
    apply valuation_le_one_of_deriv_le η hq hn
    rw [show monomialDerivation (ι η) v' = f - ∑ i, algebraMap k (RatFunc k) (c' i) *
      (monomialDerivation (ι η) (u' i) / u' i) by rw [hf']; ring]
    refine (Valuation.map_sub _ _ _).trans (max_le (((valuation_le_one_iff hq f).mpr
      (not_dvd_denom_of_isReducedElt hq hqn hf)).trans ?_) (valuation_sum_logDeriv_le hq hn c' u'))
    rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by norm_num)
  have hvred : IsReducedElt η v' := isSpecialPoly_of_irreducible_factors fun π hπ hdvd =>
    isSpecialPoly_of_irreducible_of_not_normal hπ fun hπn =>
      (valuation_le_one_iff hπ v').mp (hvq π hπ hπn) hdvd
  -- group the logarithmic part over monic irreducibles
  obtain ⟨P, dd, hP, hdd, hsum⟩ := exists_sum_logDeriv_eq η c' u'
  have hdd0 := hdd hc'0
  -- the coefficients at normal irreducibles vanish
  have hnormal : ∀ p ∈ P, IsNormalPoly η p → dd p = 0 := fun p hpP hpn => by
    have hp := (hP p hpP).1
    have hn := not_dvd_implicitDeriv_of_isNormalPoly hp hpn
    refine eq_zero_of_valuation_sum_le_one η hp (hP p hpP).2 hn P hP hpP dd ?_
    have hfv : ∑ p ∈ P, algebraMap k (RatFunc k) (dd p) *
        (monomialDerivation (ι η) (ι p) / ι p) = f - monomialDerivation (ι η) v' -
        algebraMap k (RatFunc k) (∑ x, c' x * Differential.logDeriv (u' x).num.leadingCoeff) := by
      rw [hf', hsum]; ring
    rw [hfv]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le
      ((valuation_le_one_iff hp f).mpr (not_dvd_denom_of_isReducedElt hp hpn hf))
      (valuation_deriv_le_one hp η (hvq p hp hpn)))) (valuationAt_algebraMap_le_one hp _))
  -- the output
  let I := Finset.univ.filter fun i => (u' i).num.leadingCoeff ≠ 0
  let Ps := P.filter fun p => ¬ IsNormalPoly η p
  refine ⟨v', (I.toList.map fun i => (c' i, C (u' i).num.leadingCoeff)) ++
    (Ps.toList.map fun p => (dd p, p)), hvred, ?_, ?_⟩
  · intro cu hcu
    rcases List.mem_append.mp hcu with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      exact ⟨hc'0 i, C_ne_zero.mpr hi', IsSpecialPoly.of_isUnit (isUnit_C.mpr (IsUnit.mk0 _ hi'))⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
      exact ⟨hdd0 p, (hP p hp'.1).1.ne_zero,
        isSpecialPoly_of_irreducible_of_not_normal (hP p hp'.1).1 hp'.2⟩
  · rw [hf', hsum, List.map_append, List.sum_append, List.map_map, List.map_map,
      Finset.sum_map_toList, Finset.sum_map_toList]
    have h1 : algebraMap k (RatFunc k) (∑ x, c' x * Differential.logDeriv (u' x).num.leadingCoeff) =
        ∑ i ∈ I, RatFunc.C (c' i) * (monomialDerivation (ι η) (ι (C (u' i).num.leadingCoeff)) /
          ι (C (u' i).num.leadingCoeff)) := by
      rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        fun i => (u' i).num.leadingCoeff ≠ 0]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (u' i).num.leadingCoeff ≠ 0),
          algebraMap k (RatFunc k) (c' i * Differential.logDeriv (u' i).num.leadingCoeff) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [not_not.mp (Finset.mem_filter.mp hi).2, Differential.logDeriv_zero, mul_zero, map_zero]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, monomialDerivation_div_algebraMap,
        map_mul, RatFunc.algebraMap_eq_C]
    have h2 : ∑ p ∈ P, algebraMap k (RatFunc k) (dd p) * (monomialDerivation (ι η) (ι p) / ι p) =
        ∑ p ∈ Ps, RatFunc.C (dd p) * (monomialDerivation (ι η) (ι p) / ι p) := by
      rw [← Finset.sum_filter_add_sum_filter_not P fun p => ¬ IsNormalPoly η p]
      have h0 : ∑ p ∈ P.filter (fun p => ¬ ¬ IsNormalPoly η p),
          algebraMap k (RatFunc k) (dd p) * (monomialDerivation (ι η) (ι p) / ι p) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          rw [hnormal p hp'.1 (not_not.mp hp'.2), map_zero, zero_mul]
      rw [h0, add_zero]
      simp only [RatFunc.algebraMap_eq_C]; rfl
    rw [h1, h2]
    simp only [Function.comp_def]
    ring

end Reduced

end Risch
