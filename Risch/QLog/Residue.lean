import Risch.QLog.Drv
import Risch.Exp.Spec.ExpStepSpec
import Risch.Exp.Spec.LogLevelDriverSpec
import Risch.Exp.Spec.OracleNo
import Risch.Exp.Spec.DerivExpSpec
import Risch.Run.IntCheck
import Risch.Run.SqfreeSpec
import Risch.Run.SideSpec
import Risch.Run.ResultantSide
import Risch.Rational.HenselRoots
import Risch.B1.Headlines

/-!
# K1-B0 and B2-R1–R3 (ADR 0007, K1 restated on option 2; signed off 2026-11-10)

* **K1-B0** `restQ_sqfreeQ_of_rational_roots`: the bridge from option 2's completeness (O2-C) to
  "no root sum".
* **B2-R1** `exists_rat_residue` and **B2-R2** `monoRTResultant_monic_rat` (the residue lemma), and
  their combination `residue_criterion_rat`.
* **B2-R3** `logStage_ok_roots_nil`, `expLogStage_ok_roots_nil`: the run's stages emit no root sum
  on a ℚ-log-form input.
-/

namespace Risch.QLog

section

open Risch Risch.Run Polynomial
open CompPoly (CPolynomial)

/-- B0's core, for any squarefree `S` dividing `R`. -/
theorem restQ_natDegree_of_dvd (R S : Poly ℚ) (hR : CPolynomial.toPoly R ≠ 0)
    (hsq : Squarefree S.toPoly) (hSRp : S.toPoly ∣ R.toPoly)
    (hrat : ∀ c ∈ ((CPolynomial.toPoly R).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots,
      ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = c) :
    (restQ S).natDegree = 0 := by
  have hS0 : S.toPoly ≠ 0 := hsq.ne_zero
  have hnd := Poly.nodup_fastRationalRoots S
  have hmem : ∀ r ∈ Poly.fastRationalRoots S, S.toPoly.eval r = 0 :=
    fun r h => Poly.mem_fastRationalRoots h
  have hcomp : ∀ r : ℚ, S.toPoly.eval r = 0 → r ∈ Poly.fastRationalRoots S :=
    fun r h => Poly.mem_fastRationalRoots_of_eval_eq_zero hS0 h
  unfold restQ
  generalize Poly.fastRationalRoots S = rts at hnd hmem hcomp ⊢
  have hle : (rts : Multiset ℚ) ≤ S.toPoly.roots := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd)]
    intro r hr
    exact (Polynomial.mem_roots hS0).mpr (hmem r hr)
  have hlin : (linQ rts).toPoly ∣ S.toPoly := by
    rw [toPoly_linQ]
    have := (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := fun a => X - Polynomial.C a)
      hle)).trans (Polynomial.prod_multiset_X_sub_C_dvd S.toPoly)
    simpa using this
  have heq : S = linQ rts * CPolynomial.divR S (linQ rts) := eq_mul_divR_of_dvd hlin
  generalize CPolynomial.divR S (linQ rts) = rest at heq ⊢
  have hP : S.toPoly = (linQ rts).toPoly * rest.toPoly := by
    rw [← CPolynomial.toPoly_mul, ← heq]
  rw [CPolynomial.natDegree_toPoly]
  by_contra hdeg
  have hdeg' : (rest.toPoly.map (algebraMap ℚ (AlgebraicClosure ℚ))).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    intro h; exact hdeg (Polynomial.natDegree_eq_of_degree_eq_some h)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hdeg'
  have hrestR : rest.toPoly ∣ R.toPoly := (Dvd.intro_left _ hP.symm).trans hSRp
  have hcR : c ∈ (R.toPoly.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hR)]
    obtain ⟨w, hw⟩ := hrestR
    rw [Polynomial.IsRoot, hw, Polynomial.map_mul, Polynomial.eval_mul]
    rw [Polynomial.IsRoot] at hc; rw [hc, zero_mul]
  obtain ⟨q, rfl⟩ := hrat c hcR
  have hq : rest.toPoly.eval q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at hc
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at hc
    exact (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by rw [hc, map_zero])
  have hSq : S.toPoly.eval q = 0 := by rw [hP, Polynomial.eval_mul, hq, mul_zero]
  have hqr : q ∈ rts := hcomp q hSq
  have h1 : X - Polynomial.C q ∣ (linQ rts).toPoly := by
    rw [toPoly_linQ]
    exact List.dvd_prod (List.mem_map.mpr ⟨q, hqr, rfl⟩)
  have h2 : X - Polynomial.C q ∣ rest.toPoly := Polynomial.dvd_iff_isRoot.mpr hq
  exact Polynomial.not_isUnit_X_sub_C q (hsq (X - Polynomial.C q) (by rw [hP]; exact mul_dvd_mul h1 h2))

/-- **K1-B0.** -/
theorem restQ_sqfreeQ_of_rational_roots (R : Poly ℚ) (hR : CPolynomial.toPoly R ≠ 0)
    (hrat : ∀ c ∈ ((CPolynomial.toPoly R).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots,
      ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = c) :
    (restQ (sqfreeQ R)).natDegree = 0 := by
  have hR0 : R ≠ 0 := fun h => hR (by rw [h]; exact CPolynomial.toPoly_zero)
  obtain ⟨hsq, -, -, hSR, -⟩ := sqfreeQ_spec R hR0
  refine restQ_natDegree_of_dvd R _ hR hsq ?_ hrat
  obtain ⟨w, hw⟩ := hSR
  exact ⟨w.toPoly, by rw [← CPolynomial.toPoly_mul, ← hw]⟩


end

section

open Polynomial Risch
open scoped Differential
open IsDedekindDomain WithZero

section Residue
variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- `exists_const_residue` with coefficients in `K₀` (through `ιK`): the residue `Σ cᵢ·ν_p(uᵢ)`
is in `ιK(K₀)` (the same proof, tracking the coefficients). -/
theorem exists_k0_residue_fin {K₀ : Type*} [Field K₀] [CharZero k] (ιK : K₀ →+* k) {p : k[X]} (hp : Irreducible p) (η a d p₀ : k[X])
    (h v : RatFunc k) {ι' : Type*} [Fintype ι'] (c : ι' → K₀) (u : ι' → RatFunc k)
    (hf : ι p₀ + ι a / ι d + h =
      ∑ i, algebraMap k (RatFunc k) (ιK (c i)) * ((Δ η) (u i) / u i) + (Δ η) v)
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : valuationAt hp h ≤ 1) :
    ∃ q : K₀, p ∣ a - C (ιK q) * (𝒟 η) d := by
  classical
  have hf0 := hf
  obtain ⟨w, hw⟩ := hpd
  have hpw : ¬ p ∣ w := fun ⟨y, hy⟩ =>
    hp.not_isUnit (hsq p ⟨y, by rw [hw, hy, mul_assoc]⟩)
  have e1 : (exp (1 : ℤ) : ℤᵐ⁰) = (exp (-1 : ℤ))⁻¹ := by rw [← exp_neg, neg_neg]
  have h1 : (1 : ℤᵐ⁰) ≤ exp 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by norm_num)
  have had : valuationAt hp (ι a / ι d) ≤ exp 1 := by
    rw [map_div₀, hw, map_mul, map_mul, valuation_algebraMap_self hp,
      (valuation_algebraMap_eq_one_iff hp w).mpr hpw, mul_one, e1, div_eq_mul_inv]
    calc valuationAt hp (ι a) * (exp (-1 : ℤ))⁻¹ ≤ 1 * (exp (-1 : ℤ))⁻¹ := by
          gcongr; exact valuation_algebraMap_le_one hp a
      _ = _ := one_mul _
  have hS : valuationAt hp (∑ i, algebraMap k (RatFunc k) (ιK (c i)) *
      ((Δ η) (u i) / u i)) ≤ exp 1 :=
    Valuation.map_sum_le _ fun i _ => by
      rw [map_mul]
      calc valuationAt hp (algebraMap k (RatFunc k) (ιK (c i))) *
            valuationAt hp ((Δ η) (u i) / u i) ≤ 1 * exp 1 := by
            gcongr
            · exact valuation_algebraMap_const_le_one hp _
            · exact valuation_logDeriv_le η hp hn _
        _ = exp 1 := one_mul _
  have hDv : valuationAt hp ((Δ η) v) ≤ exp 1 := by
    have : (Δ η) v = ι p₀ + ι a / ι d + h -
        ∑ i, algebraMap k (RatFunc k) (ιK (c i)) * ((Δ η) (u i) / u i) := by rw [hf]; ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_add _ _ _).trans (max_le ((valuation_algebraMap_le_one hp _).trans h1) had))
      (hh.trans h1))) hS)
  have hv1 : valuationAt hp ((Δ η) v) ≤ 1 :=
    valuation_deriv_le_one hp η (valuation_le_one_of_deriv_le η hp hn hDv)
  let e : ι' → ℤ := fun i => if hu : u i = 0 then 0 else (exists_valuation_eq_exp hp hu).choose
  have hterm : ∀ i, valuationAt hp (algebraMap k (RatFunc k) (ιK (c i)) *
      ((Δ η) (u i) / u i - (e i : RatFunc k) * ((Δ η) (ι p) / ι p))) ≤ 1 := fun i => by
    rw [map_mul]
    refine mul_le_one' (valuation_algebraMap_const_le_one hp _) ?_
    by_cases hu : u i = 0
    · simp only [e, hu, ↓reduceDIte, Int.cast_zero, zero_mul, sub_zero, div_zero]
      simp
    · simp only [e, hu, ↓reduceDIte]
      exact valuation_logDeriv_sub_le_one hp η hu (exists_valuation_eq_exp hp hu).choose_spec
  refine ⟨∑ i, c i * (e i : K₀), ?_⟩
  rw [← valuation_sub_logDeriv_le_one_iff hp η a d w hw hpw]
  have hid : ι a / ι d - algebraMap k (RatFunc k) (ιK (∑ i, c i * (e i : K₀))) *
      ((Δ η) (ι p) / ι p) =
      (∑ i, algebraMap k (RatFunc k) (ιK (c i)) *
        ((Δ η) (u i) / u i - (e i : RatFunc k) * ((Δ η) (ι p) / ι p))) + (Δ η) v - ι p₀ - h := by
    simp only [map_sum, map_mul, map_intCast]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [show ∑ i, algebraMap k (RatFunc k) (ιK (c i)) * ((Δ η) (u i) / u i) =
      ι p₀ + ι a / ι d + h - (Δ η) v by rw [hf0]; ring]
    simp only [mul_assoc]
    ring
  rw [hid]
  exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le
    ((Valuation.map_add _ _ _).trans (max_le (Valuation.map_sum_le _ fun i _ => hterm i) hv1))
    (valuation_algebraMap_le_one hp _))) hh)

/-- `exists_const_residue` with **rational** coefficients: the residue `Σ cᵢ·ν_p(uᵢ)` is
rational (the instance `ιK = algebraMap ℚ k` of `exists_k0_residue_fin`). -/
theorem exists_rat_residue_fin [CharZero k] {p : k[X]} (hp : Irreducible p) (η a d p₀ : k[X])
    (h v : RatFunc k) {ι' : Type*} [Fintype ι'] (c : ι' → ℚ) (u : ι' → RatFunc k)
    (hf : ι p₀ + ι a / ι d + h = ∑ i, ((c i : ℚ) : RatFunc k) * ((Δ η) (u i) / u i) + (Δ η) v)
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : valuationAt hp h ≤ 1) :
    ∃ q : ℚ, p ∣ a - C (q : k) * (𝒟 η) d := by
  have hcc : ∀ i, ((c i : ℚ) : RatFunc k) = algebraMap k (RatFunc k) (algebraMap ℚ k (c i)) :=
    fun i => by rw [eq_ratCast (algebraMap ℚ k), map_ratCast]
  simp only [hcc] at hf
  obtain ⟨q, hq⟩ := exists_k0_residue_fin (algebraMap ℚ k) hp η a d p₀ h v c u hf hn hpd hsq hh
  exact ⟨q, by rwa [eq_ratCast (algebraMap ℚ k)] at hq⟩

/-- **B2-R1 over `K₀`.** -/
theorem exists_k0_residue [CharZero k] {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) {p : k[X]}
    (hp : Irreducible p) (η a d p₀ : k[X]) (h : RatFunc k)
    (hf : letI : Differential (RatFunc k) := ⟨Δ η⟩
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK) (ι p₀ + ι a / ι d + h))
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : valuationAt hp h ≤ 1) :
    ∃ q : K₀, p ∣ a - C (ιK q) * (𝒟 η) d := by
  letI : Differential (RatFunc k) := ⟨Δ η⟩
  obtain ⟨v, hs, -, he⟩ := hf
  refine exists_k0_residue_fin ιK hp η a d p₀ h v (fun i : Fin hs.length => hs[i].1)
    (fun i => hs[i].2) ?_ hn hpd hsq hh
  rw [he, add_comm]
  congr 1
  exact (Fin.sum_univ_fun_getElem hs
    (fun p => (algebraMap k (RatFunc k)).comp ιK p.1 * (p.2′ / p.2))).symm

/-- **B2-R1.** (the instance `ιK = algebraMap ℚ k` of `exists_k0_residue`) -/
theorem exists_rat_residue [CharZero k] {p : k[X]} (hp : Irreducible p) (η a d p₀ : k[X])
    (h : RatFunc k)
    (hf : letI : Differential (RatFunc k) := ⟨Δ η⟩; IsQLogForm (ι p₀ + ι a / ι d + h))
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : valuationAt hp h ≤ 1) :
    ∃ q : ℚ, p ∣ a - C (q : k) * (𝒟 η) d := by
  letI : Differential (RatFunc k) := ⟨Δ η⟩
  obtain ⟨q, hq⟩ := exists_k0_residue (algebraMap ℚ k) hp η a d p₀ h
    ((isK₀LogForm_ofQ' _ _).2 hf) hn hpd hsq hh
  exact ⟨q, by rwa [eq_ratCast (algebraMap ℚ k)] at hq⟩

end Residue

end

section

open Polynomial Risch
open scoped Differential

section Product
variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- **B2-R2 over `K₀`. Residues in `ιK(K₀)` make the monic resultant split over `ιK(K₀)`** (the ℚ-analogue of
`monicConstCoeffs_of_roots`): if every root `β` of the normal `d` (in a splitting field `K'`) has
`a(β) = q·(Dd)(β)` with `q ∈ ℚ`, then `r/lc r = ∏ (z − qᵢ)` with `qᵢ ∈ ℚ`. -/
theorem monoRTResultant_monic_k0 [CharZero k] {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) {K' : Type*} [Field K'] [Algebra k K']
    {η a d : k[X]} (hd : IsNormalPoly η d) (hs : (d.map (algebraMap k K')).Splits)
    (hc : ∀ β ∈ (d.map (algebraMap k K')).roots, ∃ q : K₀,
      aeval β a = algebraMap k K' (ιK q) * aeval β ((𝒟 η) d)) :
    ∃ rs : List K₀, C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      (rs.map fun q : K₀ => (X - C (ιK q) : k[X])).prod := by
  classical
  set roots := (d.map (algebraMap k K')).roots
  have hinj : Function.Injective (algebraMap k K') := (algebraMap k K').injective
  let cf : K' → K₀ := fun β => if h : β ∈ roots then Classical.choose (hc β h) else 0
  have hcf : ∀ β ∈ roots, aeval β a = algebraMap k K' (ιK (cf β)) * aeval β ((𝒟 η) d) :=
    fun β hβ => by
      simp only [cf, hβ, ↓reduceDIte]; exact Classical.choose_spec (hc β hβ)
  let Q : k[X] := (roots.map fun β => X - C (ιK (cf β))).prod
  have hQmon : Q.Monic := monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C _
  have hQ : Q.map (algebraMap k K') =
      (roots.map fun β => X - C (algebraMap k K' (ιK (cf β)))).prod := by
    simp only [Q, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp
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
        roots.map fun β => C (-aeval β ((𝒟 η) d)) * (X - C (algebraMap k K' (ιK (cf β)))) :=
      Multiset.map_congr rfl fun β hβ => by
        rw [hcf β hβ, C_mul, C_neg]; ring
    have hC : (roots.map fun β => (C (-aeval β ((𝒟 η) d)) : K'[X])).prod =
        C ((roots.map fun β => -aeval β ((𝒟 η) d)).prod) := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    rw [map_monoRTResultant η a d hs, hQ, hfac, Multiset.prod_map_mul, hC, ← mul_assoc, ← C_mul]
  have hQmon' : (Q.map (algebraMap k K')).Monic := hQmon.map _
  have hlc : algebraMap k K' (monoRTResultant η a d).leadingCoeff = μ := by
    rw [← leadingCoeff_map_of_injective hinj, hmap, leadingCoeff_mul, leadingCoeff_C,
      hQmon'.leadingCoeff, mul_one]
  refine ⟨(roots.map cf).toList, ?_⟩
  have hQl : ((roots.map cf).toList.map fun q : K₀ => (X - C (ιK q) : k[X])).prod = Q := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
    rfl
  rw [hQl]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, map_C, map_inv₀, hlc, hmap, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ,
    C_1, one_mul]

/-- **B2-R2. Rational residues make the monic resultant split over `ℚ`** (the instance
`ιK = algebraMap ℚ k` of `monoRTResultant_monic_k0`). -/
theorem monoRTResultant_monic_rat [CharZero k] {K' : Type*} [Field K'] [Algebra k K']
    {η a d : k[X]} (hd : IsNormalPoly η d) (hs : (d.map (algebraMap k K')).Splits)
    (hc : ∀ β ∈ (d.map (algebraMap k K')).roots, ∃ q : ℚ,
      aeval β a = (q : K') * aeval β ((𝒟 η) d)) :
    ∃ rs : List ℚ, C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      (rs.map fun q : ℚ => (X - C ((q : ℚ) : k) : k[X])).prod := by
  obtain ⟨rs, hrs⟩ := monoRTResultant_monic_k0 (algebraMap ℚ k) hd hs fun β hβ => by
    obtain ⟨q, hq⟩ := hc β hβ
    exact ⟨q, by rw [hq, eq_ratCast (algebraMap ℚ k), map_ratCast]⟩
  exact ⟨rs, by rw [hrs]; simp only [eq_ratCast (algebraMap ℚ k)]⟩

end Product

end

section

open Polynomial Risch Risch.Run Risch.Exp
open scoped Differential

section Crit
variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- **The residue criterion over `K₀`** (the ℚ-analogue of `residue_criterion`, from B2-R1 and
B2-R2; no hypothesis on the constants): if `p + a/d + h` (`d` normal, `h` reduced) has ℚ-log
form, the monic Rothstein–Trager resultant splits into rational linear factors. -/
theorem residue_criterion_k0 {K₀ : Type*} [Field K₀] (ιK : K₀ →+* k) (η : k[X]) {a d p : k[X]} (hd : IsNormalPoly η d)
    {h : RatFunc k} (hh : IsReducedElt η h)
    (hf : letI : Differential (RatFunc k) := ⟨Δ η⟩
      IsK₀LogForm ((algebraMap k (RatFunc k)).comp ιK) (ι p + ι a / ι d + h)) :
    ∃ rs : List K₀, C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      (rs.map fun q : K₀ => (X - C (ιK q) : k[X])).prod := by
  classical
  have hsq := squarefree_of_isNormalPoly hd
  refine monoRTResultant_monic_k0 ιK hd (SplittingField.splits d) fun β hβ => ?_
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
  obtain ⟨c₀, hdvd⟩ := exists_k0_residue ιK hq η a d p h hf
    (not_dvd_implicitDeriv_of_isNormalPoly hq hqn) hqd hsq
    ((valuation_le_one_iff hq h).mpr (not_dvd_denom_of_isReducedElt hq hqn hh))
  refine ⟨c₀, ?_⟩
  have := minpoly.aeval k β
  obtain ⟨w, hw⟩ := hdvd
  have h0 := congrArg (aeval β) hw
  rw [map_mul, this, zero_mul, map_sub, map_mul, aeval_C, sub_eq_zero] at h0
  rw [h0]

/-- **The residue criterion over `ℚ`** (the instance `ιK = algebraMap ℚ k` of
`residue_criterion_k0`). -/
theorem residue_criterion_rat (η : k[X]) {a d p : k[X]} (hd : IsNormalPoly η d)
    {h : RatFunc k} (hh : IsReducedElt η h)
    (hf : letI : Differential (RatFunc k) := ⟨Δ η⟩; IsQLogForm (ι p + ι a / ι d + h)) :
    ∃ rs : List ℚ, C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      (rs.map fun q : ℚ => (X - C ((q : ℚ) : k) : k[X])).prod := by
  letI : Differential (RatFunc k) := ⟨Δ η⟩
  obtain ⟨rs, hrs⟩ := residue_criterion_k0 (algebraMap ℚ k) η hd hh ((isK₀LogForm_ofQ' _ _).2 hf)
  exact ⟨rs, by rw [hrs]; simp only [eq_ratCast (algebraMap ℚ k)]⟩

end Crit

section Bridge
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

/-- A read monic part that is a product of rational linear factors leaves no `rest` (B0). -/
theorem restQ_readMonic_nil (hL : OracleSpec.ToRatLawful K) (R : Poly K) (Rm : Poly ℚ)
    (hm : readMonic R = some Rm)
    (hs : ∃ rs : List ℚ, C (CompPoly.CPolynomial.toPoly R).leadingCoeff⁻¹ *
      CompPoly.CPolynomial.toPoly R = (rs.map fun q : ℚ => (X - C ((q : ℚ) : K) : K[X])).prod) :
    (restQ (sqfreeQ Rm)).natDegree = 0 := by
  obtain ⟨rs, hrs⟩ := hs
  have hspec := readMonic_spec hL.1 R Rm hm
  have hrsM : ((rs.map fun q : ℚ => (X - C ((q : ℚ) : K) : K[X])).prod) =
      (((rs : Multiset ℚ).map fun q : ℚ => (X - C q : ℚ[X])).prod).map (Rat.castHom K) := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_coe, Multiset.prod_coe]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp
  have hP : CompPoly.CPolynomial.toPoly Rm =
      ((rs : Multiset ℚ).map fun q : ℚ => (X - C q : ℚ[X])).prod := by
    apply Polynomial.map_injective (Rat.castHom K) (Rat.castHom K).injective
    rw [← toPoly_toK, hspec, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
      CompPoly.CPolynomial.leadingCoeff_toPoly, hrs, hrsM]
  have hne : CompPoly.CPolynomial.toPoly Rm ≠ 0 := by
    rw [hP]
    exact (monic_multiset_prod_of_monic _ _ fun q _ => monic_X_sub_C q).ne_zero
  refine restQ_sqfreeQ_of_rational_roots Rm hne fun c hc => ?_
  rw [hP, Polynomial.map_multiset_prod, Multiset.map_map] at hc
  have hc' : c ∈ (((rs : Multiset ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ))).map
      fun x => X - C x).prod.roots := by
    rw [Multiset.map_map]
    convert hc using 4
    simp
  rw [roots_multiset_prod_X_sub_C] at hc'
  obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hc'
  exact ⟨q, rfl⟩

variable {η₀ : K} {Rs : Poly ℚ → List (Poly ℚ)} {a B d R : Poly K}
  {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))}

theorem logPartB_roots_nil [Differential K]
    (hr : ∀ Rm, readMonic R = some Rm → (restQ (sqfreeQ Rm)).natDegree = 0)
    (h : logPartB η₀ Rs a B d R = some (logs, roots)) : roots = [] := by
  unfold logPartB at h
  split at h
  · cases h
  · rename_i Rm hRm
    simp only at h
    rw [if_pos (hr Rm hRm)] at h
    cases h; rfl

theorem logPartF_roots_nil [Differential K]
    (hr : ∀ Rm, readMonic R = some Rm → (restQ (sqfreeQ Rm)).natDegree = 0)
    (h : logPartF η₀ Rs a B d R = some (logs, roots)) : roots = [] := by
  unfold logPartF at h
  split at h
  · cases h
  · rename_i Rm hRm
    simp only at h
    rw [if_pos (hr Rm hRm)] at h
    cases h; rfl

theorem logPartT_roots_nil [Differential K] (fast : Bool) (tp : Poly K)
    (hr : ∀ Rm, readMonic R = some Rm → (restQ (sqfreeQ Rm)).natDegree = 0)
    (h : logPartT fast tp Rs a B d R = some (logs, roots)) : roots = [] := by
  unfold logPartT at h
  split at h
  · cases h
  · rename_i Rm hRm
    simp only at h
    rw [if_pos (hr Rm hRm)] at h
    cases h; rfl

end Bridge

section Stages
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

local notation "τ" => CompPoly.CPolynomial.toPoly

omit [ToRat K] in
/-- The run's Rothstein–Trager resultant on a `K₀`-log-form `f`, for either monomial `tp`: it
splits over `ιK(K₀)`. -/
theorem stage_resultant_k0 {K₀ : Type*} [Field K₀] (ιK : K₀ →+* K) (tp : Poly K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsK₀LogForm (Frac.C.comp ιK) f) :
    let qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
    ∃ rs : List K₀, C (τ (rtResultantF qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2)).leadingCoeff⁻¹ *
      τ (rtResultantF qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2) =
      (rs.map fun q : K₀ => (X - C (ιK q) : K[X])).prod := by
  intro qad
  letI dF : Differential (Frac K) := ⟨Frac.derivation tp⟩
  letI dR : Differential (RatFunc K) := ⟨monomialDerivation (algebraMap K[X] (RatFunc K) (τ tp))⟩
  set ghr := RatFn.hermiteReduceM tp f.1 with hghr
  obtain ⟨hfe, -, hred⟩ := hermiteReduceM_map (RingHom.id K) (fun _ => rfl) tp f.1
  obtain ⟨hh, hdn, -, -⟩ := residueInputsX_spec (RingHom.id K) (fun _ => rfl) tp f.1
  simp only [pm_idKL] at hfe hred hh hdn
  -- `f` in the model
  have hD : ∀ y : Frac K, Frac.toRFHom (y′) = (Frac.toRFHom y)′ := fun y => by
    show Frac.toRF (Frac.derivation tp y) = monomialDerivation _ (Frac.toRF y)
    rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF]
  have hm := IsK₀LogForm.map Frac.toRFHom hD hf
  have hc : Frac.toRFHom.comp (Frac.C.comp ιK) = (algebraMap K (RatFunc K)).comp ιK := by
    ext c
    show Frac.toRF (Frac.C (ιK c)) = _
    rw [Frac.toRF_C, RingHom.comp_apply, RatFunc.algebraMap_eq_C]
  rw [hc, Frac.toRFHom_apply, ← rm_idKL, hfe] at hm
  rw [hh] at hm
  have hq : IsK₀LogForm ((algebraMap K (RatFunc K)).comp ιK) (algebraMap K[X] (RatFunc K) (τ qad.1) +
      algebraMap K[X] (RatFunc K) (τ qad.2.1) / algebraMap K[X] (RatFunc K) (τ qad.2.2) +
      rm (RingHom.id K) ghr.2.2) := by
    have := hm.sub (IsK₀LogForm.deriv (ι := (algebraMap K (RatFunc K)).comp ιK) (rm (RingHom.id K) ghr.1))
    convert this using 1
    show _ = monomialDerivation _ _ + _ + _ - monomialDerivation _ _
    ring
  obtain ⟨rs, hrs⟩ := residue_criterion_k0 ιK (τ tp) hdn hred hq
  refine ⟨rs, ?_⟩
  rw [rtResultantF_eq, toPoly_rtResultantM' (τ tp) _ _ _ (Poly.toPoly_polyDM _ _)]
  exact hrs

omit [ToRat K] in
/-- The run's Rothstein–Trager resultant on a ℚ-log-form `f`, for either monomial `tp` (the
instance `ιK = algebraMap ℚ K` of `stage_resultant_k0`). -/
theorem stage_resultant_rat (tp : Poly K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation tp⟩; IsQLogForm f) :
    let qad := residueInputsX (RatFn.hermiteReduceM tp f.1).2.1
    ∃ rs : List ℚ, C (τ (rtResultantF qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2)).leadingCoeff⁻¹ *
      τ (rtResultantF qad.2.1 (Poly.polyDM tp qad.2.2) qad.2.2) =
      (rs.map fun q : ℚ => (X - C ((q : ℚ) : K) : K[X])).prod := by
  letI dF : Differential (Frac K) := ⟨Frac.derivation tp⟩
  obtain ⟨rs, hrs⟩ := stage_resultant_k0 (algebraMap ℚ K) tp f ((isK₀LogForm_ofQ' _ _).2 hf)
  exact ⟨rs, by rw [hrs]; simp only [eq_ratCast (algebraMap ℚ K)]⟩

/-- **B2-R3 (log).** `logStage` on a ℚ-log-form `f` emits no root sum (`Dt = η₀`, any `η₀`;
the signed-off text's no-new-constants hypothesis `hnc` was dropped, signed off 2026-11-10). -/
theorem logStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs roots p) : roots = [] := by
  have hr : ∀ Rm, readMonic (logInputs η₀ f).2.2.2 = some Rm →
      (restQ (sqfreeQ Rm)).natDegree = 0 := fun Rm hRm =>
    restQ_readMonic_nil hL _ Rm hRm (stage_resultant_rat (CompPoly.CPolynomial.C η₀) f hf)
  unfold logStage at h
  rw [logStageB_eq] at h
  split_ifs at h with hc
  split at h
  · rename_i r hF
    obtain ⟨logs', roots', p', rfl, hp, -, -⟩ := logStageFast_spec _ _ _ _ hF
    cases h
    exact logPartF_roots_nil hr hp
  · unfold logStageTail logStageTailH at h
    split at h
    · cases h
    · rename_i logs' roots' hp
      split_ifs at h
      split at h
      · cases h
      · cases h
        exact logPartB_roots_nil hr hp

/-- **B2-R3 (exp).** `expLogStage` on a ℚ-log-form `f` emits no root sum (`Dt = η₀·t`; `hnc`
dropped as for the log case). -/
theorem expLogStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {s : Finset ℤ}
    {a : ℤ → K} (h : expLogStage η₀ (fun R => [R]) f = .ok v₀ logs roots s a) : roots = [] := by
  have hrs := stage_resultant_rat (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X) f hf
  unfold expLogStage at h
  simp only at h
  split_ifs at h with hc
  split at h
  · rename_i r hr
    obtain ⟨logs', roots', s', a', rfl, hp, -, -⟩ := expLogTail_some _ _ _ _ _ hr
    cases h
    exact logPartT_roots_nil true _ (fun Rm hRm => restQ_readMonic_nil hL _ Rm hRm hrs) hp
  · split at h
    · rename_i r hr
      obtain ⟨logs', roots', s', a', rfl, hp, -, -⟩ := expLogTail_some _ _ _ _ _ hr
      cases h
      exact logPartT_roots_nil false _ (fun Rm hRm => restQ_readMonic_nil hL _ Rm hRm hrs) hp
    · cases h

end Stages

end

end Risch.QLog
