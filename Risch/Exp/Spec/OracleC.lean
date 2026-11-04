import Risch.Exp.Spec.OracleDefs

open Risch Risch.Exp Risch.Run Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.Exp.OracleSpec



/-! ### The roots over `ℚ` -/

section RootsQ
open CompPoly

lemma rts_spec (s : Multiset ℤ) (Rm : Poly ℚ)
    (hRm : CPolynomial.toPoly Rm = (s.map fun e : ℤ => X - C (e : ℚ)).prod)
    (h0 : (CPolynomial.toPoly Rm).eval 0 ≠ 0) :
    (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)).Nodup ∧
    (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)).length =
      (sqfreeQ Rm).natDegree ∧
    (∀ m ∈ (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)), m.den = 1) ∧
    ∀ e ∈ s, (e : ℚ) ∈ (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)) := by
  classical
  have hmonR : (CPolynomial.toPoly Rm).Monic := by
    rw [hRm]; exact monic_multiset_prod_of_monic _ _ fun e _ => monic_X_sub_C _
  have hR0' : CPolynomial.toPoly Rm ≠ 0 := hmonR.ne_zero
  have hR0 : Rm ≠ 0 := fun h => hR0' (by rw [h, CPolynomial.toPoly_zero])
  obtain ⟨hsq, -, h0q, hdvd, hpow⟩ := sqfreeQ_spec Rm hR0
  set P := CPolynomial.toPoly (sqfreeQ Rm) with hPdef
  have hP0 : P ≠ 0 := hsq.ne_zero
  have hdvdP : P ∣ CPolynomial.toPoly Rm := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨CPolynomial.toPoly c, by rw [hc, CPolynomial.toPoly_mul]⟩
  have hsplitR : (CPolynomial.toPoly Rm).Splits := by
    rw [hRm]
    refine Splits.multisetProd fun f hf => ?_
    obtain ⟨e, -, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have hsplit : P.Splits := hsplitR.of_dvd hR0' hdvdP
  have hrootsR : (CPolynomial.toPoly Rm).roots = s.map (fun e : ℤ => (e : ℚ)) := by
    rw [hRm, show (s.map fun e : ℤ => X - C (e : ℚ)) =
      (s.map (fun e : ℤ => (e : ℚ))).map (fun a => X - C a) by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
  have hroot : ∀ r : ℚ, P.IsRoot r ↔ r ∈ s.map (fun e : ℤ => (e : ℚ)) := by
    intro r
    rw [← hrootsR, mem_roots hR0']
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hdvdP
      rw [IsRoot, hc, eval_mul, h.eq_zero, zero_mul]
    · intro h
      have : (P ^ Rm.natDegree).IsRoot r := by
        obtain ⟨c, hc⟩ := hpow
        rw [IsRoot, hc, eval_mul, h.eq_zero, zero_mul]
      rw [IsRoot, eval_pow] at this
      exact eq_zero_of_pow_eq_zero this
  have hnod : P.roots.Nodup := nodup_roots ((PerfectField.separable_iff_squarefree).mpr hsq)
  have hdeg : (sqfreeQ Rm).natDegree = P.roots.toFinset.card := by
    rw [CPolynomial.natDegree_toPoly, ← hPdef, hsplit.natDegree_eq_card_roots,
      Multiset.toFinset_card_of_nodup hnod]
  have hmemR : ∀ r, r ∈ P.roots.toFinset ↔ P.IsRoot r := fun r => by
    rw [Multiset.mem_toFinset, mem_roots hP0]
  -- the list found
  set rts := (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)) with hrts
  have key : rts.Nodup ∧ (∀ r ∈ rts, P.IsRoot r) ∧ rts.length = (sqfreeQ Rm).natDegree ∧
      ∀ r, P.IsRoot r → r ∈ rts := by
    by_cases hf : (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree
    · rw [hrts, if_pos hf]
      have hn := Poly.nodup_fastRationalRoots (sqfreeQ Rm)
      have hm : ∀ r ∈ Poly.fastRationalRoots (sqfreeQ Rm), P.IsRoot r :=
        fun r h => Poly.mem_fastRationalRoots h
      refine ⟨hn, hm, hf, fun r hr => ?_⟩
      have hsub : (Poly.fastRationalRoots (sqfreeQ Rm)).toFinset ⊆ P.roots.toFinset :=
        fun r h => (hmemR r).mpr (hm r (List.mem_toFinset.mp h))
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hn, hf, hdeg])
      exact List.mem_toFinset.mp (heq ▸ (hmemR r).mpr hr)
    · rw [hrts, if_neg hf]
      have hn : (Poly.rationalRoots (sqfreeQ Rm)).Nodup := List.nodup_dedup _
      have hm : ∀ r ∈ Poly.rationalRoots (sqfreeQ Rm), P.IsRoot r :=
        fun r h => Poly.mem_rationalRoots h
      have h0P : P.eval 0 ≠ 0 := by
        rw [hPdef, ← CPolynomial.eval_toPoly]
        exact h0q (by rw [CPolynomial.eval_toPoly]; exact h0)
      have hall : ∀ r, P.IsRoot r → r ∈ Poly.rationalRoots (sqfreeQ Rm) :=
        fun r hr => Poly.mem_rationalRoots_of_eval_eq_zero h0P hr
      refine ⟨hn, hm, ?_, hall⟩
      have heq : (Poly.rationalRoots (sqfreeQ Rm)).toFinset = P.roots.toFinset := by
        ext r; rw [List.mem_toFinset, hmemR]; exact ⟨hm r, hall r⟩
      rw [← List.toFinset_card_of_nodup hn, heq, hdeg]
  obtain ⟨hn, hm, hl, hall⟩ := key
  refine ⟨hn, hl, fun m hmr => ?_, fun e he => hall _ ((hroot _).mpr
    (Multiset.mem_map_of_mem _ he))⟩
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.mp ((hroot m).mp (hm m hmr))
  exact Rat.den_intCast e

end RootsQ

/-! ### The model: valuations in `k(t)` -/

section Model

variable {k : Type*} [Field k] [Differential k]

open WithZero

local notation "𝒟" η => Differential.implicitDeriv η
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "ι" => algebraMap k[X] (RatFunc k)

lemma val_intCast_le {p : k[X]} (hp : Irreducible p) (e : ℤ) :
    valuationAt hp (e : RatFunc k) ≤ 1 := by
  rw [← map_intCast (algebraMap k[X] (RatFunc k)) e]
  exact valuation_algebraMap_le_one hp _

lemma val_logDeriv_le_of_special (η : k[X]) {p : k[X]} (hp : Irreducible p)
    (hs : p ∣ (𝒟 η) p) : valuationAt hp ((Δ η) (ι p) / ι p) ≤ 1 := by
  obtain ⟨w, hw⟩ := hs
  have hP : ι p ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  rw [monomialDerivation_ι, hw, map_mul, mul_div_cancel_left₀ _ hP]
  exact valuation_algebraMap_le_one hp _

lemma val_logDeriv_le_exp (η : k[X]) {p : k[X]} (hp : Irreducible p) :
    valuationAt hp ((Δ η) (ι p) / ι p) ≤ exp (1 : ℤ) := by
  rw [map_div₀, monomialDerivation_ι, valuation_algebraMap_self hp, div_eq_mul_inv, ← exp_neg,
    neg_neg]
  calc valuationAt hp (ι ((𝒟 η) p)) * exp (1 : ℤ) ≤ 1 * exp (1 : ℤ) :=
        mul_le_mul' (valuation_algebraMap_le_one hp _) le_rfl
    _ = exp 1 := one_mul _

lemma val_mul_logDeriv_le (η : k[X]) {p : k[X]} (hp : Irreducible p) (e : ℤ) :
    valuationAt hp ((e : RatFunc k) * ((Δ η) (ι p) / ι p)) ≤ exp (1 : ℤ) := by
  rw [map_mul]
  calc valuationAt hp (e : RatFunc k) * valuationAt hp ((Δ η) (ι p) / ι p)
      ≤ 1 * exp (1 : ℤ) := mul_le_mul' (val_intCast_le hp e) (val_logDeriv_le_exp η hp)
    _ = exp 1 := one_mul _

/-- **Poles of a logarithmic derivative**: at an irreducible factor `p` of the reduced
denominator, `p` is normal and simple. -/
theorem model_normal_simple (η N D : k[X]) (hcop : IsCoprime N D) {u : RatFunc k} (hu : u ≠ 0)
    (hx : ι N / ι D = (Δ η) u / u) (hD0 : D ≠ 0) {p : k[X]} (hp : Irreducible p) (hpD : p ∣ D) :
    ¬ p ∣ (𝒟 η) p ∧ ¬ p * p ∣ D := by
  set ν := valuationAt hp
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hu
  have hlog := valuation_logDeriv_sub_le_one hp η hu he
  rw [← hx] at hlog
  set x := ι N / ι D
  have hD' : ι D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hxD : x * ι D = ι N := div_mul_cancel₀ _ hD'
  have hpN : ¬ p ∣ N := fun h => hp.not_isUnit (hcop.isUnit_of_dvd' h hpD)
  have hνN : ν (ι N) = 1 := (valuation_algebraMap_eq_one_iff hp N).mpr hpN
  have hνD : ν (ι D) < 1 := (valuation_algebraMap_lt_one_iff hp D).mpr hpD
  have hxe : x = (x - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) +
      (e : RatFunc k) * ((Δ η) (ι p) / ι p) := by ring
  constructor
  · intro hs
    have h1 : ν x ≤ 1 := by
      rw [hxe]
      refine (Valuation.map_add _ _ _).trans (max_le hlog ?_)
      rw [map_mul]
      exact mul_le_one' (val_intCast_le hp e) (val_logDeriv_le_of_special η hp hs)
    have : ν (ι N) < 1 := by
      rw [← hxD, map_mul]
      calc ν x * ν (ι D) ≤ 1 * ν (ι D) := mul_le_mul' h1 le_rfl
        _ = ν (ι D) := one_mul _
        _ < 1 := hνD
    exact absurd hνN this.ne
  · rintro ⟨w, hw⟩
    have h1 : ν x ≤ exp (1 : ℤ) := by
      rw [hxe]
      refine (Valuation.map_add _ _ _).trans (max_le (hlog.trans ?_) (val_mul_logDeriv_le η hp e))
      exact (exp_zero (M := ℤ)).symm.le.trans (exp_le_exp.mpr (by norm_num))
    have h2 : ν (ι D) ≤ exp (-2 : ℤ) := by
      simp only [hw, map_mul]
      rw [show ν (ι p) = exp (-1) from valuation_algebraMap_self hp]
      calc exp (-1 : ℤ) * exp (-1) * ν (ι w) ≤ exp (-1 : ℤ) * exp (-1) * 1 :=
            mul_le_mul' le_rfl (valuation_algebraMap_le_one hp w)
        _ = exp (-2) := by rw [mul_one, ← exp_add]; norm_num
    have : ν (ι N) < 1 := by
      rw [← hxD, map_mul]
      calc ν x * ν (ι D) ≤ exp (1 : ℤ) * exp (-2) := mul_le_mul' h1 h2
        _ = exp (-1) := by rw [← exp_add]; norm_num
        _ < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num)
    exact absurd hνN this.ne

/-- **Residues of a logarithmic derivative** are integers: the order `e` of `u` at `p`. -/
theorem model_residue (η N D : k[X]) {u : RatFunc k} (hu : u ≠ 0)
    (hx : ι N / ι D = (Δ η) u / u) {p w : k[X]} (hp : Irreducible p) (hdw : D = p * w)
    (hw : ¬ p ∣ w) :
    ∃ e : ℤ, valuationAt hp u = exp (-e) ∧ p ∣ N % D - C (e : k) * (𝒟 η) D := by
  have hD0 : D ≠ 0 := by
    rw [hdw]; exact mul_ne_zero hp.ne_zero (fun h => hw (h ▸ dvd_zero p))
  obtain ⟨e, he⟩ := exists_valuation_eq_exp hp hu
  refine ⟨e, he, ?_⟩
  have hlog := valuation_logDeriv_sub_le_one hp η hu he
  rw [← hx] at hlog
  rw [← valuation_sub_logDeriv_le_one_iff hp η (N % D) D w hdw hw (e : k)]
  have hD' : ι D ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hsplit : ι (N % D) / ι D = ι N / ι D - ι (N / D) := by
    have hN : ι N = ι D * ι (N / D) + ι (N % D) := by
      rw [← map_mul, ← map_add, EuclideanDomain.div_add_mod]
    rw [hN]
    field_simp
    ring
  rw [hsplit, map_intCast,
    show ι N / ι D - ι (N / D) - (e : RatFunc k) * ((Δ η) (ι p) / ι p) =
      (ι N / ι D - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) - ι (N / D) by ring]
  exact (Valuation.map_sub _ _ _).trans (max_le hlog (valuation_algebraMap_le_one hp _))

/-- From normal simple factors, `d` is normal. -/
theorem model_isNormal (η D : k[X]) (hD0 : D ≠ 0)
    (h : ∀ p, Irreducible p → p ∣ D → ¬ p ∣ (𝒟 η) p ∧ ¬ p * p ∣ D) : IsNormalPoly η D := by
  refine isCoprime_of_irreducible_dvd (fun h0 => hD0 h0.1) fun z hz hzD hzDD => ?_
  obtain ⟨hn, hsq⟩ := h z hz hzD
  obtain ⟨w, hw⟩ := hzD
  have hzw : ¬ z ∣ w := fun ⟨y, hy⟩ => hsq ⟨y, by rw [hw, hy, mul_assoc]⟩
  rw [hw, implicitDeriv_mul] at hzDD
  have : z ∣ w * (𝒟 η) z := (dvd_add_right (dvd_mul_right z _)).mp hzDD
  rcases hz.prime.dvd_or_dvd this with h1 | h1
  · exact hzw h1
  · exact hn h1

/-- **Integer residues make the monic RT resultant a product over `ℤ`**, and every integer
residue at a factor of `d` is among its roots. -/
theorem model_rt_int [CharZero k] (η A D : k[X]) (hd : IsNormalPoly η D)
    (hres : ∀ p, Irreducible p → p ∣ D → ∃ e : ℤ, p ∣ A - C (e : k) * (𝒟 η) D) :
    ∃ s : Multiset ℤ,
      C (monoRTResultant η A D).leadingCoeff⁻¹ * monoRTResultant η A D =
        (s.map fun e : ℤ => X - C (e : k)).prod ∧
      ∀ p, Irreducible p → p ∣ D → ∀ e : ℤ, p ∣ A - C (e : k) * (𝒟 η) D → e ∈ s := by
  classical
  set K' := D.SplittingField
  have hs : (D.map (algebraMap k K')).Splits := SplittingField.splits D
  set roots := (D.map (algebraMap k K')).roots with hroots
  have hD0 : D ≠ 0 := hd.ne_zero
  have hinj : Function.Injective (algebraMap k K') := (algebraMap k K').injective
  have hc : ∀ β ∈ roots, ∃ e : ℤ, aeval β A = algebraMap k K' (e : k) * aeval β ((𝒟 η) D) := by
    intro β hβ
    have hroot : aeval β D = 0 := by
      have := (mem_roots'.mp hβ).2
      rwa [IsRoot, eval_map, ← aeval_def] at this
    have hint : IsIntegral k β := Algebra.IsIntegral.isIntegral β
    obtain ⟨e, he⟩ := hres _ (minpoly.irreducible hint) (minpoly.dvd k β hroot)
    refine ⟨e, ?_⟩
    obtain ⟨w, hw⟩ := he
    have := congrArg (aeval β) hw
    rw [map_mul, minpoly.aeval, zero_mul, map_sub, map_mul, aeval_C, sub_eq_zero] at this
    exact this
  let ef : K' → ℤ := fun β => if h : β ∈ roots then Classical.choose (hc β h) else 0
  have hef : ∀ β ∈ roots, aeval β A = algebraMap k K' (ef β : k) * aeval β ((𝒟 η) D) :=
    fun β hβ => by simp only [ef, hβ, ↓reduceDIte]; exact Classical.choose_spec (hc β hβ)
  set μ : K' := algebraMap k K' D.leadingCoeff ^ (rtPoly η A D).natDegree *
    (roots.map fun β => -aeval β ((𝒟 η) D)).prod
  have hμ : μ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · rw [map_ne_zero_iff _ hinj, leadingCoeff_ne_zero]
      exact hD0
    · refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨β, hβ, h⟩ := Multiset.mem_map.mp h0
      exact aeval_deriv_ne_zero_of_root hd hβ (neg_eq_zero.mp h)
  set Q : k[X] := ((roots.map ef).map fun e : ℤ => X - C (e : k)).prod with hQdef
  have hQ : Q.map (algebraMap k K') =
      (roots.map fun β => X - C (algebraMap k K' (ef β : k))).prod := by
    rw [hQdef, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp
  have hmap : (monoRTResultant η A D).map (algebraMap k K') = C μ * Q.map (algebraMap k K') := by
    have hfac : (roots.map fun β => C (aeval β A) - X * C (aeval β ((𝒟 η) D))) =
        roots.map fun β => C (-aeval β ((𝒟 η) D)) * (X - C (algebraMap k K' (ef β : k))) :=
      Multiset.map_congr rfl fun β hβ => by
        rw [hef β hβ, C_mul, C_neg]; ring
    have hC : (roots.map fun β => (C (-aeval β ((𝒟 η) D)) : K'[X])).prod =
        C ((roots.map fun β => -aeval β ((𝒟 η) D)).prod) := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    rw [map_monoRTResultant η A D hs, hQ, hfac, Multiset.prod_map_mul, hC, ← mul_assoc, ← C_mul]
  have hQmon : Q.Monic := monic_multiset_prod_of_monic _ _ fun e _ => monic_X_sub_C _
  have hlc : algebraMap k K' (monoRTResultant η A D).leadingCoeff = μ := by
    rw [← leadingCoeff_map_of_injective hinj, hmap, leadingCoeff_mul, leadingCoeff_C,
      (hQmon.map _).leadingCoeff, mul_one]
  refine ⟨roots.map ef, ?_, ?_⟩
  · apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_mul, map_C, map_inv₀, hlc, hmap, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ,
      C_1, one_mul]
  · intro p hp hpD e he
    have hqs : (p.map (algebraMap k K')).Splits :=
      hs.of_dvd ((Polynomial.map_ne_zero_iff hinj).mpr hD0) (Polynomial.map_dvd _ hpD)
    have hdeg : (p.map (algebraMap k K')).roots ≠ 0 := by
      intro h0
      have := hqs.natDegree_eq_card_roots
      rw [h0, Multiset.card_zero, natDegree_map] at this
      exact hp.not_isUnit (isUnit_iff_degree_eq_zero.mpr (degree_eq_natDegree hp.ne_zero ▸ by
        rw [this]; rfl))
    obtain ⟨β, hβp⟩ := Multiset.exists_mem_of_ne_zero hdeg
    rw [mem_roots_map_of_injective hinj hp.ne_zero] at hβp
    have hβd : β ∈ roots := by
      rw [hroots, mem_roots_map_of_injective hinj hD0]
      obtain ⟨w, rfl⟩ := hpD
      rw [eval₂_mul, hβp, zero_mul]
    have hroot : aeval β p = 0 := by rwa [aeval_def]
    have h1 : aeval β A = algebraMap k K' (e : k) * aeval β ((𝒟 η) D) := by
      obtain ⟨w, hw⟩ := he
      have := congrArg (aeval β) hw
      rw [map_mul, hroot, zero_mul, map_sub, map_mul, aeval_C, sub_eq_zero] at this
      exact this
    have hDβ := aeval_deriv_ne_zero_of_root hd hβd
    have h3 : algebraMap k K' (e : k) = algebraMap k K' (ef β : k) :=
      mul_right_cancel₀ hDβ (h1.symm.trans (hef β hβd))
    have h4 : e = ef β := Int.cast_injective (hinj h3)
    exact Multiset.mem_map.mpr ⟨β, hβd, h4.symm⟩

/-- The factor `gcd(d, a − m·Dd)`, normalized. -/
noncomputable def gU [CharZero k] [DecidableEq k] (η D A : k[X]) (m : ℚ) : k[X] :=
  normalize (EuclideanDomain.gcd D (A - C (m : k) * (𝒟 η) D))

lemma gU_dvd [CharZero k] [DecidableEq k] (η D A : k[X]) (m : ℚ) : gU η D A m ∣ D :=
  (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left _ _)

lemma dvd_gU_iff [CharZero k] [DecidableEq k] (η D A : k[X]) (m : ℚ) (p : k[X]) :
    p ∣ gU η D A m ↔ p ∣ D ∧ p ∣ A - C (m : k) * (𝒟 η) D := by
  rw [gU, dvd_normalize_iff]
  exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
    h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩, fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

lemma gU_ne_zero [CharZero k] [DecidableEq k] (η D A : k[X]) (hD0 : D ≠ 0) (m : ℚ) : gU η D A m ≠ 0 := by
  rw [gU, Ne, normalize_eq_zero]
  exact fun h => hD0 (EuclideanDomain.gcd_eq_zero_iff.mp h).1

lemma val_gU_of_dvd [CharZero k] [DecidableEq k] (η D A : k[X]) {p : k[X]} (hp : Irreducible p)
    (hsq : ¬ p * p ∣ D) (m : ℚ) (h : p ∣ gU η D A m) :
    valuationAt hp (ι (gU η D A m)) = exp (-1 : ℤ) := by
  obtain ⟨w, hw⟩ := h
  have hpw : ¬ p ∣ w := fun ⟨y, hy⟩ => hsq (dvd_trans (⟨y, by rw [hw, hy, mul_assoc]⟩ :
    p * p ∣ gU η D A m) (gU_dvd η D A m))
  rw [hw, map_mul, map_mul, valuation_algebraMap_self hp,
    (valuation_algebraMap_eq_one_iff hp w).mpr hpw, mul_one]

/-- **The log-derivative candidate removes every pole.** -/
theorem model_strip [CharZero k] [DecidableEq k] (η N D : k[X]) (hcop : IsCoprime N D) (hD0 : D ≠ 0)
    {u : RatFunc k} (hu : u ≠ 0) (hx : ι N / ι D = (Δ η) u / u)
    (rts : List ℚ) (hnd : rts.Nodup)
    (hin : ∀ p, Irreducible p → p ∣ D → ∀ e : ℤ, p ∣ N % D - C (e : k) * (𝒟 η) D →
      (e : ℚ) ∈ rts) :
    (rts.map fun m => ι (gU η D (N % D) m) ^ m.num).prod ≠ 0 ∧
      ∃ P : k[X], ι N / ι D - (Δ η) (rts.map fun m => ι (gU η D (N % D) m) ^ m.num).prod /
        (rts.map fun m => ι (gU η D (N % D) m) ^ m.num).prod = ι P := by
  classical
  set A := N % D
  set u₁ := (rts.map fun m => ι (gU η D A m) ^ m.num).prod with hu₁def
  have hns := fun p (hp : Irreducible p) (hpD : p ∣ D) => model_normal_simple η N D hcop hu hx hD0 hp hpD
  have hnorm : IsNormalPoly η D := model_isNormal η D hD0 hns
  have hu₁ : u₁ ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨m, -, hm⟩ := List.mem_map.mp h0
    exact zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (gU_ne_zero η D A hD0 m)) hm
  refine ⟨hu₁, ⟨_, eq_algebraMap_num_of_valuation_le_one fun p hp => ?_⟩⟩
  have hνu₁ : valuationAt hp u₁ =
      (rts.map fun m => valuationAt hp (ι (gU η D A m)) ^ m.num).prod := by
    rw [hu₁def, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_zpow₀]
  by_cases hpD : p ∣ D
  · obtain ⟨hn, hsq⟩ := hns p hp hpD
    obtain ⟨w, hw⟩ := hpD
    have hpw : ¬ p ∣ w := fun ⟨y, hy⟩ => hsq ⟨y, by rw [hw, hy, mul_assoc]⟩
    obtain ⟨e, he, hdvd⟩ := model_residue η N D hu hx hp hw hpw
    have heR := hin p hp ⟨w, hw⟩ e hdvd
    -- `p ∣ gU m` exactly for `m = e`
    have hiff : ∀ m : ℚ, p ∣ gU η D A m ↔ m = e := by
      intro m
      rw [dvd_gU_iff]
      constructor
      · rintro ⟨-, h1⟩
        by_contra hne
        have h2 : p ∣ C ((e : k) - (m : k)) * (𝒟 η) D := by
          have := dvd_sub h1 hdvd
          rw [show A - C (m : k) * (𝒟 η) D - (A - C (e : k) * (𝒟 η) D) =
            C ((e : k) - (m : k)) * (𝒟 η) D by rw [C_sub]; ring] at this
          exact this
        have hne' : (e : k) - (m : k) ≠ 0 := by
          rw [sub_ne_zero]
          intro h
          apply hne
          apply Rat.cast_injective (α := k)
          rw [← h, Rat.cast_intCast]
        have hu' : IsUnit (C ((e : k) - (m : k))) := isUnit_C.mpr (IsUnit.mk0 _ hne')
        exact hp.not_isUnit (hnorm.isUnit_of_dvd' ⟨w, hw⟩ ((hu'.dvd_mul_left).mp h2))
      · rintro rfl
        exact ⟨⟨w, hw⟩, by rw [Rat.cast_intCast]; exact hdvd⟩
    have hν₁ : valuationAt hp u₁ = exp (-e) := by
      rw [hνu₁]
      have : (rts.map fun m => valuationAt hp (ι (gU η D A m)) ^ m.num) =
          rts.map fun m => if m = (e : ℚ) then exp (-1 : ℤ) ^ m.num else 1 := by
        refine List.map_congr_left fun m _ => ?_
        by_cases hm : m = (e : ℚ)
        · rw [val_gU_of_dvd η D A hp (hw ▸ hsq) m ((hiff m).mpr hm), if_pos hm]
        · rw [(valuation_algebraMap_eq_one_iff hp _).mpr (fun h => hm ((hiff m).mp h)),
            if_neg hm, one_zpow]
      rw [this, ← List.prod_toFinset _ hnd, Finset.prod_ite_eq', if_pos (List.mem_toFinset.mpr heR),
        Rat.num_intCast, ← exp_zsmul, smul_eq_mul, mul_neg_one]
    have hlog₁ := valuation_logDeriv_sub_le_one hp η hu₁ hν₁
    have hlog := valuation_logDeriv_sub_le_one hp η hu he
    rw [← hx] at hlog
    rw [show ι N / ι D - (Δ η) u₁ / u₁ =
      (ι N / ι D - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) -
        ((Δ η) u₁ / u₁ - (e : RatFunc k) * ((Δ η) (ι p) / ι p)) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hlog hlog₁)
  · have hν₁ : valuationAt hp u₁ = exp (-(0 : ℤ)) := by
      rw [hνu₁, neg_zero, exp_zero]
      refine List.prod_eq_one fun v hv => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
      rw [(valuation_algebraMap_eq_one_iff hp _).mpr (fun h => hpD (h.trans (gU_dvd η D A m))),
        one_zpow]
    have hlog₁ := valuation_logDeriv_sub_le_one hp η hu₁ hν₁
    rw [Int.cast_zero, zero_mul, sub_zero] at hlog₁
    have hx1 : valuationAt hp (ι N / ι D) ≤ 1 := by
      rw [map_div₀, (valuation_algebraMap_eq_one_iff hp D).mpr hpD, div_one]
      exact valuation_algebraMap_le_one hp N
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 hlog₁)

end Model

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]


section Helpers
open CompPoly

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

lemma toRF_eq_div (f : Frac K) :
    Frac.toRF f = ι (CPolynomial.toPoly f.1.num) / ι (CPolynomial.toPoly f.1.den) := rfl

lemma isCoprime_num_den (f : Frac K) :
    IsCoprime (CPolynomial.toPoly f.1.num) (CPolynomial.toPoly f.1.den) :=
  Poly.isCoprime_of_gcdMonic_eq_one f.2.2

lemma monic_den (f : Frac K) : (CPolynomial.toPoly f.1.den).Monic :=
  (CPolynomial.monic_toPoly_iff _).mp f.2.1

lemma num_den_eq_of_toRF {f : Frac K} {P Q : Poly K}
    (h : Frac.toRF f = ι (CPolynomial.toPoly P) / ι (CPolynomial.toPoly Q))
    (hc : IsCoprime (CPolynomial.toPoly P) (CPolynomial.toPoly Q))
    (hm : (CPolynomial.toPoly Q).Monic) : f.1.num = P ∧ f.1.den = Q := by
  obtain ⟨h1, h2⟩ := Risch.num_denom_div_of_isCoprime hc hm
  obtain ⟨h3, h4⟩ := Risch.num_denom_div_of_isCoprime (isCoprime_num_den f) (monic_den f)
  rw [← toRF_eq_div, h] at h3 h4
  exact ⟨CPolynomial.toPoly_injective (h3.symm.trans h1),
    CPolynomial.toPoly_injective (h4.symm.trans h2)⟩

lemma asPoly_spec {f : Frac K} {r : Poly K} (h : asPoly f = some r) : f = ofP r := by
  unfold asPoly at h
  split_ifs at h with hd
  cases h
  apply Frac.toRF_injective
  rw [toRF_ofP, toRF_eq_div, hd, CPolynomial.toPoly_one, map_one, div_one]

lemma asPoly_isSome {f : Frac K} {P : Polynomial K} (h : Frac.toRF f = ι P) :
    (asPoly f).isSome := by
  have h1 : CPolynomial.toPoly (CPolynomial.ringEquiv.symm P : Poly K) = P := by
    rw [← CPolynomial.ringEquiv_apply, RingEquiv.apply_symm_apply]
  have hc : IsCoprime (CPolynomial.toPoly (CPolynomial.ringEquiv.symm P : Poly K))
      (CPolynomial.toPoly (1 : Poly K)) := by
    rw [CPolynomial.toPoly_one]; exact isCoprime_one_right
  have := (num_den_eq_of_toRF (f := f) (P := CPolynomial.ringEquiv.symm P) (Q := 1) (by
    rw [h, CPolynomial.toPoly_one, map_one, div_one, h1]) hc
    (by rw [CPolynomial.toPoly_one]; exact monic_one)).2
  unfold asPoly
  rw [if_pos this]; rfl

lemma ofP_gcdU_ne_zero {d : Poly K} (hd : d ≠ 0) (q : Poly K) :
    ofP (CPolynomial.gcdU d q) ≠ 0 := by
  intro h
  have := congrArg Frac.toRF h
  rw [toRF_ofP, Frac.toRF_zero, CPolynomial.gcdU_eq,
    CPolynomial.gcdMonic_toPoly_eq_normalize_gcd] at this
  have h0 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp this
  rw [normalize_eq_zero] at h0
  exact hd (CPolynomial.toPoly_injective ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1.trans
    CPolynomial.toPoly_zero.symm))

lemma foldl_ne_zero (F : ℚ → Frac K) (hF : ∀ m, F m ≠ 0) :
    ∀ (l : List ℚ) (acc : Frac K), acc ≠ 0 →
      l.foldl (fun acc (m : ℚ) => acc * F m ^ m.num) acc ≠ 0
  | [], _, h => h
  | m :: l, _, h => foldl_ne_zero F hF l _ (mul_ne_zero h (zpow_ne_zero _ (hF m)))

lemma add_C_rep (f : Frac K) (c : K) :
    (f + Frac.C c).1.num = f.1.num + CPolynomial.C c * f.1.den ∧
      (f + Frac.C c).1.den = f.1.den := by
  apply num_den_eq_of_toRF _ _ (monic_den f)
  · rw [Frac.toRF_add, Frac.toRF_C, toRF_eq_div, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
      CPolynomial.C_toPoly, map_add, map_mul, RatFunc.algebraMap_C]
    have : ι (CPolynomial.toPoly f.1.den) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (monic_den f).ne_zero
    field_simp
  · rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.C_toPoly]
    exact (isCoprime_num_den f).add_mul_right_left _

lemma modU_add_C (f : Frac K) (c : K) :
    CPolynomial.modU (f.1.num + CPolynomial.C c * f.1.den) f.1.den =
      CPolynomial.modU f.1.num f.1.den := by
  apply CPolynomial.toPoly_injective
  rw [CPolynomial.modU_toPoly _ _ f.1.den_ne_zero, CPolynomial.modU_toPoly _ _ f.1.den_ne_zero,
    ← Polynomial.modByMonic_eq_mod _ (monic_den f), ← Polynomial.modByMonic_eq_mod _ (monic_den f)]
  apply Polynomial.modByMonic_eq_of_dvd_sub (monic_den f)
  rw [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, add_sub_cancel_left]
  exact dvd_mul_left _ _

lemma asPoly_add_C (f : Frac K) (c : K) :
    asPoly (f + Frac.C c) = (asPoly f).map (· + CPolynomial.C c) := by
  obtain ⟨h1, h2⟩ := add_C_rep f c
  unfold asPoly
  rw [h2]
  split_ifs with hd
  · rw [h1, hd, mul_one]; rfl
  · rfl

lemma readMonic_of_rat (hL : ToRatLawful K) (R : Poly K) (Q : Polynomial ℚ)
    (hQ : Polynomial.C R.leadingCoeff⁻¹ * CPolynomial.toPoly R = Q.map (algebraMap ℚ K)) :
    ∃ Rm, readMonic R = some Rm ∧ CPolynomial.toPoly Rm = Q := by
  have hcoef : ∀ i, R.coeff i / R.leadingCoeff = ((Q.coeff i : ℚ) : K) := fun i => by
    have := congrArg (fun P => Polynomial.coeff P i) hQ
    simp only [coeff_C_mul, coeff_map] at this
    rw [CPolynomial.coeff_toPoly, div_eq_inv_mul, this]
    rfl
  have hsome : (readMonic R).isSome := by
    unfold readMonic
    dsimp only
    rw [if_neg]
    · rfl
    rw [Bool.not_eq_true, List.any_eq_false]
    intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    rw [hcoef, hL.2]
    simp
  obtain ⟨Rm, hRm⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨Rm, hRm, ?_⟩
  have h1 := congrArg CPolynomial.toPoly (readMonic_spec hL.1 R Rm hRm)
  rw [toPoly_toK, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hQ,
    show (Rat.castHom K : ℚ →+* K) = algebraMap ℚ K from RingHom.ext_rat _ _] at h1
  exact Polynomial.map_injective _ (algebraMap ℚ K).injective h1

end Helpers

lemma tail_some (tp : Poly K) (α : Frac K) {o : Option (Frac K)} {z : Frac K} {r : Poly K}
    (h : (match o with
      | none => some none
      | some z₁ =>
        match asPoly (α - Frac.derivation tp z₁ / z₁) with
        | some r => some (some (z₁, r))
        | none => none) = some (some (z, r))) :
    o = some z ∧ α - Frac.derivation tp z / z = ofP r := by
  cases o with
  | none => cases h
  | some z' =>
    dsimp only at h
    split at h
    · rename_i r' hr'
      cases h
      exact ⟨rfl, asPoly_spec hr'⟩
    · cases h

lemma tail_add_C (tp : Poly K) (α : Frac K) (c : K) (o : Option (Frac K)) :
    (match o with
      | none => some none
      | some z₁ =>
        match asPoly (α + Frac.C c - Frac.derivation tp z₁ / z₁) with
        | some r => some (some (z₁, r))
        | none => none) =
    (match o with
      | none => some none
      | some z₁ =>
        match asPoly (α - Frac.derivation tp z₁ / z₁) with
        | some r => some (some (z₁, r))
        | none => none).map (Option.map fun (zr : Frac K × Poly K) => (zr.1, zr.2 + CompPoly.CPolynomial.C c)) := by
  cases o with
  | none => rfl
  | some z =>
    dsimp only
    have : α + Frac.C c - (Frac.derivation tp) z / z =
        (α - (Frac.derivation tp) z / z) + Frac.C c := by ring
    rw [this, asPoly_add_C]
    cases asPoly (α - (Frac.derivation tp) z / z) <;> rfl

/-- `stripG`'s answer: `z₁ ≠ 0` and `α − Dz₁/z₁ = r`. -/
theorem stripG_some (tp : Poly K) {α z₁ : Frac K} {r : Poly K}
    (h : stripG tp α = some (some (z₁, r))) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    z₁ ≠ 0 ∧ α - z₁′ / z₁ = ofP r := by
  unfold stripG at h
  dsimp only at h
  by_cases h1 : 0 < (CompPoly.CPolynomial.gcdU α.1.den (Poly.polyDM tp α.1.den)).natDegree
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  obtain ⟨hz, hr⟩ := tail_some tp α h
  refine ⟨?_, hr⟩
  split_ifs at hz
  · cases hz; exact one_ne_zero
  · split at hz
    · cases hz
    · split_ifs at hz <;> cases hz <;>
      exact foldl_ne_zero _ (fun m => ofP_gcdU_ne_zero α.1.den_ne_zero _) _ _ one_ne_zero

/-- Adding a constant of `K` shifts only the remainder. -/
theorem stripG_add_C (tp : Poly K) (α : Frac K) (c : K) :
    stripG tp (α + Frac.C c) =
      (stripG tp α).map (Option.map fun zr => (zr.1, zr.2 + CompPoly.CPolynomial.C c)) := by
  obtain ⟨h1, h2⟩ := add_C_rep α c
  unfold stripG
  dsimp only
  rw [h1, h2, modU_add_C]
  by_cases hg : 0 < (CompPoly.CPolynomial.gcdU α.1.den (Poly.polyDM tp α.1.den)).natDegree
  · rw [if_pos hg, if_pos hg]; rfl
  · rw [if_neg hg, if_neg hg]
    exact tail_add_C tp α c _

section Assembly
open CompPoly

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)

lemma toRF_deriv (tp : Poly K) (f : Frac K) :
    Frac.toRF (Frac.derivation tp f) =
      monomialDerivation (ι (CPolynomial.toPoly tp)) (Frac.toRF f) :=
  Frac.toRF_derivation tp f

lemma toRF_foldl (G : ℚ → Poly K) :
    ∀ (l : List ℚ) (acc : Frac K),
      Frac.toRF (l.foldl (fun acc (m : ℚ) => acc * ofP (G m) ^ m.num) acc) =
        Frac.toRF acc * (l.map fun m => ι (CPolynomial.toPoly (G m)) ^ m.num).prod
  | [], acc => by simp
  | m :: l, acc => by
    rw [List.foldl_cons, toRF_foldl G l, List.map_cons, List.prod_cons, ← Frac.toRFHom_apply,
      map_mul, map_zpow₀, Frac.toRFHom_apply, Frac.toRFHom_apply, toRF_ofP, mul_assoc]

lemma tail_isSome (tp : Poly K) (α z : Frac K)
    (hz : (asPoly (α - Frac.derivation tp z / z)).isSome) :
    ∃ w, (match some z with
      | none => some none
      | some z₁ =>
        match asPoly (α - Frac.derivation tp z₁ / z₁) with
        | some r => some (some (z₁, r))
        | none => none) = some (some w) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hz
  exact ⟨(z, r), by dsimp only; rw [hr]⟩

lemma gcd_natDegree_eq_zero {d B : Poly K}
    (h : IsCoprime (CPolynomial.toPoly d) (CPolynomial.toPoly B)) :
    (CPolynomial.gcdU d B).natDegree = 0 := by
  rw [CPolynomial.natDegree_toPoly, CPolynomial.gcdU_eq,
    CPolynomial.gcdMonic_toPoly_eq_normalize_gcd]
  apply Polynomial.natDegree_eq_zero_of_isUnit
  have hu : IsUnit (EuclideanDomain.gcd (CPolynomial.toPoly d) (CPolynomial.toPoly B)) :=
    h.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  exact (normalize_associated _).symm.isUnit hu

/-- **The main step**: a logarithmic derivative passes every check of `stripG`. -/
theorem stripG_of_logDeriv (hL : ToRatLawful K) (tp : Poly K) {α z : Frac K} (hz : z ≠ 0)
    (hα : α = Frac.derivation tp z / z) : ∃ w, stripG tp α = some (some w) := by
  classical
  set η := CPolynomial.toPoly tp
  set N := CPolynomial.toPoly α.1.num
  set D := CPolynomial.toPoly α.1.den
  set u := Frac.toRF z
  have hu : u ≠ 0 := fun h => hz (Frac.toRF_injective (h.trans Frac.toRF_zero.symm))
  have hcop : IsCoprime N D := isCoprime_num_den α
  have hmon : D.Monic := monic_den α
  have hD0 : D ≠ 0 := hmon.ne_zero
  have hx : ι N / ι D = monomialDerivation (ι η) u / u := by
    rw [← toRF_eq_div, hα, Frac.toRF_div, toRF_deriv]
  have hns := fun p (hp : Irreducible p) (hpD : p ∣ D) =>
    model_normal_simple η N D hcop hu hx hD0 hp hpD
  have hnorm : IsNormalPoly η D := model_isNormal η D hD0 hns
  have hDd : CPolynomial.toPoly (Poly.polyDM tp α.1.den) = (Differential.implicitDeriv η) D :=
    Poly.toPoly_polyDM _ _
  have hgcd : ¬ 0 < (CPolynomial.gcdU α.1.den (Poly.polyDM tp α.1.den)).natDegree := by
    rw [gcd_natDegree_eq_zero (by rw [hDd]; exact hnorm)]; exact lt_irrefl 0
  unfold stripG
  dsimp only
  rw [if_neg hgcd]
  by_cases hdeg : α.1.den.natDegree = 0
  · rw [if_pos hdeg]
    apply tail_isSome
    have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon
      (by rw [← CPolynomial.natDegree_toPoly]; exact hdeg)
    refine asPoly_isSome (P := N) ?_
    rw [Derivation.map_one_eq_zero, zero_div, sub_zero, toRF_eq_div]
    change ι N / ι D = ι N
    rw [hD1, map_one, div_one]
  rw [if_neg hdeg]
  -- the resultant
  set A := N % D with hAdef
  have hA : CPolynomial.toPoly (CPolynomial.modU α.1.num α.1.den) = A :=
    CPolynomial.modU_toPoly _ _ α.1.den_ne_zero
  have hR : CPolynomial.toPoly (rtResultantF (CPolynomial.modU α.1.num α.1.den)
      (Poly.polyDM tp α.1.den) α.1.den) = monoRTResultant η A D := by
    rw [rtResultantF_eq, toPoly_rtResultantM' η _ _ _ hDd, hA]
  have hres : ∀ p, Irreducible p → p ∣ D →
      ∃ e : ℤ, p ∣ A - Polynomial.C (e : K) * (Differential.implicitDeriv η) D := by
    intro p hp hpD
    obtain ⟨-, hsq⟩ := hns p hp hpD
    obtain ⟨w, hw⟩ := hpD
    have hpw : ¬ p ∣ w := fun ⟨y, hy⟩ => hsq ⟨y, by rw [hw, hy, mul_assoc]⟩
    obtain ⟨e, -, h⟩ := model_residue η N D hu hx hp hw hpw
    exact ⟨e, h⟩
  obtain ⟨s, hsR, hsin⟩ := model_rt_int η A D hnorm hres
  set R := rtResultantF (CPolynomial.modU α.1.num α.1.den) (Poly.polyDM tp α.1.den) α.1.den
  have hQ : Polynomial.C R.leadingCoeff⁻¹ * CPolynomial.toPoly R =
      ((s.map fun e : ℤ => X - Polynomial.C (e : ℚ)).prod).map (algebraMap ℚ K) := by
    rw [CPolynomial.leadingCoeff_toPoly, hR, hsR, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun e _ => ?_
    simp
  obtain ⟨Rm, hRm, hRmQ⟩ := readMonic_of_rat hL R _ hQ
  rw [hRm]
  dsimp only
  have hcopA : IsCoprime A D := by
    have : A = N + D * (-(N / D)) := by
      rw [hAdef, EuclideanDomain.mod_eq_sub_mul_div]; ring
    rw [this]; exact hcop.add_mul_left_left _
  have h0 : (CPolynomial.toPoly Rm).eval 0 ≠ 0 := by
    intro h
    have hne := eval_zero_monoRTResultant_ne_zero η hcopA hD0
    have h1 : (Polynomial.C R.leadingCoeff⁻¹ * CPolynomial.toPoly R).eval 0 =
        ((CPolynomial.toPoly Rm).map (algebraMap ℚ K)).eval 0 := by rw [hQ, hRmQ]
    rw [eval_mul, eval_C, eval_map, eval₂_at_zero, coeff_zero_eq_eval_zero, h, map_zero,
      hR] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (leadingCoeff_ne_zero.mpr (monoRTResultant_ne_zero η hcopA))
        (by rw [← hR, ← CPolynomial.leadingCoeff_toPoly]; exact inv_eq_zero.mp h2)
    · exact hne h2
  obtain ⟨hnd, hlen, hden, hall⟩ := rts_spec s Rm hRmQ h0
  rw [if_neg (by
    rw [not_or, hlen, Bool.not_eq_true, List.any_eq_false]
    exact ⟨fun h => h rfl, fun m hm => by simp [hden m hm]⟩)]
  apply tail_isSome
  -- no poles remain
  set rts := (if (Poly.fastRationalRoots (sqfreeQ Rm)).length = (sqfreeQ Rm).natDegree then
        Poly.fastRationalRoots (sqfreeQ Rm) else Poly.rationalRoots (sqfreeQ Rm)) with hrts
  have hG : ∀ m : ℚ, CPolynomial.toPoly (CPolynomial.gcdU α.1.den
      (CPolynomial.modU α.1.num α.1.den - CPolynomial.C (m : K) * Poly.polyDM tp α.1.den)) =
      gU η D A m := fun m => by
    rw [CPolynomial.gcdU_eq, CPolynomial.gcdMonic_toPoly_eq_normalize_gcd, CPolynomial.toPoly_sub,
      CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hA, hDd]
    rfl
  obtain ⟨-, P, hP⟩ := model_strip η N D hcop hD0 hu hx rts hnd
    (fun p hp hpD e he => hall e (hsin p hp hpD e he))
  refine asPoly_isSome (P := P) ?_
  rw [Frac.toRF_sub, Frac.toRF_div, toRF_deriv, toRF_foldl, Frac.toRF_one, one_mul, toRF_eq_div]
  simp only [hG]
  exact hP

/-- **`stripG`'s non-answers are correct** (any `tp`): a `some none` or a `none` means `α` is not
a logarithmic derivative. -/
theorem stripG_not (hL : ToRatLawful K) (tp : Poly K) {α : Frac K}
    (h : stripG tp α = some none ∨ stripG tp α = none) : ¬ IsLogDerivF tp α := by
  rintro ⟨z, hz, hα⟩
  obtain ⟨w, hw⟩ := stripG_of_logDeriv hL tp hz hα
  rcases h with h | h <;> rw [hw] at h <;> cases h

end Assembly

end Generic

end Risch.Exp.OracleSpec


